import CakePrecision

/-! External specification check for fdc7d12. The statement below uses recursion on
a query allowance, no reachability predicate, no minimum, and explicit value tests.
The original theorems are used in the proofs of the bridges. -/

noncomputable section
namespace CakeAudit
open LeanCubic Set MeasureTheory
abbrev Vals (n : ℕ) := Fin n → CakeValuation
variable {n q : ℕ} {ε : ℝ} {V : Vals n} {X : Fin n → Set ℝ}
  {P : RWProtocol n} {rs : List ℝ}

def normalized (V : Vals n) := ∀ i, (V i).measure.real (Icc 0 1) = 1

/-- Each piece admits a finite representation by mutually disjoint intervals.
This is stronger syntactically than just writing a union of intervals. -/
def piece (S : Set ℝ) : Prop :=
  ∃ F : Finset (Set ℝ), (∀ J ∈ F, J ⊆ Icc 0 1 ∧
    ∃ a b : ℝ, J = Icc a b ∨ J = Ico a b ∨ J = Ioc a b ∨ J = Ioo a b) ∧
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧ S = ⋃ J ∈ F, J

lemma piece_iff {S : Set ℝ} : piece S ↔ IsCakeBundle S := by
  classical
  constructor
  · rintro ⟨F,hF,_,he⟩
    refine ⟨F.toList,fun J hJ => hF J (Finset.mem_toList.mp hJ),?_⟩
    simpa only [Finset.mem_toList] using he
  intro hS
  have sub : S ⊆ Icc 0 1 := hS.subset_cake
  obtain ⟨L,hL,he⟩ := hS
  have cover (x : ℝ) (hx : x ∈ S) : ∃ J ∈ L, x ∈ J := by
    rw [he] at hx
    simpa only [mem_iUnion,exists_prop] using hx
  let C := ordConnectedComponent S '' S
  let pick (J : Set ℝ) := if hn : J.Nonempty then hn.choose else (0:ℝ)
  have fin : C.Finite := by
    apply ((L.finite_toSet).image (fun J => ordConnectedComponent S (pick J))).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨J,hJ,hxJ⟩ := cover x hx
    refine ⟨J,hJ,ordConnectedComponent_eq ?_⟩
    have hc : J.OrdConnected := by
      obtain ⟨_,a,b,h⟩ := hL J hJ
      rcases h with rfl | rfl | rfl | rfl <;> infer_instance
    have hj : pick J ∈ J := by
      have hn : J.Nonempty := ⟨x,hxJ⟩
      simpa only [pick,dite_eq_left hn] using hn.choose_spec
    apply (hc.uIcc_subset hj hxJ).trans
    rw [he]
    exact subset_iUnion₂ (s := fun T _ => T) J hJ
  refine ⟨fin.toFinset,?_,?_,?_⟩
  · intro J hJ
    obtain ⟨x,hx,rfl⟩ := fin.mem_toFinset.mp hJ
    have hs := (ordConnectedComponent_subset (x := x)).trans sub
    have lo := bddBelow_Icc.mono hs
    have hi := bddAbove_Icc.mono hs
    have conn : IsConnected (ordConnectedComponent S x) :=
      ⟨nonempty_ordConnectedComponent.mpr hx,OrdConnected.isPreconnected inferInstance⟩
    exact ⟨hs,_,_,mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
      (conn.Ioo_csInf_csSup_subset lo hi) (subset_Icc_csInf_csSup lo hi)⟩
  · intro A hA B hB hne
    obtain ⟨x,_,rfl⟩ := fin.mem_toFinset.mp hA
    obtain ⟨y,_,rfl⟩ := fin.mem_toFinset.mp hB
    refine disjoint_left.mpr fun z hz hz' => hne ?_
    exact (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hz)).trans
      (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hz')).symm
  · ext x
    simp only [mem_iUnion,Set.Finite.mem_toFinset]
    constructor
    · intro hx
      exact ⟨_,⟨x,hx,rfl⟩,self_mem_ordConnectedComponent.mpr hx⟩
    · rintro ⟨_,⟨y,_,rfl⟩,h⟩
      exact ordConnectedComponent_subset h

def meets (prop : Bool) (ε : ℝ) (V : Vals n) (X : Fin n → Set ℝ) : Prop :=
  (∀ j, piece (X j)) ∧
  (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
  (⋃ j, X j) = Icc 0 1 ∧
  (∀ i j, 1/(n:ℝ) - ε ≤ (V i).measure.real (X j) ∧
    (V i).measure.real (X j) ≤ 1/(n:ℝ) + ε) ∧
  (prop = true → ∀ i, 1/(n:ℝ) ≤ (V i).measure.real (X i))

def mark (left : Bool) (v : CakeValuation) (a t r : ℝ) : Prop :=
  r ∈ Icc a 1 ∧ v.measure.real (Icc a r) = t ∧
    (left = true → ∀ s ∈ Icc a 1, v.measure.real (Icc a s) = t → r ≤ s)

/-- Zero remaining queries requires immediate success. An eval spends one query.
A cut must admit a reply, and every allowed reply must lead to success. -/
def Pass (left prop : Bool) (ε : ℝ) (step : List ℝ → RWAction n) (V : Vals n) :
    ℕ → List ℝ → Prop
  | 0, rs => ∃ X, step rs = .done X ∧ meets prop ε V X
  | k+1, rs =>
    match step rs with
    | .done X => meets prop ε V X
    | .eval i a b => (0 ≤ a ∧ a ≤ b ∧ b ≤ 1) ∧
        Pass left prop ε step V k (rs ++ [(V i).measure.real (Icc a b)])
    | .cut i a t => (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ t ≤ (V i).measure.real (Icc a 1)) ∧
        (∃ r, mark left (V i) a t r) ∧
        ∀ r, mark left (V i) a t r → Pass left prop ε step V k (rs ++ [r])

open CakePrecision LeanCubic.LowerBound

lemma fromFair (h : Fair ε V X) : meets true ε V X := by
  obtain ⟨⟨⟨hb,hd⟩,hc,hp⟩,hf⟩ := h
  refine ⟨fun j => piece_iff.mpr (hb j),fun _ _ hne => hd hne,hc,?_,fun _ => hf⟩
  intro i j
  have hh := abs_le.mp (hp i j)
  change 1/(n:ℝ) - ε ≤ (V i).val (X j) ∧ (V i).val (X j) ≤ 1/(n:ℝ) + ε
  constructor <;> linarith

lemma toPerfect (h : meets false ε V X) : Perfect ε V X := by
  obtain ⟨hb,hd,hc,hp,_⟩ := h
  refine ⟨⟨fun j => piece_iff.mp (hb j),fun {i j} hne => hd i j hne⟩,hc,?_⟩
  intro i j
  have hh : 1/(n:ℝ) - ε ≤ (V i).val (X j) ∧ (V i).val (X j) ≤ 1/(n:ℝ) + ε := hp i j
  apply abs_le.mpr
  constructor <;> linarith

lemma existsMark (left : Bool) (v : CakeValuation) {a t : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1) (ht : 0 ≤ t) (hu : t ≤ v.val (Icc a 1)) :
    ∃ r, mark left v a t r := by
  obtain ⟨b,hb',he⟩ := v.exists_cut_point ha hb ht hu
  have hc := (v.continuousOn_val_Icc a 1).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_singleton (x := t))
  obtain ⟨r,⟨hr,he'⟩,hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hc inter_subset_left).exists_isLeast ⟨b,hb',he⟩
  exact ⟨r,hr,he',fun _ _ hs hs' => hmin ⟨hs,hs'⟩⟩

theorem runUpper (h : Bounded P V q (Fair ε V)) (left : Bool) :
    Pass left true ε P.step V q [] := by
  suffices aux : ∀ k rs, IsReachableTranscript P V rs → rs.length + k = q →
      Pass left true ε P.step V k rs from aux q [] .nil (by simp)
  intro k
  induction k with
  | zero =>
    intro rs hr hk
    rcases h.progress hr with ⟨X,hx,hf⟩ | ⟨hl,_⟩
    · exact ⟨X,hx,fromFair hf⟩
    · omega
  | succ k ih =>
    intro rs hr hk
    obtain ⟨_,ha,ho⟩ := h _ hr
    rw [Pass]
    cases e : P.step rs with
    | done X => exact fromFair (ho X e)
    | eval i a b =>
      rw [e] at ha
      refine ⟨ha,ih _ (hr.snoc ?_) (by simp; omega)⟩
      rw [e]
      exact ⟨ha.1,ha.2.1,ha.2.2,rfl⟩
    | cut i a t =>
      rw [e] at ha
      obtain ⟨h0,h1,ht,hu⟩ := ha
      refine ⟨⟨h0,h1,ht,hu⟩,existsMark left _ h0 h1 ht hu,?_⟩
      rintro r ⟨hr',he,_⟩
      apply ih _ (hr.snoc ?_) (by simp; omega)
      rw [e]
      exact ⟨h0,h1,ht,hu,hr'.1,hr'.2,he⟩

lemma spend {r : ℝ} (hU : UniqueCuts V) (h : Pass true false ε P.step V q rs)
    (hr : LegalReply V (P.step rs) r) :
    ∃ k, q = k+1 ∧ Pass true false ε P.step V k (rs ++ [r]) := by
  cases q with
  | zero =>
    obtain ⟨_,he,_⟩ := h
    rw [he] at hr
    exact False.elim hr
  | succ k =>
    refine ⟨k,rfl,?_⟩
    rw [Pass] at h
    cases e : P.step rs with
    | done X => rw [e] at hr; exact False.elim hr
    | eval i a b =>
      rw [e] at h hr
      rw [hr.2.2.2]
      exact h.2
    | cut i a t =>
      rw [e] at h hr
      have hmin := hU.leftmost hr
      obtain ⟨_,_,_,_,ha,hb,he⟩ := hr
      exact h.2.2 r ⟨⟨ha,hb⟩,he,fun _ => hmin⟩

lemma action (h : Pass true false ε P.step V q rs) :
    ValidAction V (P.step rs) ∧ (∀ X, P.step rs = .done X → Perfect ε V X) := by
  cases q with
  | zero =>
    obtain ⟨X,he,hout⟩ := h
    rw [he]
    refine ⟨trivial,?_⟩
    intro Y ey
    cases ey
    exact toPerfect hout
  | succ k =>
    rw [Pass] at h
    cases e : P.step rs with
    | done X =>
      rw [e] at h
      refine ⟨trivial,?_⟩
      intro Y ey
      cases ey
      exact toPerfect h
    | eval i a b => rw [e] at h; exact ⟨h.1,fun _ h' => by cases h'⟩
    | cut i a t => rw [e] at h; exact ⟨h.1,fun _ h' => by cases h'⟩

theorem runLower (hU : UniqueCuts V) (h : Pass true false ε P.step V q []) :
    Bounded P V q (Perfect ε V) := by
  intro rs hr
  have aux : ∃ k, rs.length + k = q ∧ Pass true false ε P.step V k rs := by
    induction hr with
    | nil => exact ⟨q,by simp,h⟩
    | snoc _ hl ih =>
      obtain ⟨k,hk,hpass⟩ := ih
      obtain ⟨k',hk',hpass'⟩ := spend hU hpass hl
      exact ⟨k',by simp; omega,hpass'⟩
  obtain ⟨k,hk,hpass⟩ := aux
  exact ⟨by omega,action hpass⟩

/-- A direct statement of the high-precision bounds. The leftmost-only
lower bound requires only additive perfection. The upper bound includes
exact proportionality and works with either cut rule. -/
theorem paper_bounds (hn : 3000 ≤ n) (he : 0 < ε) (hu : (n:ℝ)^2*ε ≤ 1) :
    (∀ (q : ℕ) (step : List ℝ → RWAction n),
      (∀ V : Vals n, normalized V → Pass true false ε step V q []) →
      (n:ℝ)^3 * Real.log (1/ε) ≤ 8000000000000 * q) ∧
    (∃ (q : ℕ) (step : List ℝ → RWAction n),
      (q:ℝ) ≤ 180 * (n:ℝ)^3 * Real.log (1/ε) ∧
      ∀ V : Vals n, normalized V → ∀ left, Pass left true ε step V q []) := by
  obtain ⟨h1,h2,_⟩ := high_logs hn he hu
  constructor
  · intro q step h
    have hb := lower_rate (P := ⟨step⟩) (q := q) hn he h1
      (fun V hn' hU => runLower hU (h V hn'))
    have h0 : 0 ≤ (n:ℝ)^3 := by positivity
    linarith only [hb,mul_le_mul_of_nonneg_left h2 h0]
  · have hpos : 0 < n := by omega
    obtain ⟨_,⟨P,hP⟩,_⟩ := attained hpos he (eps_le hpos he h1)
    exact ⟨Qprop n ε,P.step,(high_precision_theta hn he hu).2.2,
      fun V hn' left => runUpper (hP V hn') left⟩

/-! Stronger input test. Can restricting valuations to actual densities
change the lower bound? Interpolate finitely many observable values on a grid. -/

lemma positive_unique (h : ∀ i, IsPosPiecewiseConst (V i)) : UniqueCuts V := by
  intro i x y z hx hy hyz hz
  rw [(V i).val_Icc_eq_sub hx hy,(V i).val_Icc_eq_sub hx (hy.trans hyz.le)]
  exact sub_lt_sub_right ((h i).strictMonoOn_val_Icc_zero
    ⟨hx.trans hy,hyz.le.trans hz⟩ ⟨(hx.trans hy).trans hyz.le,hz⟩ hyz) _

lemma intervalBundle {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsCakeBundle (Icc a b) := by
  refine ⟨[Icc a b],?_,by simp⟩
  intro I hI
  obtain rfl := List.mem_singleton.mp hI
  exact ⟨Icc_subset_Icc ha hb,a,b,.inl rfl⟩

lemma gridFor (L : List (Set ℝ)) (hL : ∀ S ∈ L, IsCakeBundle S) :
    ∃ G : Finset ℝ, IsGrid G ∧ ∀ S ∈ L, ∀ x, IsPieceBoundary S x → x ∈ G := by
  classical
  induction L with
  | nil => exact ⟨_,isGrid_pair,by simp⟩
  | cons S L ih =>
    obtain ⟨G,hG,hb⟩ := ih (fun T hT => hL T (by simp [hT]))
    obtain ⟨E,hE⟩ := (hL S (by simp)).exists_finset_endpoints
    refine ⟨G ∪ E.filter (· ∈ Cake),hG.union (fun _ h => (Finset.mem_filter.mp h).2),?_⟩
    intro T hT x hx
    rcases List.mem_cons.mp hT with rfl | hT
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨?_,hx.1.1.le,hx.1.2.le⟩)
      by_contra h
      apply hx.2
      rcases hE x h with ⟨δ,hδ,hsub⟩ | ⟨δ,hδ,hd⟩
      · exact ⟨δ,hδ,.inl ⟨(Ioo_subset_Ioo le_rfl (by linarith)).trans hsub,
          (Ioo_subset_Ioo (by linarith) le_rfl).trans hsub⟩⟩
      · exact ⟨δ,hδ,.inr ⟨hd.mono_left (Ioo_subset_Ioo le_rfl (by linarith)),
          hd.mono_left (Ioo_subset_Ioo (by linarith) le_rfl)⟩⟩
    · exact Finset.mem_union_left _ (hb T hT x hx)

lemma interpolate (hN : Normal V) (hU : UniqueCuts V)
    (L : List (Set ℝ)) (hL : ∀ S ∈ L, IsCakeBundle S) :
    ∃ W : Vals n, Normal W ∧ (∀ i, IsPosPiecewiseConst (W i)) ∧
      ∀ i S, S ∈ L → (W i).val S = (V i).val S := by
  have hc : IsCakeBundle Cake := intervalBundle le_rfl le_rfl
  have hb : ∀ S ∈ Cake :: L, IsCakeBundle S := by
    simpa only [List.forall_mem_cons] using And.intro hc hL
  obtain ⟨G,hG,hgrid⟩ := gridFor _ hb
  let d (i : Fin n) (r : Fin (numCells G)) := (V i).val (cell G r) / cellLen G r
  have hd (i : Fin n) (r) : 0 < d i r := by
    have h := hU i _ _ _ (hG.cellLeft_nonneg r) le_rfl
      (cellLeft_lt_cellRight G r) (hG.cellRight_le_one r)
    rw [Icc_self,CakeValuation.val_singleton] at h
    exact div_pos h (cellLen_pos G r)
  let W : Vals n := fun i => piecewiseConstValuation G hG (d i)
  have heq (i) (S) (h : S ∈ Cake :: L) : (W i).val S = (V i).val S := by
    rw [(hb S h).val_eq_sum_ownedCells hG (hgrid S h) (W i),
        (hb S h).val_eq_sum_ownedCells hG (hgrid S h) (V i)]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (piecewiseConstValuation_val_cell G hG (d i) (fun r => (hd i r).le) r).trans
      (div_mul_cancel₀ _ (cellLen_pos G r).ne')
  exact ⟨W,fun i => (heq i Cake (by simp)).trans (hN i),
    fun i => ⟨G,hG,d i,hd i,rfl⟩,fun i S h => heq i S (List.mem_cons_of_mem _ h)⟩

/-- Finitely many interval values suffice to reproduce this transcript,
including feasibility of all cut targets. -/
lemma transcriptData (hr : IsReachableTranscript P V rs) :
    ∃ L : List (Set ℝ), (∀ S ∈ L, IsCakeBundle S) ∧
      ∀ W : Vals n, (∀ i S, S ∈ L → (W i).val S = (V i).val S) →
        IsReachableTranscript P W rs := by
  induction hr with
  | nil => exact ⟨[],by simp,fun _ _ => .nil⟩
  | @snoc xs r _ hl ih =>
    obtain ⟨L,hL,repro⟩ := ih
    cases e : P.step xs with
    | done _ => rw [e] at hl; exact False.elim hl
    | eval i a b =>
      rw [e] at hl
      obtain ⟨ha,hab,hb,he⟩ := hl
      refine ⟨Icc a b :: L,?_,?_⟩
      · rw [List.forall_mem_cons]
        exact ⟨intervalBundle ha hb,hL⟩
      intro W h
      apply (repro W (fun j S hS => h j S (by simp [hS]))).snoc
      rw [e]
      exact ⟨ha,hab,hb,he.trans (h i _ (by simp)).symm⟩
    | cut i a t =>
      rw [e] at hl
      obtain ⟨ha,hb,ht,hu,har,hr,he⟩ := hl
      refine ⟨Icc a 1 :: Icc a r :: L,?_,?_⟩
      · rw [List.forall_mem_cons,List.forall_mem_cons]
        exact ⟨intervalBundle ha le_rfl,intervalBundle ha hr,hL⟩
      intro W h
      apply (repro W (fun j S hS => h j S (by simp [hS]))).snoc
      rw [e]
      exact ⟨ha,hb,ht,hu.trans_eq (h i _ (by simp)).symm,har,hr,(h i _ (by simp)).trans he⟩

theorem densityBridge (h : ∀ W : Vals n, normalized W → (∀ i, IsPosPiecewiseConst (W i)) →
    Pass true false ε P.step W q []) : WorksUnique P q ε := by
  intro V hN hU rs hr
  obtain ⟨L,hL,repro⟩ := transcriptData hr
  have obs (S : Set ℝ) (hS : IsCakeBundle S) :
      ∃ W : Vals n, (∀ i, (W i).val S = (V i).val S) ∧
        rs.length ≤ q ∧ ValidAction W (P.step rs) ∧
        (∀ X, P.step rs = .done X → Perfect ε W X) := by
    obtain ⟨W,hn,hp,he⟩ := interpolate hN hU (S :: L) (by
      rw [List.forall_mem_cons]; exact ⟨hS,hL⟩)
    have hw := repro W (fun i T hT => he i T (List.mem_cons_of_mem _ hT))
    exact ⟨W,fun i => he i _ (by simp),runLower (P := P) (positive_unique hp) (h W hn hp) rs hw⟩
  obtain ⟨W,_,hlen,hvalid,hout⟩ := obs Cake (intervalBundle le_rfl le_rfl)
  refine ⟨hlen,?_,?_⟩
  · cases e : P.step rs with
    | done _ => trivial
    | eval i a b => rw [e] at hvalid; exact hvalid
    | cut i a t =>
      rw [e] at hvalid
      obtain ⟨U,he,_,hv,_⟩ := obs (Icc a 1) (intervalBundle hvalid.1 le_rfl)
      rw [e] at hv
      exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.trans_eq (he i)⟩
  · intro X hx
    obtain ⟨ha,hc,_⟩ := hout X hx
    refine ⟨ha,hc,?_⟩
    intro i j
    obtain ⟨U,he,_,_,hf⟩ := obs (X j) (ha.1 j)
    rw [← he i]
    exact (hf X hx).2.2 i j

/-- Even a protocol promised normalized strictly positive piecewise-constant
densities and leftmost answers must pay the lower bound. No common bound on
the number of density intervals is imposed. -/
theorem density_lower (hn : 3000 ≤ n) (he : 0 < ε) (hu : (n:ℝ)^2*ε ≤ 1)
    (q : ℕ) (step : List ℝ → RWAction n)
    (h : ∀ V : Vals n, normalized V → (∀ i, IsPosPiecewiseConst (V i)) →
      Pass true false ε step V q []) :
    (n:ℝ)^3 * Real.log (1/ε) ≤ 8000000000000 * q := by
  obtain ⟨h1,h2,_⟩ := high_logs hn he hu
  have hb := lower_rate hn he h1 (densityBridge (P := ⟨step⟩) h)
  have h0 : 0 ≤ (n:ℝ)^3 := by positivity
  linarith only [hb,mul_le_mul_of_nonneg_left h2 h0]

theorem nonempty_inputs (n : ℕ) :
    ∃ V : Vals n, normalized V ∧ ∀ i, IsPosPiecewiseConst (V i) :=
  ⟨fun _ => uniformValuation,fun _ => uniformValuation_val_cake,
    fun _ => isPosPiecewiseConst_uniformValuation⟩

/-- The wider range has two distinct bounds. It does not assert a matching
asymptotic rate throughout that range. -/
theorem general_paper_bounds (hn : 3000 ≤ n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1) :
    (∀ (q : ℕ) (step : List ℝ → RWAction n),
      (∀ V : Vals n, normalized V → (∀ i, IsPosPiecewiseConst (V i)) →
        Pass true false ε step V q []) →
      (n:ℝ)^3 * (1 + max 0 (Real.log (1 / ((n:ℝ)*Real.sqrt n*ε)))) ≤
        2000000000000 * q) ∧
    (∃ (q : ℕ) (step : List ℝ → RWAction n),
      (q:ℝ) ≤ 60 * (n:ℝ)^3 * (1 + Real.log (n/ε)) ∧
      ∀ V : Vals n, normalized V → ∀ left, Pass left true ε step V q []) := by
  constructor
  · intro q step h
    exact lower_rate hn he hu (densityBridge (P := ⟨step⟩) h)
  · have hpos : 0 < n := by omega
    obtain ⟨_,⟨P,hP⟩,_⟩ := attained hpos he (eps_le hpos he hu)
    exact ⟨Qprop n ε,P.step,(general_bounds hn he hu).2.2,
      fun V hn' left => runUpper (hP V hn') left⟩

end CakeAudit
