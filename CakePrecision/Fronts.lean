import CakePrecision.Trays

/-! Reserve prefixes in list order. The list need not be spatially sorted.
Only the pivot prefix has to be read back by all agents. -/
noncomputable section
namespace CakePrecision.Zoom
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory
open Finset
variable {n : ℕ} {ε x y h H : ℝ} {V : Profile n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {L : Tray n} {Y Z : Set ℝ}

inductive Front : Tray n → Set ℝ → Prop
  | nil : Front [] ∅
  | skip (u : Piece n) {L Y} : Front L Y → Front (u::L) (u.c.toSet ∪ Y)
  | stop (u : Piece n) (L) (x) : u.c.a ≤ x → x ≤ u.c.b →
      Front (u::L) (u.c.splitLeft x).toSet

lemma Front.compare (a : Front L Y) (b : Front L Z) : Y ⊆ Z ∨ Z ⊆ Y := by
  induction a generalizing Z with
  | nil => exact Or.inl (Set.empty_subset _)
  | skip u hy ih =>
    cases b with
    | skip _ hz => exact (ih hz).imp (Set.union_subset_union_right _) (Set.union_subset_union_right _)
    | stop _ _ x ha hb =>
      have e := ChartCell.split_union_eq ha hb
      exact .inr (Set.Subset.trans (Set.union_subset_iff.mp e.le).1 Set.subset_union_left)
  | stop u L x ha hb =>
    cases b with
    | skip _ hz =>
      have e := ChartCell.split_union_eq ha hb
      exact .inl (Set.Subset.trans (Set.union_subset_iff.mp e.le).1 Set.subset_union_left)
    | stop _ _ y _ _ =>
      change Ico u.c.a x ⊆ Ico u.c.a y ∨ Ico u.c.a y ⊆ Ico u.c.a x
      exact (le_total x y).imp Ico_subset_Ico_right Ico_subset_Ico_right

def mark (i : Fin n) : Tray n → ℝ → RWTree n (Set ℝ)
  | [], _ => .pure ∅
  | u::L, t =>
    if t < u.w i then .cut i u.c.a t fun x => .pure (u.c.splitLeft x).toSet
    else (mark i L (t-u.w i)).bind fun Y => .pure (u.c.toSet ∪ Y)

lemma mark_spec (i : Fin n) (g : Sound V h L) (ht : 0 ≤ x) (hu : x ≤ val L i) :
    RWTree.Spec V (fun Y => Front L Y ∧ (V i).val Y = x) 1 (mark i L x) := by
  induction L generalizing x with
  | nil =>
    have : x = 0 := le_antisymm hu ht
    exact .pure ⟨.nil,by simp [this,CakeValuation.val]⟩
  | cons u L ih =>
    obtain ⟨⟨gu,_⟩,gl,d⟩ := sound_cons.mp g
    rw [mark]
    split
    next e =>
      have f : x < (V i).val (Icc u.c.a u.c.b) := by
        rwa [gu.2,ChartCell.val_eq_Icc _ _ gu.1.2.1] at e
      refine .cut gu.1.1 (gu.1.2.1.trans gu.1.2.2) ht
        (f.le.trans ((V i).val_mono (Icc_subset_Icc_right gu.1.2.2))) ?_
      intro y ha _ he
      have hb : y ≤ u.c.b := le_of_not_gt fun ee =>
        f.not_ge (((V i).val_mono (Icc_subset_Icc_right ee.le)).trans_eq he)
      exact .pure ⟨.stop u L y ha hb,(ChartCell.val_splitLeft_eq_Icc _ _ ha).trans he⟩
    next e =>
      rw [val_cons] at hu
      refine (ih gl (sub_nonneg.mpr (le_of_not_gt e)) (by linarith)).bind (q₂ := 0) ?_
      rintro Y ⟨hy,ey⟩
      apply RWTree.Spec.pure
      refine ⟨.skip u hy,?_⟩
      have sub : Y ⊆ area L := by
        clear ey ih gl d hu g
        induction hy with
        | nil => exact Set.empty_subset _
        | skip a _ ih => rw [area_cons]; exact Set.union_subset_union_right _ ih
        | stop a T x ax xb =>
          rw [area_cons]
          exact Set.Subset.trans (Set.union_subset_iff.mp (ChartCell.split_union_eq ax xb).le).1
            Set.subset_union_left
      rw [Set.union_comm,(V i).val_union_disjoint (d.mono_right sub).symm gu.1.measurableSet,ey,
        ← gu.2]; ring

lemma Front.read (f : Front L Y) (H : ℝ) :
    ∃ P : RWTree n (Tray n × Tray n), ∀ V, Sound V H L →
      RWTree.Spec V (fun z => Sound V H (z.1++z.2) ∧ area (z.1++z.2) = area L ∧
        area z.1 = Y) n P := by
  induction f with
  | nil => exact ⟨.pure ([],[]),fun V g => .pure ⟨g,rfl,area_nil⟩⟩
  | @skip u L Y _ ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨P.bind fun z => .pure (u::z.1,z.2),fun V g => ?_⟩
    obtain ⟨gu,gl,d⟩ := sound_cons.mp g
    refine (hP V gl).bind (q₂ := 0) ?_
    rintro ⟨A,B⟩ ⟨gt,e,ey⟩
    dsimp at gt e ey
    apply RWTree.Spec.pure
    change Sound V H (u::(A++B)) ∧ area (u::(A++B)) = area (u::L) ∧ area (u::A) = _
    exact ⟨sound_cons.mpr ⟨gu,gt,by rw [e]; exact d⟩,
      by rw [area_cons,e,area_cons],by rw [area_cons,ey]⟩
  | stop u L x ha hb =>
    let step (i : Fin n) := RWTree.askEval i u.c.a x
    let a (v : Fin n → ℝ) : Piece n := ⟨u.c.splitLeft x,v⟩
    let b (v : Fin n → ℝ) : Piece n := ⟨u.c.splitRight x,fun i => u.w i-v i⟩
    refine ⟨(runFin n step).bind fun v => .pure ([a v],b v::L),fun V g => ?_⟩
    obtain ⟨⟨gu,wu⟩,gl,d⟩ := sound_cons.mp g
    have s := spec_runFin (V := V) n (fun i v => v = (V i).val (u.c.splitLeft x).toSet)
      (fun _ => 1) step (fun i => .eval gu.1.1 ha (hb.trans gu.1.2.2)
        (.pure (ChartCell.val_splitLeft_eq_Icc _ _ ha).symm))
    simp only [sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at s
    refine s.bind (q₂ := 0) ?_
    intro v hv
    have ga : Read V (a v) := ⟨gu.1.splitLeft ha hb,hv⟩
    have gb : Read V (b v) := by
      refine ⟨gu.1.splitRight ha hb,fun i => ?_⟩
      simp only [b,gu.2,hv]; linarith [ChartCell.val_split_add (V i) gu.1 ha hb]
    have wa : wt (a v) ≤ wt u := sum_le_sum fun i _ => sub_nonneg.mp (gb.nn i)
    have wb : wt (b v) ≤ wt u := sum_le_sum fun i _ => sub_le_self _ (ga.nn i)
    have e : area [a v,b v] = u.c.toSet := by simp [a,b,ChartCell.split_union_eq ha hb]
    have gt : Sound V H [a v,b v] := sound_cons.mpr ⟨⟨ga,wa.trans wu⟩,
      sound_one.mpr ⟨gb,wb.trans wu⟩,by simpa [a,b] using u.c.disjoint_split x⟩
    apply RWTree.Spec.pure
    change Sound V H ([a v,b v]++L) ∧ area ([a v,b v]++L) = area (u::L) ∧ _
    exact ⟨sound_app.mpr ⟨gt,gl,by rw [e]; exact d⟩,by rw [area_app,e,area_cons],by simp [a]⟩


lemma first (S : Finset (Fin n)) (rank : Fin n → ℕ) (k : ℕ) (hk : k ≤ S.card) :
    ∃ A B : Finset (Fin n), A ∪ B = S ∧ Disjoint A B ∧ A.card = k ∧
      ∀ i ∈ A, ∀ j ∈ B, rank i ≤ rank j := by
  induction k generalizing S with
  | zero => exact ⟨∅,S,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu,hmin⟩ := S.exists_min_image rank (card_pos.mp (by omega))
    obtain ⟨A,B,e,d,hA,h⟩ := ih (S.erase u) (by rw [card_erase_of_mem hu]; omega)
    have out : u ∉ A ∧ u ∉ B := by
      simpa using (show u ∉ A ∪ B by rw [e]; simp)
    refine ⟨insert u A,B,by rw [Finset.insert_union,e,Finset.insert_erase hu],
      disjoint_insert_left.mpr ⟨out.2,d⟩,by rw [card_insert_of_notMem out.1,hA],?_⟩
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|hi
    · exact hmin _ ((Finset.erase_subset _ _) (e ▸ (Finset.mem_union_right A hj) : j ∈ S.erase i))
    exact h i hi j hj

structure Pairing (n : ℕ) where
  l : Finset (Fin n)
  r : Finset (Fin n)
  a : Tray n
  b : Tray n

structure Groups (S : Finset (Fin n)) (k : ℕ) (z : Pairing n) : Prop where
  cover : z.l ∪ z.r = S
  sep : Disjoint z.l z.r
  size : z.l.card = k

lemma pivot (S : Finset (Fin n)) (k : ℕ) (hk : 0 < k) (hs : k ≤ S.card)
    (m : Fin n → Set ℝ) (hm : ∀ i ∈ S, Front L (m i)) :
    ∃ A B : Finset (Fin n), ∃ j ∈ S, A ∪ B = S ∧ Disjoint A B ∧ A.card = k ∧
      (∀ i ∈ A, m i ⊆ m j) ∧ ∀ i ∈ B, m j ⊆ m i := by
  classical
  let down (i) := S.filter fun j => m j ⊆ m i
  let rank i := (down i).card
  have ord (i) (hi : i ∈ S) (j) (hj : j ∈ S) (le : rank i ≤ rank j) : m i ⊆ m j := by
    by_contra h
    have sub := ((hm i hi).compare (hm j hj)).resolve_left h
    refine (not_lt_of_ge le) (card_lt_card ?_)
    exact ⟨fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,((mem_filter.mp ht).2).trans sub⟩,
      fun e => h (mem_filter.mp (e (show i ∈ down i from mem_filter.mpr ⟨hi,Set.Subset.rfl⟩))).2⟩
  obtain ⟨A,B,e,d,ha,h⟩ := first S rank k hs
  obtain ⟨j,hj,hmax⟩ := A.exists_max_image rank (card_pos.mp (by omega))
  subst S
  exact ⟨A,B,j,Finset.mem_union_left _ hj,rfl,d,ha,
    fun i hi => ord i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj) (hmax _ hi),
    fun i hi => ord j (Finset.mem_union_left _ hj) i (Finset.mem_union_right _ hi) (h j hj i hi)⟩

theorem apportion (S : Finset (Fin n)) (k : ℕ) (hk : 0 < k) (hs : k ≤ S.card)
    (L : Tray n) (H : ℝ) (t : Fin n → ℝ) :
    ∃ P : RWTree n (Pairing n), ∀ V, Sound V H L → (∀ i ∈ S, 0 ≤ t i ∧ t i ≤ val L i) →
      RWTree.Spec V (fun z => Groups S k z ∧ Sound V H (z.a++z.b) ∧
        area (z.a++z.b) = area L ∧ (∀ i ∈ z.l, t i ≤ val z.a i) ∧
        ∀ i ∈ z.r, val z.a i ≤ t i) (2*n) P := by
  let step (i) : RWTree n (Set ℝ) := if i ∈ S then mark i L (t i) else .pure ∅
  have next (m : Fin n → Set ℝ) : ∃ P : RWTree n (Pairing n), ∀ V, Sound V H L →
      (∀ i ∈ S, Front L (m i) ∧ (V i).val (m i) = t i) →
      RWTree.Spec V (fun z => Groups S k z ∧ Sound V H (z.a++z.b) ∧
        area (z.a++z.b) = area L ∧ (∀ i ∈ z.l, t i ≤ val z.a i) ∧
        ∀ i ∈ z.r, val z.a i ≤ t i) n P := by
    by_cases hm : ∀ i ∈ S, Front L (m i)
    · obtain ⟨A,B,j,hj,e,d,a,h1,h2⟩ := pivot S k hk hs m hm
      obtain ⟨P,hP⟩ := (hm j hj).read H
      refine ⟨P.bind fun z => .pure ⟨A,B,z.1,z.2⟩,fun V g v => ?_⟩
      refine (hP V g).bind (q₂ := 0) ?_
      rintro z ⟨gz,Ez,Ez'⟩
      have r (i) : val z.1 i = (V i).val (m j) := by rw [(sound_app.mp gz).1.read,Ez']
      apply RWTree.Spec.pure
      refine ⟨⟨e,d,a⟩,gz,Ez,fun i hi => ?_,fun i hi => ?_⟩
      · exact (v i (e ▸ Finset.mem_union_left B hi)).2.ge.trans
          (((V i).val_mono (h1 i hi)).trans_eq (r i).symm)
      · exact (r i).le.trans (((V i).val_mono (h2 i hi)).trans_eq
          (v i (e ▸ Finset.mem_union_right A hi)).2)
    exact ⟨.pure ⟨∅,∅,[],[]⟩,fun _ _ h => (hm fun i hi => (h i hi).1).elim⟩
  choose Q hQ using next
  refine ⟨(runFin n step).bind Q,fun V g v => ?_⟩
  have s := spec_runFin (V := V) n
    (fun i Y => i ∈ S → Front L Y ∧ (V i).val Y = t i) (fun _ => 1) step (by
      intro i
      by_cases hi : i ∈ S
      · simp only [step,hi,ite_true]
        exact (mark_spec i g (v i hi).1 (v i hi).2).mono_post fun _ h _ => h
      · simp only [step,hi,ite_false]; exact .pure fun h => h.elim)
  simp only [sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at s
  rw [two_mul]
  exact s.bind fun m hm => hQ m V g hm

end CakePrecision.Zoom
