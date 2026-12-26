import CakePrecision.Reserve

noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound Set MeasureTheory Finset
variable {n : ℕ} {ε x y : ℝ} {V : Profile n} {B : Bank n} {i j : Fin n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

def Satisfied (ε : ℝ) (V : Profile n) (i : Fin n) (U : Set ℝ) :=
  IsCakeBundle U ∧ 1/(n:ℝ) ≤ (V i).val U ∧ ∀ l, 1/(n:ℝ) - ε/n ≤ (V l).val U

structure Awards (ε : ℝ) (V : Profile n) (S : Finset (Fin n))
    (U : Set ℝ) (X : Fin n → Set ℝ) : Prop where
  ok : ∀ i ∈ S, Satisfied ε V i (X i)
  disj : (S : Set (Fin n)).PairwiseDisjoint X
  cover : (⋃ i ∈ S, X i) = U

lemma Awards.add {S : Finset (Fin n)} {U W : Set ℝ} {X : Fin n → Set ℝ}
    (h : Awards ε V (S.erase i) U X) (hi : i ∈ S) (hd : Disjoint W U)
    (hs : Satisfied ε V i W) : Awards ε V S (W ∪ U) (Function.update X i W) := by
  have sub (j) (hj : j ∈ S) (hne : j ≠ i) : X j ⊆ U := by
    rw [← h.cover]
    exact fun _ hz => Set.mem_iUnion₂.mpr ⟨j,mem_erase.mpr ⟨hne,hj⟩,hz⟩
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j; simpa using hs
    simpa [e] using h.ok j (mem_erase.mpr ⟨e,hj⟩)
  · intro j hj l hl hne
    unfold Function.onFun
    by_cases e : j = i
    · subst j
      simpa [hne.symm] using hd.mono_right (sub l hl hne.symm)
    by_cases f : l = i
    · subst l; simpa [e] using hd.symm.mono_left (sub j hj e)
    rw [Function.update_of_ne e,Function.update_of_ne f]
    exact h.disj (mem_erase.mpr ⟨e,hj⟩) (mem_erase.mpr ⟨f,hl⟩) hne
  · ext z
    constructor
    · intro hz
      obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp hz
      by_cases e : j = i
      · subst j; exact .inl (by simpa using hz)
      · exact .inr (sub j hj e (by simpa [e] using hz))
    · rintro (hz|hz)
      · exact Set.mem_iUnion₂.mpr ⟨i,hi,by simpa⟩
      · rw [← h.cover] at hz
        obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp hz
        exact Set.mem_iUnion₂.mpr ⟨j,(mem_erase.mp hj).2,by simpa [(mem_erase.mp hj).1]⟩

lemma satisfied_of_base (hv : Booked B ε V) (j : Fin n)
    {U : Set ℝ} (hU : IsCakeBundle U) (hd : Disjoint (B.pieces (some j)) U)
    (h : B.deficit i j ≤ (V i).val U) :
    Satisfied ε V i (B.pieces (some j) ∪ U) := by
  refine ⟨VerifiedReturns.IsCakeBundle.union (B.bundle _) hU,?_,fun l => ?_⟩
  · rw [(V i).val_union_disjoint hd hU.measurableSet,← hv.2.1]
    unfold Bank.deficit at h
    linarith
  · exact ((hv.2.2.1 l j).1.trans_eq (hv.2.1 _ _)).trans ((V l).val_mono subset_union_left)

theorem distribute (B : Bank n) (ε : ℝ) (S D : Finset (Fin n)) (x : ℝ)
    (hs : S.Nonempty) (hd : D.card = S.card) :
    ∃ P : Protocol n, ∀ V, Booked B ε V → x ∈ Cake → B.Enough V S D x →
      RWTree.Spec V (Awards ε V S (B.pot D x)) (S.card*(n*3)) P := by
  induction S using Finset.strongInductionOn generalizing x D with
  | _ S ih =>
    obtain ⟨j,hj⟩ := card_pos.mp (hd.symm ▸ card_pos.mpr hs : 0 < D.card)
    by_cases hone : S.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hone
      have he : D = {j} := by
        obtain ⟨l,hl⟩ := card_eq_one.mp (hd.trans hone)
        rw [hl] at hj
        rw [hl,mem_singleton.mp hj]
      subst D
      refine ⟨.pure (fun _ => B.pieces (some j) ∪ B.rest x),fun V hv hx h => .pure ?_⟩
      have hl : B.deficit i j ≤ (V i).val (B.rest x) := by simpa using h i (by simp)
      have ho := satisfied_of_base hv j (B.rest_bundle x)
        ((B.sep j).mono_right (show B.rest x ⊆ B.reserve.toSet from inter_subset_left)) hl
      exact ⟨by simpa,by simp,by simp [Bank.pot]⟩
    have hmany : 1 < S.card := by have := card_pos.mpr hs; omega
    have next (m : Fin n → ℝ) :
        ∃ Q : Protocol n, ∀ V, Booked B ε V → x ∈ Cake → B.Enough V S D x →
          B.Marked V S j x m →
          RWTree.Spec V (Awards ε V S (B.pot D x)) ((S.card-1)*(n*3)) Q := by
      obtain ⟨i,hi,hmin⟩ := S.exists_min_image m hs
      have he := card_erase_of_mem hi
      obtain ⟨P,hP⟩ := ih (S.erase i) (erase_ssubset hi) (D.erase j) (m i)
        (card_pos.mp (by omega)) (by rw [he,card_erase_of_mem hj,hd])
      refine ⟨P.bind fun X => .pure (Function.update X i (B.award j x (m i))),?_⟩
      intro V hv hx h hm
      obtain ⟨le,hu,eq⟩ := hm i hi
      have recSpec := hP V hv ⟨hx.1.trans le,hu⟩ (B.enough_next h hj hm hi hmin)
      rw [he] at recSpec
      refine (recSpec.bind (q₂ := 0) ?_).mono_budget (by omega)
      intro X hX
      apply RWTree.Spec.pure
      have hs := satisfied_of_base hv j (B.strip_bundle x (m i))
        ((B.sep j).mono_right (show B.strip x (m i) ⊆ B.reserve.toSet from inter_subset_left)) eq.ge
      obtain ⟨e,sep⟩ := B.pot_split hj le hu
      exact e ▸ hX.add hi sep hs
    choose Q hQ using next
    refine ⟨(B.marks S j x).bind Q,fun V hv hx h => ?_⟩
    have eq : S.card*(n*3) = n*3 + (S.card-1)*(n*3) := by
      rw [add_comm,← Nat.succ_mul,show (S.card-1).succ = S.card by omega]
    rw [eq]
    exact (B.marks_spec hv h hj hx).bind fun m hm => hQ m V hv hx h hm

lemma awards_fair {X : Fin n → Set ℝ} (hn : 0 < n) (he : 0 < ε) (hv : Normal V)
    (h : Awards ε V univ Cake X) : Fair ε V X := by
  have ha : IsAllocation X := ⟨fun j => (h.ok j (mem_univ _)).1,
    fun _ _ hij => h.disj (mem_univ _) (mem_univ _) hij⟩
  have hc : LeanCubic.IsComplete X := by simpa [LeanCubic.IsComplete] using h.cover
  refine ⟨⟨ha,hc,fun i j => ?_⟩,fun i => (h.ok i (mem_univ _)).2.1⟩
  have H : ∑ l, (V i).val (X l) = 1 := by
    unfold CakeValuation.val
    rw [← measureReal_iUnion_fintype (μ := (V i).measure) (f := X)
      ha.2 (fun l => (ha.1 l).measurableSet),hc]
    exact hv i
  have he' : ε/(n:ℝ) ≤ ε := by
    exact div_le_self he.le (by exact_mod_cast hn)
  have hb (l) := (h.ok l (mem_univ _)).2.2 i
  rw [abs_le]
  refine ⟨by linarith only [hb j,he'],?_⟩
  have hs := sum_le_sum (s := univ.erase j) fun l _ => hb l
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub hn,Nat.cast_one] at hs
  rw [← sum_erase_add _ _ (mem_univ j)] at H
  have eq : ((n:ℝ)-1)*(1/n-ε/n) = 1-ε-1/n+ε/n := by field_simp; ring
  rw [eq] at hs
  linarith only [hs,H,div_pos he (show 0 < (n:ℝ) by positivity)]

end CakePrecision
