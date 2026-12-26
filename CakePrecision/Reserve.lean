import CakePrecision.Bases

noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory Finset
variable {n : ℕ} {ε x y : ℝ} {V : Profile n} {B : Bank n} {i j : Fin n}
set_option maxHeartbeats 700000

namespace Bank

def rest (B : Bank n) (x : ℝ) := B.reserve.toSet ∩ Icc x 1
def strip (B : Bank n) (x y : ℝ) := B.reserve.toSet ∩ Ico x y
def pot (B : Bank n) (D : Finset (Fin n)) (x : ℝ) :=
  (⋃ j ∈ D, B.pieces (some j)) ∪ B.rest x
def award (B : Bank n) (j : Fin n) (x y : ℝ) := B.pieces (some j) ∪ B.strip x y
def deficit (B : Bank n) (i j : Fin n) := 1/(n:ℝ) - B.baseVal i j

lemma rest_bundle (B : Bank n) (x : ℝ) : IsCakeBundle (B.rest x) := by
  have h := (Chart.restrict_valid B.valid ⟨x,1,true⟩).isCakeBundle
  rw [Chart.restrict_toSet] at h
  exact h
lemma strip_bundle (B : Bank n) (x y : ℝ) : IsCakeBundle (B.strip x y) := by
  have h := (Chart.restrict_valid B.valid ⟨x,y,false⟩).isCakeBundle
  rw [Chart.restrict_toSet] at h
  exact h
lemma sep (B : Bank n) (j : Fin n) : Disjoint (B.pieces (some j)) B.reserve.toSet := by
  rw [B.repr]; exact B.disj (by simp)

lemma strip_split (B : Bank n) (he : x ≤ y) (hy : y ≤ 1) :
    B.strip x y ∪ B.rest y = B.rest x := by
  unfold rest strip
  rw [← inter_union_distrib_left,Ico_union_Icc_eq_Icc he hy]
lemma strip_sep (B : Bank n) (x y : ℝ) : Disjoint (B.strip x y) (B.rest y) :=
  Set.disjoint_left.mpr fun _ h h' => h.2.2.not_ge h'.2.1
lemma strip_val (B : Bank n) (x y : ℝ) (v : CakeValuation) :
    v.val (B.strip x y) = (restrictValuation v B.reserve).val (Icc x y) := by
  unfold CakeValuation.val
  rw [← measureReal_congr (Ico_ae_eq_Icc (a := x) (b := y)
    (μ := (restrictValuation v B.reserve).measure))]
  exact (restrictValuation_val _ _ measurableSet_Ico).symm

lemma pot_split (B : Bank n) {D : Finset (Fin n)} (hj : j ∈ D) (he : x ≤ y) (hy : y ≤ 1) :
    B.award j x y ∪ B.pot (D.erase j) y = B.pot D x ∧
    Disjoint (B.award j x y) (B.pot (D.erase j) y) := by
  constructor
  · unfold award pot
    rw [← B.strip_split he hy]
    have eq : (⋃ r ∈ D, B.pieces (some r)) =
        B.pieces (some j) ∪ ⋃ r ∈ D.erase j, B.pieces (some r) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_union, mem_erase]
      constructor
      · rintro ⟨l,hl,hz⟩
        by_cases eq : l = j
        · exact .inl (eq ▸ hz)
        exact .inr ⟨l,⟨eq,hl⟩,hz⟩
      · rintro (hz|⟨l,hh,hz⟩)
        · exact ⟨j,hj,hz⟩
        · exact ⟨l,hh.2,hz⟩
    rw [eq]
    ac_rfl
  · apply Set.disjoint_left.mpr
    rintro z (hz|hz) (hw|hw)
    · obtain ⟨l,hl,hz'⟩ := Set.mem_iUnion₂.mp hw
      exact Set.disjoint_left.mp (B.disj (by simpa using (mem_erase.mp hl).1.symm :
        some j ≠ some l)) hz hz'
    · exact Set.disjoint_left.mp (B.sep j) hz hw.1
    · obtain ⟨l,_,hz'⟩ := Set.mem_iUnion₂.mp hw
      exact Set.disjoint_left.mp (B.sep l) hz' hz.1
    · exact Set.disjoint_left.mp (B.strip_sep x y) hz hw

lemma pot_all (B : Bank n) : B.pot univ 0 = Cake := by
  have eq : B.rest 0 = B.pieces none := by
    rw [rest,show Set.Icc (0:ℝ) 1 = Cake from rfl,inter_eq_self_of_subset_left B.valid.subset_cake,B.repr]
  unfold pot
  rw [eq]
  apply Set.Subset.antisymm
  · rintro z (hz|hz)
    · obtain ⟨l,_,h⟩ := Set.mem_iUnion₂.mp hz; exact (B.bundle _).subset_cake h
    · exact (B.bundle _).subset_cake hz
  · intro z hz
    rw [← B.cover] at hz
    obtain ⟨_|l,hl⟩ := Set.mem_iUnion.mp hz
    · exact Or.inr hl
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨l,mem_univ _,hl⟩)

def Enough (B : Bank n) (V : Profile n) (S D : Finset (Fin n)) (x : ℝ) :=
  ∀ i ∈ S, (∑ j ∈ D, B.deficit i j) ≤ (V i).val (B.rest x)

lemma initial_enough (hv : Booked B ε V) (hn : 0 < n) : B.Enough V univ univ 0 := by
  intro i _
  have H : (V i).val Cake = ∑ d, (V i).val (B.pieces d) := by
    rw [← B.cover]
    exact measureReal_iUnion_fintype B.disj (fun j => (B.bundle j).measurableSet)
  rw [hv.1 i,Fintype.sum_option] at H
  simp only [deficit,hv.2.1,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)]
  rw [rest,show Set.Icc (0:ℝ) 1 = Cake from rfl,inter_eq_self_of_subset_left B.valid.subset_cake,B.repr]
  linarith

def marks (B : Bank n) (S : Finset (Fin n)) (j : Fin n) (x : ℝ) :
    RWTree n (Fin n → ℝ) :=
  runFin n fun i => if i ∈ S then
    cutChartIntervalPoint B.reserve x i (B.readings i) (B.deficit i j) else .pure x

variable {S D : Finset (Fin n)}

def Marked (B : Bank n) (V : Profile n) (S : Finset (Fin n)) (j : Fin n) (x : ℝ)
    (m : Fin n → ℝ) :=
  ∀ i ∈ S, x ≤ m i ∧ m i ≤ 1 ∧ (V i).val (B.strip x (m i)) = B.deficit i j

lemma marks_spec (hv : Booked B ε V) (he : B.Enough V S D x)
    (hj : j ∈ D) (hx : x ∈ Cake) :
    RWTree.Spec V (B.Marked V S j x) (n*3) (B.marks S j x) := by
  have hn (i l) : 0 ≤ B.deficit i l := sub_nonneg.mpr (hv.2.2.1 i l).2
  have eq : n*3 = ∑ _i : Fin n, (3:ℕ) := by simp
  rw [eq]
  apply spec_runFin n (fun i y => i ∈ S → x ≤ y ∧ y ≤ 1 ∧
    (V i).val (B.strip x y) = B.deficit i j) (fun _ => 3)
  intro i
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have ht : B.deficit i j ≤ (restrictValuation (V i) B.reserve).val (Icc x 1) := by
      rw [restrictValuation_val _ _ measurableSet_Icc]
      exact (single_le_sum (f := B.deficit i) (fun l _ => hn i l) hj).trans (he _ hi)
    exact (cutChartIntervalPoint_spec V B.reserve x i _ _ B.valid hx.1 hx.2
      (hv.2.2.2 i) (hn i j) ht).mono_post fun y hy _ => by rw [strip_val]; exact hy
  · simp only [hi,ite_false]
    exact .pure fun h => h.elim

lemma enough_next (he : B.Enough V S D x) (hj : j ∈ D) {m : Fin n → ℝ}
    (hm : B.Marked V S j x m) (hi : i ∈ S) (hmin : ∀ u ∈ S, m i ≤ m u) :
    B.Enough V (S.erase i) (D.erase j) (m i) := by
  intro u hu
  have hus := (mem_erase.mp hu).2
  have hh := he u hus
  obtain ⟨hle,hle',_⟩ := hm _ hi
  rw [← B.strip_split hle hle',(V u).val_union_disjoint (B.strip_sep _ _)
    (B.rest_bundle _).measurableSet,← sum_erase_add _ _ hj] at hh
  have hmono : (V u).val (B.strip x (m i)) ≤ B.deficit u j := by
    rw [← (hm _ hus).2.2]
    exact (V u).val_mono (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le (hmin _ hus)⟩)
  linarith only [hh,hmono]

end Bank
end CakePrecision
