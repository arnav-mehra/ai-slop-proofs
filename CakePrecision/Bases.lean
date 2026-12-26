import CakePrecision.Inputs
import LeanCubic.UpperBound.MomentRounding
import LeanCubic.UpperBound.TrialToolkit

/-! Specialize the public moment-rounding protocol to one interval,
    n discounted base pieces and an unassigned reserve. -/
noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound MeasureTheory Set
variable {n : ℕ} {ε : ℝ}
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

abbrev Profile (n : ℕ) := Fin n → CakeValuation
abbrev Color (n : ℕ) := Option (Fin n)
abbrev Rounded (n : ℕ) := MomentRoundingResult n 1 (Color n)
def tol (n : ℕ) (ε : ℝ) := ε/(2*n)
def rates (n : ℕ) (ε : ℝ) : Color n → ℝ
  | none => ε/2
  | some _ => 1/n - tol n ε

def task (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1) :
    RecordedMomentProblem n n 1 (n*n) (Color n) where
  buyers := id
  rowScale := fun _ => 1
  hscale_nn := by simp
  cells := fun _ => ⟨0,1,true⟩
  hcells_valid := by simp [ChartCell.Valid]
  hcells_disj := fun i j hij => (hij (Subsingleton.elim _ _)).elim
  rate₀ := fun _ => rates n ε
  hrate_nn := by
    intro _ col
    cases col with
    | none => simp [rates]; positivity
    | some j => simp only [rates,tol]; field_simp; linarith
  hrate_sum := by
    intro _
    rw [Fintype.sum_option]
    simp only [rates,tol,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  hD_pos := by exact Nat.mul_pos hn hn
  momentColor := fun r => some (finProdFinEquiv.symm r).1
  momentReader := fun r => (finProdFinEquiv.symm r).2
  weightVal := fun _ _ => 1
  hweight_mem := by simp
  initVal := fun _ _ => 1

variable {V : Profile n} {hn : 0 < n} {he : 0 < ε} {hu : ε ≤ 1} {R : Rounded n}
lemma task_cake : (task hn he hu).chartSet = Cake := by
  change (⋃ _ : Fin 1, Cake) = Cake
  rw [iUnion_const]
lemma compatible (hV : Normal V) : (task hn he hu).Compatible V := by
  constructor
  · intro i _; exact (hV i).symm
  · intro i; rw [task_cake]; simp [task,hV i]

abbrev Good (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1) (V : Profile n) (R : Rounded n) :=
  Normal V ∧ (task hn he hu).ValidResult V (tol n ε) R

lemma base_values (h : Good hn he hu V R) (i j : Fin n) :
    1/(n:ℝ) - ε/n ≤ (V i).val (R.piece (some j)) ∧ (V i).val (R.piece (some j)) ≤ 1/n := by
  let P := task hn he hu
  let r : Fin (n*n) := finProdFinEquiv (j,i)
  have e : P.momentColor r = some j := by simp only [P,task,r,Equiv.symm_apply_apply]
  have e' : P.momentReader r = i := by simp only [P,task,r,Equiv.symm_apply_apply]
  have w {x : ℝ} (hx : x ∈ Cake) : P.weightFn r x = 1 := P.weightFn_eq_on_cell r 0 hx
  have p {x : ℝ} (hx : x ∈ Cake) : P.rateFn (some j) x = 1/n - tol n ε :=
    P.rateFn_eq_on_cell _ 0 hx
  have hh := h.2.2.2.2.2.2.2.2.2.2 r
  change |P.rowScale (P.momentReader r) * (∫ x in R.piece (P.momentColor r),
    P.weightFn r x ∂(V (P.buyers (P.momentReader r))).measure) -
    P.rowScale (P.momentReader r) * (∫ x in P.chartSet,
      P.rateFn (P.momentColor r) x * P.weightFn r x ∂(V (P.buyers (P.momentReader r))).measure)| ≤ _ at hh
  have b := h.2.1 (some j)
  rw [e,e',show P.buyers i = i from rfl,show P.rowScale i = 1 from rfl,task_cake,
    setIntegral_congr_fun (g := fun _ => (1:ℝ)) b.measurableSet (fun _ hx => w (b.subset_cake hx)),
    setIntegral_congr_fun (g := fun _ => 1/(n:ℝ) - tol n ε) measurableSet_cake
      (fun _ hx => by rw [p hx,w hx,mul_one]),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hh
  have hv := h.1 i
  unfold CakeValuation.val at *
  rw [hv,mul_one,one_mul,one_mul,one_mul,abs_le] at hh
  have eq : ε/(n:ℝ) = 2*tol n ε := by unfold tol; field_simp
  constructor <;> linarith

/-- A chart for each color, whose component readings are fixed across
    *all* inputs producing the public record. -/
structure Bank (n : ℕ) where
  pieces : Color n → Set ℝ
  bundle : ∀ i, IsCakeBundle (pieces i)
  disj : Pairwise (fun i j => Disjoint (pieces i) (pieces j))
  cover : (⋃ i, pieces i) = Cake
  reserve : Chart
  valid : reserve.Valid
  repr : reserve.toSet = pieces none
  baseVal : Fin n → Fin n → ℝ
  readings : Fin n → List ℝ

def Booked (B : Bank n) (ε : ℝ) (V : Profile n) :=
  Normal V ∧
  (∀ i j, B.baseVal i j = (V i).val (B.pieces (some j))) ∧
  (∀ i j, 1/(n:ℝ) - ε/n ≤ B.baseVal i j ∧ B.baseVal i j ≤ 1/n) ∧
  ∀ i, B.readings i = B.reserve.segs.map (fun s => (V i).val (Icc s.a s.b))

lemma seg_order {s t : ChartSeg} (_hs : s.Valid) (ht : t.Valid)
    (ht' : t.toSet.Nonempty) (hd : Disjoint s.toSet t.toSet) (he : s.a ≤ t.a) :
    s.Precedes t := by
  have hmem : t.a ∈ t.toSet := by
    obtain ⟨x,hx⟩ := ht'
    unfold ChartSeg.toSet at *
    split at hx <;> simp_all [ht.2.1]; linarith [hx.1,hx.2]
  have hnot : t.a ∉ s.toSet := fun h => Set.disjoint_left.mp hd h hmem
  unfold ChartSeg.Precedes
  cases e : s.rc
  · simp [ChartSeg.toSet,e,he] at hnot
    exact (lt_or_eq_of_le hnot).imp_right fun heq => ⟨heq,rfl⟩
  · simp [ChartSeg.toSet,e,he] at hnot
    exact .inl hnot

def segOf (c : ChartCell) : ChartSeg := ⟨c.a,c.b,c.rc⟩
lemma chart_of_record (h : Good hn he hu V R) (d : Color n) :
    ∃ W : Chart, W.Valid ∧ W.toSet = R.piece d ∧ ∀ s ∈ W.segs,
      ∃ r : Fin R.atoms.length, s = segOf (R.atoms.get r).cell := by
  classical
  let seg (i : Fin R.atoms.length) := segOf (R.atoms.get i).cell
  let I := Finset.univ.filter fun i => (R.atoms.get i).color = d ∧ (seg i).toSet.Nonempty
  let cmp (i j : Fin R.atoms.length) := decide ((seg i).a ≤ (seg j).a)
  let T := I.toList.mergeSort cmp
  have he (i) : i ∈ T ↔ (R.atoms.get i).color = d ∧ (seg i).toSet.Nonempty := by
    simp [T,I]
  have ho : T.Pairwise (fun i j => (seg i).a ≤ (seg j).a) := by
    have hh := List.pairwise_mergeSort (le := cmp)
      (by simp only [cmp,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp [cmp]; exact fun i j => le_total _ _) I.toList
    simpa [T,cmp] using hh
  have hd : T.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr I.nodup_toList
  have valid (i) : (seg i).Valid := (h.2.2.2.2.1 i).1
  refine ⟨⟨T.map seg⟩,⟨?_,?_⟩,?_,?_⟩
  · simp only [List.mem_map]; rintro _ ⟨i,_,rfl⟩; exact valid i
  · rw [List.pairwise_map]
    apply List.pairwise_iff_get.mpr
    intro i j hij
    have hn' : T.get i ≠ T.get j := fun e => hij.ne (hd.get_inj_iff |>.mp e)
    exact seg_order (valid _) (valid _) ((he _).mp (List.get_mem _ _)).2
      (h.2.2.2.2.2.1 hn') (List.pairwise_iff_get.mp ho i j hij)
  · ext x
    simp only [Chart.toSet,Set.mem_iUnion,List.mem_map,MomentRoundingResult.piece,List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨s,⟨i,hi,rfl⟩,hx⟩
      exact ⟨_,⟨List.get_mem _ i,((he i).mp hi).1⟩,hx⟩
    · rintro ⟨s,⟨hs,hd⟩,hx⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨_,⟨i,(he _).mpr ⟨hd,x,hx⟩,rfl⟩,hx⟩
  · simp only [List.mem_map]; rintro _ ⟨i,_,rfl⟩; exact ⟨i,rfl⟩

theorem public_bank {U : Profile n} (h : Good hn he hu U R) :
    ∃ B : Bank n, ∀ V, Good hn he hu V R → Booked B ε V := by
  choose W hw hW hs using chart_of_record h
  let B : Bank n := ⟨R.piece,h.2.1,h.2.2.1,by rw [h.2.2.2.1,task_cake],
    W none,hw none,hW none,fun i j => (U i).val (R.piece (some j)),
    fun i => (W none).segs.map fun s => (U i).val (Icc s.a s.b)⟩
  refine ⟨B,fun V hv => ?_⟩
  have eq (i : Fin n) (d : Color n) : ((W d).segs.map fun s => (U i).val (Icc s.a s.b)) =
      ((W d).segs.map fun s => (V i).val (Icc s.a s.b)) := by
    refine List.map_congr_left fun s ht => ?_
    obtain ⟨r,e⟩ := hs d s ht
    rw [← ChartSeg.val_toSet _ ((hw d).1 s ht).2.1,
        ← ChartSeg.val_toSet (V i) ((hw d).1 s ht).2.1,e]
    exact (h.2.2.2.2.2.2.1 r i).symm.trans (hv.2.2.2.2.2.2.1 r i)
  refine ⟨hv.1,fun i j => ?_,base_values h,fun i => eq i none⟩
  change (U i).val (R.piece (some j)) = (V i).val (R.piece (some j))
  rw [← hW (some j),(hw _).val_toSet_Icc,(hw _).val_toSet_Icc,eq]

end CakePrecision
