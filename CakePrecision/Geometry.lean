import CakePrecision.Run
noncomputable section
namespace CakePrecision
open LeanCubic MeasureTheory Set Tile Finset
variable {b g c k n : ℕ} {a θ ε : ℝ} {A : Rows b g} {L : Board b g} {X : Fin n → Set ℝ}
set_option maxHeartbeats 800000

def portion (Y : Set ℝ) (t : Tile b g) := volume.real (Y ∩ t.seg)
def Mixed (Y : Set ℝ) (t : Tile b g) := 0 < portion Y t ∧ portion Y t < t.len
instance (Y : Set ℝ) (t : Tile b g) : Decidable (Mixed Y t) := by unfold Mixed; infer_instance
def boundary (Y : Set ℝ) (t : Tile b g) := if Mixed Y t then t.len else 0
def freeCost (Y : Set ℝ) (i : Fin g) (t : Tile b g) :=
  if i ∈ t.seen then 0 else t.f i * boundary Y t

lemma portion_sum (h : Arena a θ A c L) (hx : IsAllocation X) (he : IsComplete X)
    (t : Tile b g) (ht : t ∈ L) : ∑ j, portion (X j) t = t.len := by
  have hsub := (h.good t ht).sub
  have hset : (⋃ j, X j ∩ t.seg) = t.seg := by
    rw [← iUnion_inter,he,inter_eq_self_of_subset_right hsub]
  have hv := (h.good t ht).vol
  unfold portion
  rw [← measureReal_iUnion_fintype (μ := volume) (f := fun j => X j ∩ t.seg)
    (fun i j hij => (hx.2 hij).mono inter_subset_left inter_subset_left)
    (fun i => (hx.1 i).measurableSet.inter measurableSet_Ioc)
    (fun _ => measure_ne_top_of_subset inter_subset_right (by simp [Tile.seg])),hset,hv]

def focus (Y : Set ℝ) (i : Fin g) (d : Bool) (t : Tile b g) :=
  if Mixed Y t ∧ i ∉ t.seen then (if d then Y ∩ t.seg else t.seg \ Y) else t.seg

lemma focused (h : Arena a θ A c L) {Y : Set ℝ} (hy : MeasurableSet Y)
    (i : Fin g) (d : Bool) : Spread L (.inl i) (focus Y i d) := by
  intro t ht
  have ho := h.good _ ht
  unfold focus
  split
  · next hh =>
    refine ⟨by split; exact inter_subset_right; exact sdiff_subset,?_,?_⟩
    · split
      · exact hh.1.1
      · have e := measureReal_inter_add_sdiff (μ := volume) (s := t.seg) hy (by simp [Tile.seg])
        rw [inter_comm,ho.vol] at e
        unfold Mixed portion at hh
        linarith only [hh.1.2,e]
    · intro x hx he
      exact (hh.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he _ rfl hx,rfl⟩))).elim
  · exact ⟨Subset.rfl,by rw [ho.vol]; exact sub_pos.mpr ho.lt,by simp⟩

lemma variation (h : Arena a θ A c L) {Y : Set ℝ} (hy : MeasurableSet Y)
    (i : Fin g) (t : Tile b g) (ht : t ∈ L) :
    share (focus Y i true) (.inl i) Y t - share (focus Y i false) (.inl i) Y t =
      freeCost Y i t := by
  by_cases hi : i ∈ t.seen
  · simp [share,focus,freeCost,hi]
  by_cases hm : Mixed Y t
  · have hz : Y ∩ (t.seg \ Y) = ∅ := by ext; simp
    have he : Y ∩ (Y ∩ t.seg) = Y ∩ t.seg := by ext; simp
    have hp := (focused h hy i true _ ht).2.1
    simp only [focus,hm,hi,not_false_eq_true,and_self,ite_true] at hp
    simp only [share,focus,hm,hi,not_false_eq_true,and_self,ite_true,Bool.false_eq_true,
      ite_false,he,div_mul_cancel₀ _ hp.ne',hz,measureReal_empty,mul_zero,sub_zero,
      freeCost,boundary,load,weightAt]
  · simp [share,focus,freeCost,hm,boundary]

lemma boundary_bound (h : Arena a θ A c L) {locals : Prop} (hx : Terminal L ε X locals)
    (hg : 0 < g) (hc : 2*c ≤ g) (j : Fin n) :
    total L (boundary (X j)) ≤ 8*ε := by
  have hy := (hx.1.1 j).measurableSet
  have hi (i : Fin g) : total L (freeCost (X j) i) ≤ 2*ε := by
    obtain ⟨v,hv,ev⟩ := h.realize _ (focused h hy i true)
    obtain ⟨w,hw,ew⟩ := h.realize _ (focused h hy i false)
    have H := abs_le.mp (hx.2.2 (.inl i) (.inl rfl) _ hv j)
    have K := abs_le.mp (hx.2.2 (.inl i) (.inl rfl) _ hw j)
    rw [ev _ hy] at H
    rw [ew _ hy] at K
    rw [← tot_congr (variation h hy i),tot_sub]
    linarith only [H.2,K.1]
  have ht (t : Tile b g) (hm : t ∈ L) :
      (g:ℝ)/4*boundary (X j) t ≤ ∑ i, freeCost (X j) i t := by
    have ho := h.good _ hm
    have hn : 0 ≤ boundary (X j) t := by
      unfold boundary; split; exact sub_nonneg.mpr ho.lt.le; exact le_rfl
    have he : 2*t.seen.card ≤ g := by have := ho.few; omega
    have he' : 2*(t.seen.card:ℝ) ≤ g := by exact_mod_cast he
    have aux (i : Fin g) :
        boundary (X j) t/2 - (if i ∈ t.seen then (1:ℝ) else 0)*(boundary (X j) t/2)
        ≤ freeCost (X j) i t := by
      unfold freeCost
      split
      · simp
      · linarith only [mul_le_mul_of_nonneg_right (ho.bounds i).1 hn]
    apply le_trans _ (sum_le_sum fun i _ => aux i)
    rw [sum_sub_distrib,← sum_mul,sum_boole,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,show univ.filter (fun i => i ∈ t.seen) = t.seen by ext; simp]
    linarith only [mul_le_mul_of_nonneg_right he' hn]
  have H := tot_mono ht
  rw [tot_mul,← tot_sum] at H
  have K := H.trans (sum_le_sum fun i _ => hi i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at K
  apply le_of_mul_le_mul_left _ (show 0 < (g:ℝ) by positivity)
  linarith only [K]

def colored (C : Tile b g → Fin n) (j : Fin n) (t : Tile b g) :=
  if C t = j then t.len else 0

theorem coloring (h : Arena a θ A c L) {locals : Prop} (hx : Terminal L ε X locals) :
    ∃ C, ∀ t ∈ L, ∀ j, |colored C j t - portion (X j) t| ≤ boundary (X j) t := by
  classical
  have aux (t : Tile b g) (ht : t ∈ L) : ∃ j, 0 < portion (X j) t := by
    by_contra! e
    have he := sum_nonpos (s := univ) fun i _ => e i
    rw [portion_sum h hx.1 hx.2.1 t ht] at he
    exact he.not_gt (sub_pos.mpr (h.good _ ht).lt)
  have ne : Nonempty (Fin n) := by
    by_contra! hn
    have e := hx.2.1
    unfold LeanCubic.IsComplete at e
    simpa using (show (0:ℝ) ∈ ⋃ i, X i by rw [e]; exact zero_mem_cake)
  choose! C hc using aux
  refine ⟨C,fun t ht j => ?_⟩
  have hl := hc t ht
  have he := portion_sum h hx.1 hx.2.1 t ht
  have hn (i : Fin n) : 0 ≤ portion (X i) t := measureReal_nonneg
  have hu := (single_le_sum (f := fun i => portion (X i) t) (fun i _ => hn i) (mem_univ j)).trans_eq he
  unfold colored boundary
  by_cases hcj : C t = j
  · rw [ite_eq_left hcj,abs_of_nonneg (sub_nonneg.mpr hu)]
    rw [hcj] at hl
    split
    · linarith
    · next hm => exact le_of_eq (sub_eq_zero.mpr (le_antisymm (le_of_not_gt fun e => hm ⟨hl,e⟩) hu))
  · rw [ite_eq_right hcj,zero_sub,abs_neg,abs_of_nonneg (hn j)]
    by_cases hm : 0 < portion (X j) t
    · have hs := sum_le_sum_of_subset_of_nonneg (f := fun i => portion (X i) t)
        (subset_univ ({C t,j} : Finset (Fin n))) (fun i _ _ => hn i)
      rw [sum_pair hcj,he] at hs
      rw [ite_eq_left (show Mixed (X j) t from ⟨hm,by linarith⟩)]
      exact hu
    · split <;> linarith

end CakePrecision
