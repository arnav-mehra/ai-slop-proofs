import CakePrecision.Start

noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound MeasureTheory Set Tile
variable {b g c k n : ℕ} {a θ ε : ℝ} {A : Rows b g} {L : Board b g}
set_option maxHeartbeats 700000

def Normal (V : Fin n → CakeValuation) := ∀ i, (V i).val Cake = 1
def Perfect (ε : ℝ) (V : Fin n → CakeValuation) (X : Fin n → Set ℝ) :=
  IsAllocation X ∧ IsComplete X ∧ ∀ i j, |(V i).val (X j) - 1/n| ≤ ε
def Fair (ε : ℝ) (V : Fin n → CakeValuation) (X : Fin n → Set ℝ) :=
  Perfect ε V X ∧ ∀ i, 1/(n:ℝ) ≤ (V i).val (X i)
abbrev Protocol (n : ℕ) := RWTree n (Fin n → Set ℝ)
def Solves (ε : ℝ) (q : ℕ) (P : Protocol n) :=
  ∀ V, Normal V → RWTree.Spec V (Perfect ε V) q P
def SolvesFair (ε : ℝ) (q : ℕ) (P : Protocol n) :=
  ∀ V, Normal V → RWTree.Spec V (Fair ε V) q P

def Fits (L : Board b g) (l : Role b g) (v : CakeValuation) :=
  v.val Cake = 1 ∧ ∀ x, Knows L l x → v.val (Iic x) = pre L l x

lemma Fits.interval {l : Role b g} {v : CakeValuation} (h : Fits L l v)
    {x y : ℝ} (hx : Knows L l x) (hy : Knows L l y) (hl : x ≤ y) :
    v.val (Icc x y) = pre L l y - pre L l x := by
  rw [← h.2 _ hy,← h.2 _ hx]
  unfold CakeValuation.val
  rw [← measureReal_congr (Ioc_ae_eq_Icc (a := x) (b := y) (μ := v.measure)),
    ← measureReal_sdiff (Iic_subset_Iic.mpr hl) measurableSet_Iic,show Iic y \ Iic x = Ioc x y by ext; simp [and_comm]]

lemma sum_valuation {α : Type} (D : List α) (W : α → Set ℝ) (w : α → ℝ)
    (h : ∀ t ∈ D, W t ⊆ Cake ∧ 0 ≤ w t) :
    ∃ v : CakeValuation, ∀ X, MeasurableSet X →
      v.val X = total D (fun t => w t * volume.real (X ∩ W t)) := by
  induction D with
  | nil =>
    have : NullSingletonClass (0 : Measure ℝ) := ⟨fun x => by simp⟩
    exact ⟨CakeValuation.ofMeasure 0 (by simp),fun X _ => by
      simp [CakeValuation.ofMeasure,CakeValuation.val,Measure.real]⟩
  | cons t D ih =>
    obtain ⟨v,hv⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨hw,hn⟩ := h t (by simp)
    let μ := ENNReal.ofReal (w t) • volume.restrict (W t)
    have : IsFiniteMeasure (volume.restrict (W t)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
          exact (measure_mono hw).trans_lt (by simp [Cake])⟩
    have : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simp only [μ,smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have : NullSingletonClass μ := by
      refine ⟨fun x => ?_⟩
      simp [μ]
    have supp : (μ + v.measure) Cakeᶜ = 0 := by
      rw [add_apply,v.supp,add_zero]
      have e : Cakeᶜ ∩ W t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hx.1 (hw hx.2)
      simp [μ,Measure.restrict_apply measurableSet_cake.compl,e]
    have : NullSingletonClass (μ + v.measure) := ⟨fun x => by simp [add_apply]⟩
    refine ⟨CakeValuation.ofMeasure (μ + v.measure) supp,fun X hX => ?_⟩
    change (μ + v.measure).real X = _
    rw [measureReal_add_apply,tot_cons,← hv X hX]
    congr 1
    simp [μ,Measure.real,Measure.restrict_apply hX,ENNReal.toReal_mul,ENNReal.toReal_ofReal hn]

def Spread (L : Board b g) (l : Role b g) (W : Tile b g → Set ℝ) :=
  ∀ t ∈ L, W t ⊆ t.seg ∧ 0 < volume.real (W t) ∧
    (∀ x, t.inside x → t.knows l x → W t = t.seg)
def share (W : Tile b g → Set ℝ) (l : Role b g) (X : Set ℝ) (t : Tile b g) :=
  load l t / volume.real (W t) * volume.real (X ∩ W t)

lemma Arena.realize (h : Arena a θ A c L) (l : Role b g) {W : Tile b g → Set ℝ}
    (hw : Spread L l W) :
    ∃ v, Fits L l v ∧ ∀ X, MeasurableSet X → v.val X = total L (share W l X) := by
  obtain ⟨v,hv⟩ := sum_valuation L W (fun t => load l t / volume.real (W t)) (by
    intro t ht
    have ho := h.good _ ht
    exact ⟨(hw _ ht).1.trans ho.sub,div_nonneg
      (mul_nonneg (ho.nonneg l) (sub_nonneg.mpr ho.lt.le)) measureReal_nonneg⟩)
  refine ⟨v,⟨?_,?_⟩,hv⟩
  · rw [hv Cake measurableSet_cake,← h.norm l]
    refine tot_congr fun t ht => ?_
    rw [inter_eq_self_of_subset_right ((hw _ ht).1.trans (h.good _ ht).sub),
      div_mul_cancel₀ _ (hw _ ht).2.1.ne']
  · intro x hx
    rw [hv _ measurableSet_Iic,pre]
    refine tot_congr fun t ht => ?_
    have ho := h.good _ ht
    obtain ⟨hs,hp,he⟩ := hw t ht
    rcases le_or_gt x t.lo with hl|hl
    · have e : Iic x ∩ W t = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz =>
        (hs hz.2).1.not_ge (hz.1.trans hl)
      rw [(read_out l x ho.lt).1 hl,e]
      simp
    rcases le_or_gt t.hi x with hr|hr
    · have e : W t ⊆ Iic x := fun _ hz => (hs hz).2.trans hr
      rw [(read_out l x ho.lt).2 hr,inter_eq_self_of_subset_right e,div_mul_cancel₀ _ hp.ne']
    rw [he _ ⟨hl,hr⟩ (hx _ ht),ho.vol,load,len,mul_div_cancel_right₀ _ (sub_pos.mpr ho.lt).ne']
    rfl

def ordinary (l : Role b g) (X : Set ℝ) (t : Tile b g) :=
  t.weightAt l * volume.real (X ∩ t.seg)

lemma Arena.standard (h : Arena a θ A c L) (l : Role b g) :
    ∃ v, Fits L l v ∧ ∀ X, MeasurableSet X → v.val X = total L (ordinary l X) := by
  obtain ⟨v,hf,hv⟩ := h.realize l (W := Tile.seg)
    (fun t ht => ⟨Subset.rfl,by rw [(h.good _ ht).vol]; exact sub_pos.mpr (h.good _ ht).lt,by simp⟩)
  refine ⟨v,hf,fun X hX => ?_⟩
  rw [hv _ hX]
  refine tot_congr fun t ht => ?_
  rw [share,(h.good _ ht).vol,load,len,mul_div_cancel_right₀ _ (sub_pos.mpr (h.good _ ht).lt).ne']
  rfl

end CakePrecision
