import CakePrecision.Baseline
import CakePrecision.Upper

/-! The public theorem uses the history-based protocol definition, including
    validity and worst-case length on every reachable transcript. -/
noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound LeanCubic.LowerBound MeasureTheory Set Tile
variable {n q : ℕ} {ε : ℝ}
set_option maxHeartbeats 900000

abbrev Allocation (n : ℕ) := Fin n → Set ℝ
def Bounded (P : RWProtocol n) (V : Profile n) (q : ℕ) (post : Allocation n → Prop) :=
  ∀ rs, IsReachableTranscript P V rs →
    rs.length ≤ q ∧ ValidAction V (P.step rs) ∧ (∀ X, P.step rs = .done X → post X)

def Works (P : RWProtocol n) (q : ℕ) (post : Profile n → Allocation n → Prop) :=
  ∀ V, Normal V → Bounded P V q (post V)

/-- The lower bound only needs correctness on profiles where every cut
    has a unique answer. -/
def UniqueCuts (V : Profile n) :=
  ∀ (i : Fin n) (x y z : ℝ), 0 ≤ x → x ≤ y → y < z → z ≤ 1 →
    (V i).val (Icc x y) < (V i).val (Icc x z)
def WorksUnique (P : RWProtocol n) (q : ℕ) (ε : ℝ) :=
  ∀ V, Normal V → UniqueCuts V → Bounded P V q (Perfect ε V)

lemma spec_sound {P : Protocol n} {V : Profile n} {post : Allocation n → Prop}
    (hs : RWTree.Spec V post q P) : Bounded P.toProtocol V q post := by
  have aux {rs} (h : IsReachableTranscript P.toProtocol V rs) :
      ∃ (T : Protocol n) (r : ℕ), rs.length + r = q ∧ RWTree.Spec V post r T ∧
        ∀ ys, P.toProtocol.step (rs ++ ys) = T.stepAt ys := by
    induction h with
    | nil => exact ⟨P,q,by simp,hs,fun _ => rfl⟩
    | @snoc rs y _ hy ih =>
      obtain ⟨T,r,he,ht,ha⟩ := ih
      have e : P.toProtocol.step rs = T.stepAt [] := by simpa using ha []
      rw [e] at hy
      cases ht with
      | pure => exact False.elim hy
      | @eval r i a b next _ _ _ h =>
        rcases hy with ⟨_,_,_,rfl⟩
        refine ⟨_,r,by simp; omega,h,fun ys => ?_⟩
        rw [List.append_assoc,ha]; rfl
      | @cut r i a t next _ _ _ _ h =>
        obtain ⟨_,_,_,_,ha',hb,heq⟩ := hy
        refine ⟨next y,r,by simp; omega,h _ ha' hb heq,fun ys => ?_⟩
        rw [List.append_assoc,ha]; rfl
  intro rs hr
  obtain ⟨T,r,he,ht,ha⟩ := aux hr
  have e : P.toProtocol.step rs = T.stepAt [] := by simpa using ha []
  rw [e]
  refine ⟨by omega,?_⟩
  cases ht with
  | pure h => simpa [RWTree.stepAt,ValidAction]
  | eval h0 hab h1 _ => simp [RWTree.stepAt,ValidAction,h0,hab,h1]
  | cut h0 h1 ht0 ht1 _ => simp [RWTree.stepAt,ValidAction,h0,h1,ht0,ht1]

theorem upper_history (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ P : RWProtocol n, Works P (budget n ε) (Fair ε) := by
  obtain ⟨P,hP⟩ := upper hn he hu
  exact ⟨P.toProtocol,fun V hv => spec_sound (hP V hv)⟩

/-- Mixing in a little uniform mass makes ties impossible. The unperturbed
    inputs in the geometric argument may still have zero density. -/
lemma mix_exists (he : 0 < ε) (hu : ε ≤ 1) (v : CakeValuation) :
    ∃ w : CakeValuation, ∀ Y, w.val Y = (1-ε)*v.val Y + ε*uniformValuation.val Y := by
  let μ := ENNReal.ofReal (1-ε) • v.measure
  let ν := ENNReal.ofReal ε • uniformValuation.measure
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ν := ⟨by
    simp only [ν,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : NullSingletonClass (μ+ν) := ⟨fun x => by simp only [add_apply,μ,ν,smul_apply,
    measure_singleton,smul_zero,add_zero]⟩
  have hs : (μ+ν) Cakeᶜ = 0 := by
    simp only [add_apply,μ,ν,smul_apply,v.supp,uniformValuation.supp,smul_zero,add_zero]
  refine ⟨CakeValuation.ofMeasure (μ+ν) hs,fun Y => ?_⟩
  change (μ+ν).real Y = _
  rw [measureReal_add_apply]
  simp only [Measure.real,μ,ν,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal he.le,ENNReal.toReal_ofReal (sub_nonneg.mpr hu),CakeValuation.val]

variable {F : CakeValuation → CakeValuation}
def MixLaw (F : CakeValuation → CakeValuation) (ε : ℝ) :=
  ∀ v Y, (F v).val Y = (1-ε)*v.val Y + ε*uniformValuation.val Y

lemma MixLaw.valid (hm : MixLaw F ε) (he : 0 < ε) (hu : ε ≤ 1)
    {V : Profile n} (hV : Normal V) : Normal (F ∘ V) ∧ UniqueCuts (F ∘ V) := by
  constructor
  · intro i
    simp [hm _ _,hV i]
  · intro i x y z hx hxy hyz hz
    simp only [Function.comp_apply,hm _ _,uniformValuation_val_Icc hx hxy (hyz.le.trans hz),
      uniformValuation_val_Icc hx (hxy.trans hyz.le) hz]
    have hl := (V i).val_mono (show Icc x y ⊆ Icc x z from Icc_subset_Icc_right hyz.le)
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),mul_lt_mul_of_pos_left hyz he]

lemma MixLaw.undo (hm : MixLaw F ε) (he : 0 < ε)
    {V : Profile n} (hV : Normal V) {X : Allocation n} (hp : Perfect ε (F ∘ V) X) :
    Perfect (2*ε) V X := by
  refine ⟨hp.1,hp.2.1,fun i j => ?_⟩
  have hh := abs_le.mp (hp.2.2 i j)
  simp only [Function.comp_apply,hm _ _] at hh
  have sub := (hp.1.1 j).subset_cake
  have h0 := (V i).val_nonneg (X j)
  have h1 := ((V i).val_mono sub).trans_eq (hV i)
  have h2 := uniformValuation.val_nonneg (X j)
  have h3 := (uniformValuation.val_mono sub).trans_eq uniformValuation_val_cake
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,mul_le_mul_of_nonneg_left h1 he.le,
    mul_le_mul_of_nonneg_left h3 he.le,mul_nonneg he.le h0,mul_nonneg he.le h2]

end CakePrecision
