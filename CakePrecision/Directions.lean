import CakePrecision.Embedding
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace CakePrecision
set_option maxRecDepth 4000
open Finset
variable {b g c : ℕ} {A : Rows b g}

/-- Separation of the image of the box with the protected coordinates
    pinned to zero. The support bound supplies a concrete contradiction. -/
theorem Support.directions (hs : Support A c) : Directions A c := by
  intro S j hc
  let B : Vec g := fun i => if i ∈ S then 0 else 32
  let T : Vec g → Vec b := fun z k => dot (A k) z
  let C := T '' Set.Icc (-B) B
  let e (l : Fin b) : Vec b := fun k => if k = l then 1 else 0
  suffices h : e j ∈ C by
    obtain ⟨z,⟨hl,hr⟩,hz⟩ := h
    refine ⟨z,fun i hi => ?_,fun i => ?_,congrFun hz⟩
    · exact le_antisymm (by simpa [B,hi] using hr i) (by simpa [B,hi] using hl i)
    · have h : |z i| ≤ B i := abs_le.mpr ⟨hl i,hr i⟩
      exact h.trans (by unfold B; split <;> norm_num)
  by_contra h
  have hclosed : IsClosed C := (isCompact_Icc.image (f := T)
    (by unfold T dot; fun_prop)).isClosed
  have hconv : Convex ℝ C := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a d ha hd had
    refine ⟨a • x + d • y, convex_Icc (-B) B hx hy ha hd had, ?_⟩
    funext l
    simp only [T,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  obtain ⟨f,r,hr,hf⟩ := geometric_hahn_banach_point_closed hconv hclosed h
  let u : Vec b := fun l => f (e l)
  let z : Vec g := fun i => if i ∈ S then 0 else -32 * polarity (dualV A u i)
  have hz : z ∈ Set.Icc (-B) B := by
    have hp (i : Fin g) : |z i| ≤ B i := by
      unfold z B
      split <;> simp [abs_mul,pol_abs]
    exact ⟨fun i => (abs_le.mp (hp i)).1,fun i => (abs_le.mp (hp i)).2⟩
  have hlt := hr.trans (hf (T z) ⟨z,hz,rfl⟩)
  have eq : T z = ∑ l, dot (A l) z • e l := by
    funext k
    simp [T,Finset.sum_apply,e]
  have eq' : f (T z) = -32 * ∑ i, if i ∈ S then 0 else |dualV A u i| := by
    calc
      _ = ∑ l, u l * dot (A l) z := by
        rw [eq,map_sum]
        exact sum_congr rfl fun l _ => by rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := adjoint A u z
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold z
        split
        · simp
        · rw [← pol_mul (dualV A u i)]
          ring
  rw [eq'] at hlt
  change u j < _ at hlt
  linarith only [(hs u S hc).1,component u j,neg_le_abs (u j),hlt]

end CakePrecision
