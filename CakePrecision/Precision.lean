import Mathlib.Analysis.Real.Sqrt
import CakePrecision.MatrixStep

/-! The parameter θ is the sixteenth root of n^(3/2) ε.
    These inequalities pay for amplification of the projection error. -/
namespace CakePrecision
set_option maxRecDepth 4000

noncomputable def parameter (n : ℕ) (ε : ℝ) :=
  Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((n:ℝ)*Real.sqrt n*ε))))

lemma param_pow {n : ℕ} {ε : ℝ} (he : 0 < ε) :
    parameter n ε ^16 = (n:ℝ)*Real.sqrt n*ε := by
  unfold parameter
  rw [show (16:ℕ) = 2*2*2*2 by decide,pow_mul,pow_mul,pow_mul]
  simp only [Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt (Real.sqrt (Real.sqrt ((n:ℝ)*Real.sqrt n*ε))))]
  repeat rw [Real.sq_sqrt (by positivity)]

lemma precision_scale {θ : ℝ} {k : ℕ} (ht : 0 < θ)
    (hk : 12 ≤ k) (hθ : (2:ℝ)^k*θ ≤ 1) :
    θ ≤ 1 ∧ (2:ℝ)^k*θ^63 ≤ 1 ∧ (2:ℝ)^k * (55*θ^16) ≤ scale θ := by
  have hk' : (4096:ℝ) ≤ 2^k := by
    calc
      _ = (2:ℝ)^12 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have h : 4096*θ ≤ 1 := (mul_le_mul_of_nonneg_right hk' ht.le).trans hθ
  have hu : θ ≤ 1 := by linarith
  have p (j : ℕ) (hj : 1 ≤ j) : θ^j ≤ θ := by
    simpa using pow_le_pow_of_le_one ht.le hu hj
  refine ⟨hu,(mul_le_mul_of_nonneg_left (p 63 (by decide)) (by positivity)).trans hθ,?_⟩
  calc
    _ = ((2:ℝ)^k * θ) * (55 * θ^11) * θ^4 := by ring
    _ ≤ 1 * (55 * θ^11) * θ^4 := by gcongr
    _ ≤ 1 * (55 * θ) * θ^4 := by gcongr; exact p 11 (by decide)
    _ ≤ scale θ := by
      unfold scale
      rw [div_eq_mul_inv,mul_comm (θ^4)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end CakePrecision
