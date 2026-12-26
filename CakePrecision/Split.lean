import Mathlib.Algebra.BigOperators.Ring.Finset
import CakePrecision.Envelope

/-! One scalar decision works simultaneously for all global coordinates.
    All lengths are in units of 1/a and the short-child mass is u. -/
namespace CakePrecision
set_option maxRecDepth 4000

variable {θ p r x : ℝ}

/-- Corrections on complementary children cancel exactly. -/
theorem conserve {f b e : ℝ} (hx : 0 < x) (hx' : x < p) :
    x * (f + b * (e/x)) + (p-x) * (f + b * (-e/(p-x))) = p*f := by
  have hp := sub_pos.mpr hx'
  field_simp
  ring

/-- The projection changes by exactly e, and recorded coordinates with z=0 are fixed. -/
theorem projection {ι : Type} [Fintype ι] (A f z : ι → ℝ) (b e : ℝ)
    (ha : ∑ i, A i * z i = 1) :
    (∑ i, A i * (f i + b*z i*e)) = (∑ i, A i*f i) + b*e := by
  simp_rw [mul_add, show ∀ i, A i * (b*z i*e) = (A i*z i)*(b*e) from fun i => by ring]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ha, one_mul]

theorem split (hp : 0 < x) (hx : x+x ≤ p) (hr : 0 < r) (ht : 0 < θ)
    (hcap : θ*r ≤ 1) :
    ∃ u : ℝ, (∀ k : ℕ, (2:ℝ)^k*θ^63 ≤ 1 → score k u ≤ 8) ∧
      ∀ f z : ℝ, Safe θ p r f → |z| ≤ 32 →
        Safe θ x (r+(u-r*x)/x) (f+θ^4/64*z*((u-r*x)/x)) ∧
        Safe θ (p-x) (r+(-(u-r*x))/(p-x)) (f+θ^4/64*z*((-(u-r*x))/(p-x))) := by
  by_cases h : θ^64 ≤ x
  · obtain ⟨u,he,hu⟩ := round_sparse (r*x) (by positivity)
    refine ⟨u,fun k _ => hu k,fun f z hf hz => ⟨hf.update h le_rfl hx he hz,?_⟩⟩
    exact hf.update h (by linarith) (by linarith) (by rw [abs_neg]; exact he) hz
  · refine ⟨r*x,?_,?_⟩
    · intro k hk
      have small : r*x ≤ θ^63 := by
        calc
          _ ≤ r*θ^64 := mul_le_mul_of_nonneg_left (not_le.mp h).le hr.le
          _ = θ^63*(θ*r) := by ring
          _ ≤ θ^63 := mul_le_of_le_one_right (by positivity) hcap
      have hb := score_error k (r*x)
      rw [abs_of_pos (by positivity : 0 < r*x)] at hb
      have hb' := mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ 2^k by positivity)
      linarith only [hb,hb',hk, mul_pos hr hp]
    · intro f z hf _
      simp only [sub_self, neg_zero, zero_div, mul_zero, add_zero]
      exact ⟨hf.shrink hp (by linarith),hf.shrink (by linarith) (by linarith)⟩

end CakePrecision
