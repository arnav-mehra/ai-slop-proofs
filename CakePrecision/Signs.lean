import CakePrecision.Precision
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin

/-! A finite sign construction. The clipped test controls the effect of
    erasures and the untruncated first moment with the same sample. -/
noncomputable section
namespace CakePrecision
set_option maxRecDepth 4000
open Finset
open scoped BigOperators
variable {b : ℕ}
abbrev Coin (b : ℕ) := Fin b → Bool
def signV (s : Coin b) : Vec b := fun i => if s i then 1 else -1
def energy (x : Vec b) := ∑ i, (x i)^2
def test (x : ℝ) := min 1 |x| - |x|/6

lemma test_lip (x y : ℝ) : test x - test y ≤ |x-y| := by
  have h := abs_sub_abs_le_abs_sub x y
  have h' := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y] at h'
  unfold test
  rcases le_total |x| 1 with hx | hx <;> rcases le_total |y| 1 with hy | hy <;>
    simp [hx, hy] <;> linarith [abs_nonneg (x-y)]

lemma test_low (x : ℝ) :
    x^2/2 - x^4/16 - (1+x^2)/12 ≤ test x := by
  have h : |x|/6 ≤ (1+x^2)/12 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  unfold test
  rcases le_total 1 |x| with hx|hx
  · rw [min_eq_left hx]
    nlinarith [sq_nonneg (x^2-4)]
  · rw [min_eq_right hx]
    nlinarith [sq_abs x, pow_nonneg (sq_nonneg x) 2, abs_nonneg x]

def flipCoins (P : Fin b → Prop) [DecidablePred P] : Equiv.Perm (Coin b) :=
  Equiv.piCongrRight (fun i => if P i then (⟨(!·),(!·), by intro x; cases x <;> rfl,
    by intro x; cases x <;> rfl⟩ : Bool ≃ Bool) else Equiv.refl _)

lemma symm_sign (P : Fin b → Prop) [DecidablePred P] (F : Coin b → ℝ) :
    (𝔼 s, F s) + (𝔼 s, F s) = 𝔼 s, (F s + F (flipCoins P s)) := by
  rw [expect_add_distrib]
  exact congrArg _ (Fintype.expect_equiv (flipCoins P) F (fun s => F (flipCoins P s))
    (by intro s; simp [flipCoins,Equiv.piCongrRight]; congr 1; funext i; by_cases h : P i <;> simp [h]))

lemma flip_at (P : Fin b → Prop) [DecidablePred P] (s : Coin b) (i : Fin b) :
    signV (flipCoins P s) i = if P i then -signV s i else signV s i := by
  by_cases h : P i <;> cases hs : s i <;>
    simp [signV,flipCoins,Equiv.piCongrRight,h,hs]

lemma moments (u : Vec b) (T : Finset (Fin b)) :
    (𝔼 s : Coin b, (∑ i ∈ T, signV s i*u i)^2) = ∑ i ∈ T, u i ^ 2 ∧
    (𝔼 s : Coin b, (∑ i ∈ T, signV s i*u i)^4) ≤ 3*(∑ i ∈ T, u i ^ 2)^2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    let X (s : Coin b) := ∑ j ∈ T, signV s j * u j
    let Y (s : Coin b) := signV s i * u i + X s
    have hf (s : Coin b) : Y (flipCoins (· = i) s) = -signV s i * u i + X s := by
      unfold Y X
      rw [flip_at,ite_eq_left rfl]
      congr 1
      exact sum_congr rfl fun j hj => by
        rw [flip_at,ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))]
    have E (s : Coin b) :
        Y s ^ 2 + Y (flipCoins (· = i) s) ^ 2 = 2 * (u i ^ 2 + X s ^ 2) ∧
        Y s ^ 4 + Y (flipCoins (· = i) s) ^ 4 =
          2 * (u i ^ 4 + 6 * u i ^ 2 * X s ^ 2 + X s ^ 4) := by
      rw [hf]
      change (signV s i * u i + X s)^2 + _ = _ ∧ (signV s i * u i + X s)^4 + _ = _
      cases h : s i <;> simp only [signV,h,Bool.false_eq_true,ite_false,ite_true] <;>
        constructor <;> ring
    have h2 := symm_sign (· = i) (fun s => Y s ^ 2)
    have h4 := symm_sign (· = i) (fun s => Y s ^ 4)
    simp_rw [fun s => (E s).1, ← mul_expect,expect_add_distrib,expect_const univ_nonempty] at h2
    simp_rw [fun s => (E s).2, ← mul_expect,expect_add_distrib,expect_const univ_nonempty] at h4
    simp only [sum_insert hi]
    change (𝔼 s, Y s ^ 2) = _ ∧ (𝔼 s, Y s ^ 4) ≤ _
    change (𝔼 s, X s ^ 2) = _ ∧ (𝔼 s, X s ^ 4) ≤ _ at ih
    rw [ih.1] at h2
    rw [← mul_expect,ih.1] at h4
    constructor
    · linarith
    · linarith only [ih.2,h4,sq_nonneg (u i ^ 2)]

lemma expected_test {u : Vec b} (hu : energy u = 1) :
    7/48 ≤ 𝔼 s : Coin b, test (dot (signV s) u) := by
  have h := moments u univ
  unfold energy at hu
  rw [hu] at h
  refine le_trans ?_ (expect_le_expect (s := univ) fun s _ => test_low (dot (signV s) u))
  simp only [dot,expect_sub_distrib,← expect_div,expect_add_distrib,expect_const univ_nonempty,h.1]
  linarith only [h.2]

end CakePrecision
