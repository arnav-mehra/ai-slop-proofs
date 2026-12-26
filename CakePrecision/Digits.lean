import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! A multiscale lower bound on the number of signed binary digits. -/
namespace CakePrecision

noncomputable def gap (x : ℝ) := |x - round x|

noncomputable def score : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => gap x + score k (2*x)

lemma gap_nonneg (x : ℝ) : 0 ≤ gap x := abs_nonneg _

lemma gap_le (x : ℝ) : gap x ≤ |x| := by
  simpa [gap] using round_le x 0

lemma gap_add (x y : ℝ) : gap (x+y) ≤ gap x + gap y := by
  unfold gap
  refine (round_le _ (round x + round y)).trans ?_
  push_cast
  rw [show x + y - (↑(round x) + ↑(round y)) =
    (x - ↑(round x)) + (y - ↑(round y)) by ring]
  exact abs_add_le _ _

lemma score_add (k : ℕ) (x y : ℝ) : score k (x+y) ≤ score k x + score k y := by
  induction k generalizing x y with
  | zero => simp [score]
  | succ k ih =>
    simp only [score, mul_add]
    linarith only [gap_add x y, ih (2*x) (2*y)]

lemma gap_neg_le (x : ℝ) : gap (-x) ≤ gap x := by
  refine (round_le _ (-round x)).trans ?_
  rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
  exact le_rfl

lemma score_neg_le (k : ℕ) (x : ℝ) : score k (-x) ≤ score k x := by
  induction k generalizing x with
  | zero => simp [score]
  | succ k ih =>
    simp only [score, mul_neg]
    exact add_le_add (gap_neg_le _) (ih _)

lemma score_int (k : ℕ) (z : ℤ) : score k (z : ℝ) = 0 := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [score, show 2 * (z : ℝ) = ((2*z : ℤ) : ℝ) by push_cast; ring]
    rw [ih]
    simp [gap]

lemma score_error (k : ℕ) (x : ℝ) : score k x ≤ (2^k - 1) * |x| := by
  induction k generalizing x with
  | zero => simp [score]
  | succ k ih =>
    have h := ih (2*x)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    rw [score, pow_succ]
    linarith only [h, gap_le x]

lemma score_third (k : ℕ) : score k (1/3) = k / 3 ∧ score k (2/3) = k / 3 := by
  have h₁ : gap (1/3) = 1/3 := by norm_num [gap, round_eq_iff, round_eq]
  have h₂ : gap (2/3) = 1/3 := by norm_num [gap, round_eq_iff, round_eq]
  have shift (j : ℕ) (x : ℝ) : score j (x+1) = score j x := by
    apply le_antisymm
    · have b : score j 1 = 0 := by simpa using score_int j 1
      simpa [b] using score_add j x 1
    · have a := score_add j (x+1) (-1)
      have b : score j (-1) = 0 := by simpa using score_int j (-1)
      simpa [b] using a
  induction k with
  | zero => norm_num [score]
  | succ k ih =>
    rw [score, score, h₁, h₂, show (2:ℝ)*(1/3) = 2/3 by norm_num,
      show (2:ℝ)*(2/3) = 1/3+1 by norm_num, shift, ih.1, ih.2]
    push_cast
    constructor <;> ring

lemma third_cost (k : ℕ) (x : ℝ) :
    (k : ℝ)/3 ≤ score k x + (2^k-1) * |1/3 - x| := by
  calc
    _ = score k (1/3) := (score_third k).1.symm
    _ = score k (x+(1/3-x)) := by ring_nf
    _ ≤ _ := (score_add _ _ _).trans (add_le_add le_rfl (score_error _ _))

lemma score_dyadic (k : ℕ) (z : ℤ) : score k (2^z) ≤ 1 := by
  by_cases h : 0 ≤ z
  · lift z to ℕ using h
    have := score_int k (2^z)
    push_cast at this
    rw [zpow_natCast, this]
    norm_num
  · have aux (j : ℕ) (w : ℤ) (hw : w ≤ 0) :
        score j (2^w) ≤ 1 - (2:ℝ)^w := by
      induction j generalizing w with
      | zero =>
        simpa [score] using zpow_le_one_of_nonpos₀ (by norm_num : (1:ℝ) ≤ 2) hw
      | succ j ih =>
        by_cases hw' : w = 0
        · subst w
          have := score_int (j+1) 1
          simpa using this.le
        have hnext := ih (w+1) (by omega)
        rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm] at hnext
        have hb := gap_le ((2:ℝ)^w)
        rw [abs_of_pos (by positivity)] at hb
        rw [score]
        linarith only [hb,hnext]
    exact (aux k z (by omega)).trans (sub_le_self _ (by positivity))

lemma score_bits (k d m : ℕ) (z : ℤ) (h : m < 2^d) :
    score k (m * (2:ℝ)^z) ≤ d := by
  induction d generalizing m z with
  | zero =>
    have : m = 0 := by simpa using h
    subst m
    simpa using (score_int k 0).le
  | succ d ih =>
    rw [pow_succ] at h
    have half := ih (m/2) (z+1) (by omega)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at half
    have rest : score k ((↑(m%2) : ℝ) * 2^z) ≤ 1 := by
      rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with he|he
      · rw [he,Nat.cast_zero,zero_mul]
        have hz : score k 0 = 0 := by simpa using score_int k 0
        rw [hz]
        norm_num
      · simpa [he] using score_dyadic k z
    have hc : (m:ℝ) = (↑(m/2):ℝ) * 2 + ↑(m%2) := by
      exact_mod_cast (show m = m / 2 * 2 + m % 2 by omega)
    rw [show (m:ℝ)*2^z = (↑(m/2):ℝ)*(2^z*2) + (↑(m%2):ℝ)*2^z by
          conv => lhs; rw [hc]
          ring, Nat.cast_succ]
    exact (score_add _ _ _).trans (add_le_add half rest)

/-- Nearest-multiple rounding with a uniform budget at every scale. -/
theorem round_sparse (x : ℝ) (hx : 0 < x) :
    ∃ u : ℝ, |u-x| ≤ x/128 ∧ ∀ k, score k u ≤ 8 := by
  obtain ⟨z,hl,hr⟩ := exists_mem_Ico_zpow (show 0 < x/64 by positivity) (show (1:ℝ) < 2 by norm_num)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at hr
  set h : ℝ := 2^z
  have hp : 0 < h := by positivity
  have lo : 64 ≤ x/h := (le_div_iff₀ hp).mpr (by linarith)
  have hi : x/h < 128 := (div_lt_iff₀ hp).mpr (by linarith)
  have hl' := sub_half_lt_round (x/h)
  have hr' := round_le_add_half (x/h)
  have pos : (0:ℤ) ≤ round (x/h) := by
    exact_mod_cast (show (0:ℝ) ≤ ↑(round (x/h)) by linarith)
  let m := (round (x/h)).toNat
  have hm : (m:ℝ) = ↑(round (x/h)) := by
    exact_mod_cast Int.toNat_of_nonneg pos
  have small : m < 2^8 := by
    exact_mod_cast (show (m:ℝ) < 2^8 by linarith)
  refine ⟨m*h, ?_, fun k => ?_⟩
  · rw [hm, abs_sub_comm, show x - ↑(round (x/h))*h = (x/h - ↑(round (x/h)))*h by
      rw [sub_mul, div_mul_cancel₀ _ hp.ne'], abs_mul, abs_of_pos hp]
    have a := mul_le_mul_of_nonneg_right (abs_sub_round (x/h)) hp.le
    linarith
  · simpa using score_bits k 8 m z small

lemma score_cap (k : ℕ) (x : ℝ) : score k x ≤ (k:ℝ)/2 := by
  induction k generalizing x with
  | zero => simp [score]
  | succ k ih =>
    rw [score, Nat.cast_succ]
    have h : gap x ≤ 1/2 := abs_sub_round x
    linarith only [h,ih (2*x)]

end CakePrecision
