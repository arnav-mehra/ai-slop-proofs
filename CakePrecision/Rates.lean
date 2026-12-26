import CakePrecision.Unique

/-! Explicit constants and logarithms. All arithmetic is over the reals
    except for query budgets and the number of scored scales. -/
noncomputable section
namespace CakePrecision
open LeanCubic Real
variable {n q : ℕ} {ε : ℝ}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def difficulty (n : ℕ) (ε : ℝ) := 1 + max 0 (log (1 / ((n:ℝ)*√n*ε)))

lemma upper_rate (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1) :
    (budget n ε : ℝ) ≤ 60 * (n:ℝ)^3 * (1 + log (n/ε)) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : (0:ℝ) < n := by positivity
  have eq : log (2 * (n:ℝ) * ((n*n:ℕ):ℝ) / tol n ε) =
      2 * log 2 + 4 * log n - log ε := by
    rw [tol,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_div he.ne' (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) np.ne',log_mul np.ne' np.ne']
    ring
  have ln := log_nonneg hn'
  have le := log_nonpos he.le hu
  have hr : (rounds n ε : ℝ) ≤ 4*(1 + log (n/ε)) := by
    rw [rounds,eq,Nat.cast_add,Nat.cast_one,log_div np.ne' he.ne']
    have h0 : 0 ≤ 2*log 2 + 4*log n - log ε := by linarith [log_two_gt_d9]
    linarith only [Nat.ceil_lt_add_one h0,log_two_lt_d9,le]
  have hlog := log_nonneg ((one_le_div he).mpr (hu.trans hn'))
  have hsq : (n:ℝ)^2 ≤ (n:ℝ)^3*(1+log (n/ε)) :=
    (pow_le_pow_right₀ hn' (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  unfold budget
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ (n:ℝ)^3 by positivity),
    hsq,sq_nonneg (n:ℝ)]

lemma eps_le (hn : 0 < n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1) : ε ≤ 1 :=
  (le_mul_of_one_le_left he.le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)).trans hu

theorem lower_rate {P : RWProtocol n} (hn : 3000 ≤ n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1)
    (hp : WorksUnique P q ε) :
    (n:ℝ)^3 * difficulty n ε ≤ 2000000000000 * q := by
  have hn' : 0 < n := by omega
  have hl : Play n (2*ε) q := hp.play he (eps_le hn' he hu)
  have hb := play_cubic hn (by linarith only [hu] : (n:ℝ)*(2*ε) ≤ 2) hl
  have hc : (n:ℝ)^3 ≤ 7520256000*q := by exact_mod_cast hb
  let D := (n:ℝ)*√n*ε
  let L := log (1/D)
  have hd : 0 < D := by unfold D; positivity
  have nn : 0 ≤ (n:ℝ)^3 := by positivity
  have q0 : 0 ≤ (q:ℝ) := by positivity
  by_cases hh : L ≤ 192
  · have hl' : difficulty n ε ≤ 193 := by
      change 1 + max 0 L ≤ 193
      linarith only [max_le (by norm_num : (0:ℝ) ≤ 192) hh]
    linarith only [hc,q0,mul_le_mul_of_nonneg_left hl' nn]
  let k := ⌊L / 16⌋₊
  have hk : 12 ≤ k := (Nat.le_floor (by push_cast; linarith))
  have hk' : (k:ℝ) ≤ L/16 := Nat.floor_le (by linarith)
  have hprec : (2:ℝ)^(16*k)*((n:ℝ)*√n*(2*ε)) ≤ 1 := by
    rw [show (2:ℝ)^(16*k)*((n:ℝ)*√n*(2*ε)) = (2:ℝ)^(16*k+1)*D by
      unfold D; rw [pow_succ]; ring,← le_div_iff₀ hd,← log_le_log_iff (by positivity) (by positivity),
      log_pow]
    push_cast
    change (16*(k:ℝ)+1)*log 2 ≤ L
    linarith only [hk',hh,log_two_lt_d9,
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hcost : (n:ℝ)^3*k ≤ 442368000*q := by
    exact_mod_cast play_lower hn (by positivity : 0 < 2*ε) hk hprec hl
  have he' : difficulty n ε ≤ 16*(k:ℝ) + 17 := by
    change 1 + max 0 L ≤ _
    rw [max_eq_right (by linarith : 0 ≤ L)]
    have hfl : L/16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  linarith only [hcost,hc,q0,mul_le_mul_of_nonneg_left he' nn]

lemma high_logs (hn : 3000 ≤ n) (he : 0 < ε) (hu : (n:ℝ)^2*ε ≤ 1) :
    (n:ℝ)*ε ≤ 1 ∧ log (1/ε) ≤ 4*difficulty n ε ∧ 1 + log (n/ε) ≤ 3*log (1/ε) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have np : 0 < (n:ℝ) := by linarith
  have ht := log_le_log (by positivity) hu
  rw [log_mul (by positivity) he.ne',log_pow,log_one] at ht
  push_cast at ht
  have hl := log_two_gt_d9.trans_le (log_le_log (by norm_num) hn')
  refine ⟨(mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) he.le).trans hu,?_,?_⟩
  · rw [difficulty,log_div one_ne_zero he.ne',log_div one_ne_zero (by positivity),
      log_mul (by positivity) he.ne',log_mul np.ne' (by positivity),log_sqrt np.le,log_one]
    linarith only [ht,le_max_right 0 (0 - (log n + log n/2 + log ε))]
  · rw [log_div np.ne' he.ne',log_div one_ne_zero he.ne',log_one]
    linarith

end CakePrecision
