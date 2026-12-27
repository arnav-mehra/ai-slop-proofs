import CakePrecision.Balanced

/-! The precision-dependent upper bound and the tight cubic endpoint. -/
noncomputable section
namespace CakePrecision
open LeanCubic Real Zoom
variable {n J : ℕ} {ε : ℝ}
set_option maxHeartbeats 900000

def steps (n : ℕ) (ε : ℝ) := ⌈4*log (1/((n:ℝ)*ε))⌉₊

lemma steps_spec (hn : 0 < n) (he : 0 < ε) :
    (3/4)^steps n ε*cap n ≤ ε/16 := by
  have h : (3/4:ℝ)^steps n ε ≤ (n:ℝ)*ε := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    have s := Nat.le_ceil (4*log (1/((n:ℝ)*ε)))
    change 4*log (1/((n:ℝ)*ε)) ≤ (steps n ε:ℝ) at s
    rw [log_div one_ne_zero (by positivity),log_one] at s
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4))
      (Nat.cast_nonneg (steps n ε) : (0:ℝ) ≤ _)
    linarith
  unfold cap; field_simp; linarith

lemma charge_lt (hn : 2 ≤ n) (J : ℕ) :
    Zoom.charge n J < (129+4*J)*n^3 := by
  have pos : 0 < n := by omega
  have h : 0 < Zoom.cost n J := by unfold Zoom.cost; positivity
  have hz : 2*n^2 ≤ n^3 := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (n^2) hn]
  calc
    _ < 128*n^3+n*Zoom.cost n J := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt pos (by decide : 0 < 1)) h) _
    _ = 128*n^3+4*J*n^3+2*n^2 := by unfold Zoom.cost; ring
    _ ≤ _ := by nlinarith

theorem refined_upper (hn : 2 ≤ n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1) :
    (Qprop n ε:ℝ) ≤ (133+16*log (1/((n:ℝ)*ε)))*(n:ℝ)^3 := by
  have hn' : 0 < n := by omega
  have hq : Qprop n ε ≤ Zoom.charge n (steps n ε) :=
    Nat.sInf_le (balanced hn' he hu (steps_spec hn' he))
  have u : (Qprop n ε:ℝ) < (129+4*(steps n ε:ℝ))*(n:ℝ)^3 := by
    exact_mod_cast hq.trans_lt (charge_lt hn _)
  have r := log_nonneg ((one_le_div (by positivity : 0 < (n:ℝ)*ε)).mpr hu)
  apply u.le.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold steps; linarith [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) r)]

theorem sharp_bounds (hn : 2 ≤ n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1) (hhalf : ε < 1/2) :
    (n:ℝ)^3 * (1 + max 0 (log (1 / ((n:ℝ)*√n*ε)))) ≤ 2000000000000 * Qperf n ε ∧
    Qperf n ε ≤ Qprop n ε ∧
    (Qprop n ε:ℝ) ≤ (133+16*log (1/((n:ℝ)*ε)))*(n:ℝ)^3 := by
  obtain ⟨l,m,_⟩ := general_bounds hn he hu hhalf
  exact ⟨l,m,refined_upper hn he hu⟩

theorem endpoint_upper (hn : 2 ≤ n) : Qprop n (1/n) < 129*n^3 := by
  have hn' : 0 < n := by omega
  have e : (n:ℝ)*(1/n) = 1 := by field_simp
  have lim : (3/4:ℝ)^0*cap n ≤ (1/(n:ℝ))/16 := by rw [pow_zero,one_mul,cap]; field_simp; exact le_rfl
  have hq : Qprop n (1/n) ≤ Zoom.charge n 0 :=
    Nat.sInf_le (balanced hn' (by positivity) e.le lim)
  simpa using hq.trans_lt (charge_lt hn _)

theorem cubic_endpoint (hn : 3 ≤ n) :
    n^3 ≤ 2000000000000 * Qperf n (1/n) ∧ Qperf n (1/n) ≤ Qprop n (1/n) ∧
    Qprop n (1/n) < 129*n^3 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have e : (n:ℝ)*(1/n) = 1 := by field_simp
  have half : 1/(n:ℝ) < 1/2 := by rw [div_lt_div_iff₀ np (by norm_num)]; linarith
  obtain ⟨l,m,_⟩ := sharp_bounds (by omega : 2 ≤ n) (by positivity) e.le half
  have h : (n:ℝ)^3 ≤ 2000000000000 * Qperf n (1/n) :=
    le_trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (le_max_left _ _))) l
  exact ⟨by exact_mod_cast h,m,endpoint_upper (by omega)⟩

open LeanCubic.UpperBound

/-- At the only exceptional endpoint perfection alone needs no queries. -/
theorem half_free : Qperf 2 (1/2) = 0 := by
  let X : Allocation 2 := fun i => if i = 0 then Cake else ∅
  have ha : IsAllocation X := by
    constructor
    · intro i
      unfold X; split
      · exact VerifiedReturns.isCakeBundle_cake
      · exact VerifiedReturns.isCakeBundle_empty
    · intro i j h
      unfold X
      split <;> split <;> simp_all
  have hc : LeanCubic.IsComplete X := by
    ext x; simp [X]
  have hq : 0 ∈ feasible 2 (Perfect (1/2)) := by
    refine ⟨(RWTree.pure X : Protocol 2).toProtocol,fun V hv => spec_sound
      (.pure ⟨ha,hc,fun i j => ?_⟩)⟩
    have ub := ((V i).val_mono (ha.1 j).subset_cake).trans_eq (hv i)
    have lb := (V i).val_nonneg (X j)
    norm_num; rw [abs_le]; constructor <;> linarith
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hq)

/-- Every fixed exponent above 3/2 gives matching rates. The lower constant
deteriorates as the exponent decreases to 3/2. -/
theorem fixed_power {α : ℝ} (hn : 2 ≤ n) (ha : 3/2 < α) (he : 0 < ε)
    (hu : (n:ℝ)^α*ε ≤ 1) :
    (2*α-3)*(n:ℝ)^3*log (1/ε) ≤ 4000000000000*α*Qperf n ε ∧
    Qperf n ε ≤ Qprop n ε ∧ (Qprop n ε:ℝ) ≤ 180*(n:ℝ)^3*log (1/ε) := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have l2 := log_two_gt_d9.trans_le (log_le_log (by norm_num) h2)
  have le := log_le_log (by positivity) hu
  rw [log_mul (by positivity) he.ne',log_rpow np,log_one] at le
  have big : 1 < log (1/ε) := by
    rw [log_div one_ne_zero he.ne',log_one]; nlinarith
  have u : (n:ℝ)*ε ≤ 1 := by
    rw [← log_le_log_iff (by positivity) one_pos,log_mul np.ne' he.ne',log_one]; nlinarith
  have hf : ε < 1/2 := by
    rw [← log_lt_log_iff he (by norm_num),log_div one_ne_zero (by norm_num),log_one]
    rw [log_div one_ne_zero he.ne',log_one] at big
    linarith [log_two_lt_d9]
  obtain ⟨l,m,r⟩ := sharp_bounds hn he u hf
  refine ⟨?_,m,?_⟩
  · have w : (2*α-3)*log (1/ε) ≤ 2*α*(1+max 0 (log (1/((n:ℝ)*√n*ε)))) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right _ _) 1)
        (by linarith : 0 ≤ 2*α))
      rw [log_div one_ne_zero he.ne',log_div one_ne_zero (by positivity),
        log_mul (by positivity) he.ne',log_mul np.ne' (by positivity),log_sqrt np.le,log_one]
      linarith
    linarith only [mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (n:ℝ)^3),
      mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ α)]
  · have w : 133+16*log (1/((n:ℝ)*ε)) ≤ 180*log (1/ε) := by
      rw [log_div one_ne_zero he.ne',log_one] at big
      rw [log_div one_ne_zero (by positivity),log_mul np.ne' he.ne',
        log_div one_ne_zero he.ne',log_one]; linarith
    linarith only [r,mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (n:ℝ)^3)]

end CakePrecision
