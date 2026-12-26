import CakePrecision.Digits
set_option maxRecDepth 4000

/-! Constant-bit refinement, in lengths normalized by a = nb/3.
    θ = D^(1/16). This uses a polynomial envelope instead of logs. -/
namespace CakePrecision

/-- A bound on one normalized child step. -/
theorem growth {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1+t/128)^64 ≤ 1+t := by
  let a := 1+t/128
  have ha : 1 ≤ a := by unfold a; linarith
  have hap : 0 < a := by linarith
  have hinv : 1-t/128 ≤ a⁻¹ := by
    rw [← one_div, le_div_iff₀ hap]
    unfold a
    nlinarith [sq_nonneg t]
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -(t/128) by linarith) 64
  norm_num only [Nat.cast_ofNat] at hb
  rw [← sub_eq_add_neg] at hb
  have hc := hb.trans (pow_le_pow_left₀ (by linarith) hinv 64)
  rw [inv_pow] at hc
  have hlow : 1-t/2 ≤ (a^64)⁻¹ := by linarith only [hc]
  have hd : (1+t)⁻¹ ≤ 1-t/2 := by
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1+t)]
    nlinarith
  exact (inv_le_inv₀ (by positivity : 0 < 1+t) (by positivity : 0 < a^64)).mp (hd.trans hlow)

/-- An envelope controls the auxiliary density r and one global density f. -/
structure Safe (θ p r f : ℝ) : Prop where
  theta_pos : 0 < θ
  theta_le : θ ≤ 1
  len_pos : 0 < p
  scalar_pos : 0 < r
  control : ∃ F : ℝ, 1 ≤ F ∧ r ≤ F ∧ θ*F ≤ 1 ∧ F^64*p ≤ 1 ∧
    |f-1| ≤ θ/2*(F-1)

variable {θ p r f : ℝ}

theorem initial (ht : 0 < θ) (hu : θ ≤ 1) (hp : 0 < p) (h : p ≤ 1) :
    Safe θ p 1 1 :=
  ⟨ht,hu,hp,one_pos,1,le_rfl,le_rfl,by simpa,by simpa,by simp⟩

theorem Safe.bounds (h : Safe θ p r f) : 1/2 ≤ f ∧ f ≤ 3/2 ∧ θ*r ≤ 1 := by
  obtain ⟨F,_,hr,hf,_,hd⟩ := h.control
  have ht := h.theta_pos
  rw [abs_le] at hd
  refine ⟨by linarith, by linarith, (mul_le_mul_of_nonneg_left hr ht.le).trans hf⟩

theorem Safe.shrink (h : Safe θ p r f) {s : ℝ} (hs : 0 < s) (hh : s ≤ p) :
    Safe θ s r f := by
  obtain ⟨F,hF,hR,hb,he,hf⟩ := h.control
  exact ⟨h.theta_pos,h.theta_le,hs,h.scalar_pos,F,hF,hR,hb,
    (mul_le_mul_of_nonneg_left hh (by positivity)).trans he,hf⟩

/-- For the short child take s=x. For its sibling take s=p−x with opposite error e. -/
theorem Safe.update (h : Safe θ p r f) {x s e z : ℝ}
    (hx : θ^64 ≤ x) (hxs : x ≤ s) (hsp : s+x ≤ p)
    (herr : |e| ≤ r*x/128) (hz : |z| ≤ 32) :
    Safe θ s (r + e/s) (f + θ^4/64*z*(e/s)) := by
  obtain ⟨F,hF,hR,_,he,hf⟩ := h.control
  have ht := h.theta_pos
  have hr := h.scalar_pos
  have hθ := h.theta_le
  have hfp : 0 < F := by linarith
  have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs := hxp.trans_le hxs
  let t := x/s
  have tp : 0 ≤ t := by unfold t; positivity
  have tu : t ≤ 1 := (div_le_one hs).mpr hxs
  let G := F*(1+t/128)
  have hg : 0 < G := by unfold G; positivity
  have hinc : F ≤ G := by unfold G; nlinarith
  have hcost : G^64*s ≤ 1 := by
    unfold G
    rw [mul_pow,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ F^64)) he
    calc
      _ ≤ (1+t)*s := mul_le_mul_of_nonneg_right (growth tp tu) hs.le
      _ = s+x := by unfold t; rw [add_mul,one_mul,div_mul_cancel₀ _ hs.ne']
      _ ≤ p := hsp
  have hgθ : θ*G ≤ 1 := by
    by_contra! hn
    have hh : 1 < (θ*G)^64 := one_lt_pow₀ hn (by decide)
    rw [mul_pow,mul_comm] at hh
    exact hh.not_ge ((mul_le_mul_of_nonneg_left (hx.trans hxs) (by positivity : 0 ≤ G^64)).trans hcost)
  have hratio : |e/s| ≤ r*t/128 := by
    rw [abs_div,abs_of_pos hs]
    exact (div_le_div_of_nonneg_right herr hs.le).trans_eq (by unfold t; ring)
  have hsmall : 0 < r + e/s := by
    have hhalf : r*t/128 < r := by nlinarith
    linarith only [(abs_le.mp hratio).1,hhalf]
  have hbudget : |e/s| ≤ G-F := by
    apply hratio.trans
    unfold G
    nlinarith
  have hr' : r+e/s ≤ G := by linarith [(le_abs_self (e/s)).trans hbudget]
  have hfactor : |θ^4/64*z| ≤ θ/2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < θ^4/64)]
    have powle : θ^4 ≤ θ := by
      simpa using pow_le_pow_of_le_one ht.le hθ (show 1 ≤ 4 by decide)
    nlinarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ θ^4/64)]
  refine ⟨ht,hθ,hs,hsmall,G,hF.trans hinc,hr',hgθ,hcost,?_⟩
  rw [show f + θ^4/64*z*(e/s)-1 = f-1 + θ^4/64*z*(e/s) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (θ^4/64*z)]
  have hb := mul_le_mul hfactor hbudget (abs_nonneg _) (by positivity)
  linarith only [hb,hf]
end CakePrecision
