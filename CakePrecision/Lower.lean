import CakePrecision.Readout

noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound Tile Finset
variable {b g c k n q : ℕ} {a θ ε : ℝ} {A : Rows b g} {L : Board b g} {X : Fin n → Set ℝ}
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

lemma part_cost (L : Board b g) (v : Tile b g → ℝ) (k : ℕ) :
    (∑ s, score k (part L v s)) ≤ total L fun t => score k (v t) := by
  have hz : score k 0 = 0 := by simpa using score_int k 0
  induction L with
  | nil => simp [part,hz]
  | cons t L ih =>
    have he (s : Fin b) : score k (part (t::L) v s) ≤
        (if s = t.tag then score k (v t) else 0) + score k (part L v s) := by
      simp only [part,tot_cons]
      split
      · exact score_add _ _ _
      · simp
    apply (sum_le_sum fun s _ => he s).trans
    rw [sum_add_distrib,tot_cons]
    simpa using add_le_add (le_refl (score k (v t))) ih

lemma price_lower (hk : k ≠ 0) (L : Board b g) (a : ℝ) (c : ℕ) (C : Tile b g → Fin n) :
    c * (∑ j, ∑ s, score k (part L (amt a C j) s)) ≤ total L (price a c k) := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => part_cost L (amt a C j) k)
    (Nat.cast_nonneg _)).trans
  rw [tot_sum,← tot_mul]
  refine tot_mono fun t _ => ?_
  have hz : score k 0 = 0 := by simpa using score_int k 0
  have he (j) : score k (amt a C j t) = if C t = j then score k (t.mass a) else 0 := by
    unfold amt colored mass
    split <;> simp [hz,mul_assoc]
  simp_rw [he]
  simp [price,charge,hk]

lemma score_required (hz : ∀ s, dot (A s) (fun _ => 1) = 0) (hp : Params a θ A c k) (hs : Support A c)
    (h : Arena a θ A c L) (hx : Terminal L ε X) (he : 0 < ε)
    (hn : 0 < n) (hb : 0 < b) (hbn : b ≤ n) (hc : 2*c ≤ g) (hnorm : a = (n:ℝ)*b/3)
    (hk : 12 ≤ k) (hd : θ^16 = (n:ℝ)*Real.sqrt n*ε)
    (hscale : (2:ℝ)^k*(55*θ^16) ≤ scale θ) :
    (c:ℝ)*(n*(b*k/4)) ≤ total L (price a c k) := by
  obtain ⟨C,hC⟩ := coloring h hx
  apply le_trans _ (price_lower (k := k) (by omega) L a c C)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  suffices H : ∀ j, (b:ℝ)*k/4 ≤ ∑ s, score k (part L (amt a C j) s) by
    simpa using sum_le_sum (s := univ) fun j _ => H j
  intro j
  let v := amt a C j
  let E := ∑ s, |1/3 - part L v s|
  have he0 : 0 ≤ E := sum_nonneg fun _ _ => abs_nonneg _
  have ht := hp.ht
  have hab : scale θ * E ≤ (55 * θ^16) * b := by
    apply (label_error hz hp hs h hx he hn hb hc hnorm hC j).trans
    have hb' : Real.sqrt b ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hbn)
    have hn' : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have he' : 9*ε + 156 * Real.sqrt b * ε ≤ 165 * Real.sqrt n * ε := by
      linarith only [mul_le_mul_of_nonneg_right hb' he.le,mul_le_mul_of_nonneg_right hn' he.le]
    refine (mul_le_mul_of_nonneg_left he' hp.ha.le).trans_eq ?_
    rw [hd,hnorm]; ring
  have hE : (2:ℝ)^k * E ≤ b := by
    apply le_of_mul_le_mul_left _ (show 0 < scale θ by unfold scale; positivity)
    linarith only [mul_le_mul_of_nonneg_left hab (show 0 ≤ (2:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  have HH := sum_le_sum (s := univ) fun s => fun _ => third_cost k (part L v s)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum] at HH
  have H12 : (12:ℝ) ≤ k := by exact_mod_cast hk
  unfold E at he0 hE
  change _ ≤ ∑ s, score k (part L v s)
  linarith only [HH,hE,he0,mul_le_mul_of_nonneg_left H12 (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

lemma roles_exist (hg : 0 < g) (hn : g + b ≤ n) :
    ∃ ρ : Fin n → Role b g, Function.Surjective ρ := by
  have : Nonempty (Role b g) := ⟨.inl ⟨0,hg⟩⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Role b g) ≤ Fintype.card (Fin n) by simpa [Role])
  exact ⟨Function.invFun f,(Function.leftInverse_invFun f.injective).surjective⟩

lemma charge_all (hz : ∀ s, dot (A s) (fun _ => 1) = 0) (hp : Params a θ A c k) (hs : Support A c)
    (hn : 6 ≤ n) (hb : 0 < b) (hpop : g+b ≤ n) (hc : 2*c ≤ g) (hnorm : a = (n:ℝ)*b/3)
    (he : 0 < ε) (hk : 12 ≤ k) (hd : θ^16 = (n:ℝ)*Real.sqrt n*ε)
    (hscale : (2:ℝ)^k*(55*θ^16) ≤ scale θ)
    (hP : Play n ε q) :
    c*(n*b)*k ≤ 384*q := by
  obtain ⟨ρ,hr⟩ := roles_exist hp.hg hpop
  obtain ⟨L,hL,hcost⟩ := arena_start (by omega) hp hb
  rw [allowance,ite_eq_right (by omega : k ≠ 0)] at hcost
  obtain ⟨M,X,hM,hX,hpay⟩ := hP ρ (fun l _ => hr l) hp hL
  have hlow := score_required hz hp hs hM hX he (by omega) hb (by omega) hc hnorm hk hd hscale
  have h6 : (6:ℝ) ≤ n := by exact_mod_cast hn
  have res : (c:ℝ)*(n*b)*k ≤ 384*q := by
    linarith only [hlow,hcost,hpay,mul_le_mul_of_nonneg_right h6
      (show 0 ≤ (b:ℝ)*c*k by positivity)]
  exact_mod_cast res

/-- Lower bound on every bounded deterministic query tree for additive perfection. -/
theorem play_lower (hn : 3000 ≤ n) (he : 0 < ε) (hk : 12 ≤ k)
    (hprec : (2:ℝ)^(16*k)*((n:ℝ)*Real.sqrt n*ε) ≤ 1) (hP : Play n ε q) :
    n^3*k ≤ 442368000*q := by
  let m := n/3
  let b := m/1000
  let c := m/32
  have hb : 0 < b := by unfold b m; omega
  have hc : 0 < c := by unfold c m; omega
  obtain ⟨A,hz,hs⟩ := support_exists (m := m) (b := b) (by omega) (by unfold b; omega)
  have ht : 0 < parameter n ε := by unfold parameter; positivity
  have hθ : (2:ℝ)^k * parameter n ε ≤ 1 := by
    by_contra! h
    have h16 := one_lt_pow₀ h (by decide : 16 ≠ 0)
    rw [mul_pow,← pow_mul,Nat.mul_comm k 16,param_pow he] at h16
    exact h16.not_ge hprec
  obtain ⟨hu,hk',hs'⟩ := precision_scale ht hk hθ
  have hp : Params ((n:ℝ)*b/3) (parameter n ε) A c k :=
    ⟨by positivity,ht,hu,hk',by omega,hc,hs.directions⟩
  have hh := charge_all hz hp hs (by omega : 6 ≤ n) hb (by unfold b m; omega)
    (by unfold c; omega) rfl he hk (param_pow he) hs' hP
  have hb' : n ≤ 6000*b := by unfold b m; omega
  have hc' : n ≤ 192*c := by unfold c m; omega
  calc
    _ = n*(n*n)*k := by ring
    _ ≤ (192*c)*(n*(6000*b))*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc' (Nat.mul_le_mul_left _ hb'))
    _ = 1152000*(c*(n*b)*k) := by ring
    _ ≤ 1152000*(384*q) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

theorem lower {P : Protocol n} (hn : 3000 ≤ n) (he : 0 < ε) (hk : 12 ≤ k)
    (hprec : (2:ℝ)^(16*k)*((n:ℝ)*Real.sqrt n*ε) ≤ 1) (hP : Solves ε q P) :
    n^3*k ≤ 442368000*q := play_lower hn he hk hprec hP.play

theorem lower_bits {P : Protocol n} (hn : 3000 ≤ n) (he : 0 < ε) (hk : 12 ≤ k)
    (hsmall : (n:ℝ)^2*ε ≤ 1) (hbits : (2:ℝ)^(64*k)*ε ≤ 1) (hP : Solves ε q P) :
    n^3*k ≤ 442368000*q := by
  apply lower hn he hk _ hP
  by_contra! h
  have gt := one_lt_pow₀ h (by decide : 4 ≠ 0)
  have eq : ((2:ℝ)^(16*k)*((n:ℝ)*Real.sqrt n*ε))^4 =
      (2:ℝ)^(64*k)*ε * ((n:ℝ)^2*ε)^3 := by
    rw [mul_pow,← pow_mul,show 16*k*4 = 64*k by omega]
    have sq := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))
    rw [mul_pow,mul_pow,show (Real.sqrt n)^4 = (n:ℝ)^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq]]
    ring
  rw [eq] at gt
  exact gt.not_ge ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hsmall)).trans hbits)

end CakePrecision
