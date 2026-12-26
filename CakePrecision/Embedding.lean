import CakePrecision.Sample
noncomputable section
namespace CakePrecision
set_option maxRecDepth 4000
open Finset
variable {b m g : ℕ}

/-- Uniform over the sphere, by selecting just one bad witness per
    candidate sample in a hypothetical counterexample. -/
theorem good_sample (hm : 0 < m) (hb : 1000*b ≤ m) :
    ∃ G : Fin m → Vec b, ∀ u : Vec b, energy u = 1 →
      (m:ℝ)/16 ≤ ∑ i, test (dot (G i) u) := by
  by_contra! h
  choose U hu hbad using fun G : Fin m → Coin b => h (signV ∘ G)
  obtain ⟨G,hG⟩ := select_coins U hu m 0
  have hw := walk_estimate U hu m 0 (show (0:ℝ) < m/32 by positivity)
  simp [energy,dot,show (fun _ : Fin m → Coin b => (0:ℝ)) = 0 from rfl] at hw
  have hh := (hG G).trans hw
  simp only [Pi.zero_apply,zero_add,loss,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  have hb' : (1000:ℝ)*b ≤ m := by exact_mod_cast hb
  rw [show (m:ℝ)*b/(m/32) = 32*b by field_simp] at hh
  have hz := hbad G
  simp only [Function.comp_apply] at hz
  linarith only [hb',hz,hh,Nat.cast_pos (α := ℝ) |>.mpr hm]

lemma divSum {α : Type} (s : Finset α) (f : α → ℝ) (r : ℝ) :
    (∑ i ∈ s, f i) / r = ∑ i ∈ s, f i / r := by simp [div_eq_mul_inv,sum_mul]

def signedRows (G : Fin m → Vec b) : Rows b (m+m) :=
  fun j => Fin.addCases (fun i => G i j/m) (fun i => -(G i j/m))
def dualV (A : Rows b g) (u : Vec b) : Vec g := fun i => ∑ j, A j i * u j

lemma annihilate (G : Fin m → Vec b) (j : Fin b) :
    dot (signedRows G j) (fun _ => 1) = 0 := by
  simp only [dot,signedRows,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,mul_one,sum_neg_distrib,add_neg_cancel]

lemma dual_formula (G : Fin m → Vec b) (u : Vec b) (i : Fin m) :
    dualV (signedRows G) u (Fin.castAdd m i) = dot (G i) u / m ∧
    dualV (signedRows G) u (Fin.natAdd m i) = -(dot (G i) u / m) := by
  simp only [Fin.addCases_left,Fin.addCases_right,dualV,signedRows,dot,div_mul_eq_mul_div,neg_mul,sum_neg_distrib,divSum,and_self]

def Support (A : Rows b g) (c : ℕ) : Prop :=
  ∀ (u : Vec b) (S : Finset (Fin g)), S.card ≤ c →
    Real.sqrt (energy u) ≤ 32 * ∑ i, (if i ∈ S then 0 else |dualV A u i|) ∧
    (∑ i, |dualV A u i|) ≤ 12 * Real.sqrt (energy u)

lemma on_sphere (hm : 0 < m) (G : Fin m → Vec b) (u : Vec b)
    (ht : (m:ℝ)/16 ≤ ∑ i, test (dot (G i) u))
    (S : Finset (Fin (m+m))) (hc : S.card ≤ m/32) :
    1 ≤ 32 * ∑ i, (if i ∈ S then 0 else |dualV (signedRows G) u i|) ∧
    (∑ i, |dualV (signedRows G) u i|) ≤ 12 := by
  have mp : (0:ℝ) < m := by positivity
  let D := dualV (signedRows G) u
  have e (i : Fin m) : |D (Fin.castAdd m i)| = |dot (G i) u|/m := by
    simp [D,(dual_formula G u i).1,abs_div]
  have l (i : Fin m) : test (dot (G i) u) ≤
      (if Fin.castAdd m i ∈ S then 1 else 0) +
      (m:ℝ)*(if Fin.castAdd m i ∈ S then 0 else |D (Fin.castAdd m i)|) := by
    rw [e]
    unfold test
    split
    · linarith [abs_nonneg (dot (G i) u), min_le_left (1:ℝ) |dot (G i) u|]
    · rw [mul_div_cancel₀ _ mp.ne']
      linarith [min_le_right (1:ℝ) |dot (G i) u|,abs_nonneg (dot (G i) u)]
  have h := ht.trans (sum_le_sum fun i _ => l i)
  rw [sum_add_distrib,sum_boole,← mul_sum] at h
  have hc' : (univ.filter fun i : Fin m => Fin.castAdd m i ∈ S).card ≤ S.card :=
    card_le_card_of_injOn (Fin.castAdd m) (fun _ h => (mem_filter.mp h).2)
      (Fin.castAdd_injective m m).injOn
  have hh : 32 * ((univ.filter fun i : Fin m => Fin.castAdd m i ∈ S).card:ℝ) ≤ m := by
    exact_mod_cast (show 32 * (univ.filter fun i : Fin m => Fin.castAdd m i ∈ S).card ≤ m by omega)
  constructor
  · rw [Fin.sum_univ_add]
    have hp : 0 ≤ ∑ i : Fin m, (if Fin.natAdd m i ∈ S then 0 else |D (Fin.natAdd m i)|) :=
      sum_nonneg fun _ _ => by split <;> simp
    apply le_of_mul_le_mul_left _ mp
    unfold D at *
    linarith only [h,hh,mul_nonneg mp.le hp]
  · have hs := ht.trans (sum_le_sum (s := univ) fun i _ =>
        test_high (G i) u)
    rw [sum_sub_distrib,← divSum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    rw [Fin.sum_univ_add]
    simp only [(fun i => (dual_formula G u i).1),(fun i => (dual_formula G u i).2),abs_neg,
      abs_div,Nat.abs_cast,← divSum,← add_div]
    rw [div_le_iff₀ mp]
    linarith
where
  test_high (v w : Vec b) : test (dot v w) ≤ 1 - |dot v w|/6 :=
    by unfold test; linarith [min_le_left (1:ℝ) |dot v w|]

lemma component (u : Vec b) (j : Fin b) : |u j| ≤ Real.sqrt (energy u) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => u i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j))

lemma support_exists (hm : 0 < m) (hb : 1000*b ≤ m) :
    ∃ A : Rows b (m+m), (∀ j, dot (A j) (fun _ => 1) = 0) ∧ Support A (m/32) := by
  obtain ⟨G,hG⟩ := good_sample hm hb
  refine ⟨signedRows G,annihilate G,fun u S hc => ?_⟩
  let R := Real.sqrt (energy u)
  by_cases hr : R = 0
  · have he : u = 0 := funext fun i => abs_nonpos_iff.mp ((component u i).trans_eq hr)
    simp [he,dualV,energy]
  have hp : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
  let v : Vec b := fun i => u i / R
  have hv : energy v = 1 := by
    simp only [energy,v,div_pow,← divSum]
    have e : R^2 = energy u := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    exact (congrArg (· / R^2) e.symm).trans (div_self (by positivity))
  have h := on_sphere hm G v (hG v hv) S hc
  have he (i : Fin (m+m)) : |dualV (signedRows G) v i| = |dualV (signedRows G) u i| / R := by
    simp only [dualV,v,← mul_div_assoc,← divSum,abs_div,abs_of_pos hp]
  simp only [he,← divSum,show ∀ i : Fin (m+m), (if i ∈ S then (0:ℝ) else
      |dualV (signedRows G) u i| / R) = (if i ∈ S then 0 else |dualV (signedRows G) u i|) / R
      from fun i => by split <;> simp,← mul_div_assoc,le_div_iff₀ hp,div_le_iff₀ hp,one_mul] at h
  exact h

def polarity (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1
lemma pol_abs (r : ℝ) : |polarity r| = 1 := by unfold polarity; split <;> norm_num
lemma pol_mul (r : ℝ) : polarity r * r = |r| := by
  unfold polarity
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (not_le.mp h)]

lemma adjoint (A : Rows b g) (u : Vec b) (w : Vec g) :
    (∑ j, u j * dot (A j) w) = ∑ i, dualV A u i * w i := by
  unfold dot dualV
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Support.project {c : ℕ} {A : Rows b g} (hs : Support A c)
    (w : Vec g) {e : ℝ} (he : 0 ≤ e) (hw : ∀ i, |w i| ≤ e) :
    (∑ j, |dot (A j) w|) ≤ 12 * Real.sqrt b * e := by
  let u : Vec b := fun j => polarity (dot (A j) w)
  have hu : energy u = b := by
    simp only [energy,u,← sq_abs (polarity _),pol_abs,one_pow,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
  have h := (hs u ∅ (by simp)).2
  rw [hu] at h
  calc
    _ = ∑ j, u j * dot (A j) w := sum_congr rfl fun _ _ => (pol_mul _).symm
    _ = _ := adjoint A u w
    _ ≤ ∑ i, |dualV A u i| * e := sum_le_sum fun i _ => by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h he

end CakePrecision
