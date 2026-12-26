import CakePrecision.Signs
noncomputable section
namespace CakePrecision
set_option maxRecDepth 4000
open Finset
open scoped BigOperators
variable {b : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

def topVal (h : ι → ℝ) := univ.sup' univ_nonempty h
lemma below (h : ι → ℝ) (i : ι) : h i ≤ topVal h := le_sup' h (mem_univ i)
lemma attains (h : ι → ℝ) : ∃ i, topVal h = h i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h univ_nonempty
  exact ⟨i,le_antisymm (sup'_le _ _ hi) (below h i)⟩

def noise (U : ι → Vec b) (s : Coin b) (i : ι) := 2*dot (signV s) (U i)
def loss (U : ι → Vec b) (s : Coin b) (i : ι) := 7/48 - test (dot (signV s) (U i))

lemma contraction (U : ι → Vec b) (hu : ∀ i, energy (U i) = 1) (h : ι → ℝ) :
    (𝔼 s, topVal (h + loss U s)) ≤ 𝔼 s, topVal (h + noise U s) := by
  let Z (s : Coin b) := topVal (h + noise U s)
  let X (s : Coin b) (i : ι) := dot (signV s) (U i)
  let F := flipCoins (fun _ : Fin b => True)
  have H (s : Coin b) (i j : ι) : h i + h j + 2*(test (X s i) - test (X s j)) ≤ Z s + Z (F s) := by
    have hp (a : ι) : h a + 2*X s a ≤ Z s := below (h + noise U s) a
    have hm (a : ι) : h a + 2*(-X s a) ≤ Z (F s) := by
      have e : X (F s) a = -X s a := by
        simp [X,F,dot,flip_at,neg_mul,sum_neg_distrib]
      rw [← e]
      exact below (h + noise U (F s)) a
    have ht := test_lip (X s i) (X s j)
    rcases le_total (X s j) (X s i) with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at ht
      linarith only [hp i,hm j,ht]
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at ht
      linarith only [hp j,hm i,ht]
  choose I hi using fun s => attains (h + loss U s)
  let W (s t : Coin b) := h (I s) + test (X t (I s)) - test (X s (I s))
  have hW (s : Coin b) : topVal (h + loss U s) ≤ 𝔼 t, W s t := by
    rw [hi]
    simp only [W,expect_sub_distrib,expect_add_distrib,expect_const univ_nonempty,Pi.add_apply,loss,X]
    linarith only [expected_test (hu (I s))]
  apply le_trans (expect_le_expect fun s _ => hW s)
  have hh : (𝔼 s, 𝔼 t, (W s t + W t s)) ≤
      𝔼 s, 𝔼 t, ((Z s + Z (F s) + (Z t + Z (F t))) / 2) := by
    refine expect_le_expect fun s _ => expect_le_expect fun t _ => ?_
    unfold W
    linarith only [H s (I t) (I s),H t (I s) (I t)]
  simp only [expect_add_distrib,← expect_div,expect_const univ_nonempty] at hh
  rw [expect_comm univ univ (fun s t => W t s)] at hh
  have he := symm_sign (fun _ : Fin b => True) Z
  rw [expect_add_distrib] at he
  change (𝔼 s, 𝔼 t, W s t) ≤ 𝔼 s, Z s
  dsimp [F] at hh
  linarith only [hh,he]

def walk (U : ι → Vec b) : ℕ → (ι → ℝ) → ℝ
  | 0, h => topVal h
  | r+1, h => 𝔼 s, walk U r (h + noise U s)

lemma replace_one (U : ι → Vec b) (hu : ∀ i, energy (U i) = 1) (r : ℕ) (h : ι → ℝ) :
    (𝔼 s, walk U r (h + loss U s)) ≤ walk U (r+1) h := by
  rw [walk]
  induction r generalizing h with
  | zero => exact contraction U hu h
  | succ r ih =>
    simp only [walk]
    rw [expect_comm]
    refine expect_le_expect fun t _ => ?_
    simp_rw [add_right_comm h _ (noise U t)]
    exact ih (h + noise U t)

lemma select_coins (U : ι → Vec b) (hu : ∀ i, energy (U i) = 1) (r : ℕ) (h : ι → ℝ) :
    ∃ G : Fin r → Coin b, ∀ i, h i + ∑ a, loss U (G a) i ≤ walk U r h := by
  induction r generalizing h with
  | zero => exact ⟨Fin.elim0, fun i => by simpa [walk] using below h i⟩
  | succ r ih =>
    obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty (replace_one U hu r h)
    obtain ⟨G,hG⟩ := ih (h + loss U s)
    refine ⟨Fin.cons s G, fun i => ?_⟩
    rw [Fin.sum_univ_succ,← add_assoc]
    simpa using (hG i).trans hs

lemma walk_estimate (U : ι → Vec b) (hu : ∀ i, energy (U i) = 1) (r : ℕ)
    (x : Vec b) {L : ℝ} (hL : 0 < L) :
    walk U r (fun i => 2*dot x (U i)) ≤ L + (energy x + r*b)/L := by
  induction r generalizing x with
  | zero =>
    rw [walk]
    obtain ⟨i,hi⟩ := attains (fun i => 2*dot x (U i))
    rw [hi]
    have e : 0 ≤ ∑ j, ((x j)^2 - 2*(x j * U i j)*L + (U i j)^2*L^2) :=
      sum_nonneg fun j _ => by nlinarith [sq_nonneg (x j - U i j*L)]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← sum_mul] at e
    have h := hu i
    unfold energy at *
    rw [h] at e
    unfold dot
    rw [← sub_le_iff_le_add',le_div_iff₀ hL]
    simp only [Nat.cast_zero,zero_mul]
    linarith only [e]
  | succ r ih =>
    rw [walk]
    have ee (s : Coin b) : energy (x + signV s) = energy x + b + 2*dot (signV s) x := by
      unfold energy dot
      have e (j : Fin b) : ((x + signV s) j)^2 = (x j)^2 + 1 + 2*(signV s j*x j) := by
        cases h : s j <;> simp [signV,h] <;> ring
      simp_rw [e,sum_add_distrib,← mul_sum]
      simp
    have e (s : Coin b) : (fun i => 2*dot x (U i)) + noise U s =
        (fun i => 2*dot (x + signV s) (U i)) := by
      funext i
      simp [noise,dot,add_mul,sum_add_distrib,mul_add]
    simp_rw [e]
    refine (expect_le_expect (s := univ) fun s _ => ih (x + signV s)).trans ?_
    have eq := symm_sign (fun _ : Fin b => True) (fun s => dot (signV s) x)
    have ff (s : Coin b) : dot (signV (flipCoins (fun _ => True) s)) x = -dot (signV s) x := by
      simp [dot,flip_at,neg_mul,sum_neg_distrib]
    simp_rw [ff,add_neg_cancel,expect_const univ_nonempty] at eq
    simp only [ee,expect_add_distrib,← expect_div,← mul_expect,expect_const univ_nonempty,Nat.cast_succ]
    apply le_of_eq
    congr 2
    linarith only [eq]

end CakePrecision
