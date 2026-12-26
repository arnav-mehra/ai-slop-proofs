import CakePrecision.Awards

noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound Finset
variable {n : ℕ} {ε : ℝ}
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

def rounds (n : ℕ) (ε : ℝ) := 1 + ⌈Real.log (2 * (n:ℝ) * ((n*n:ℕ):ℝ) / tol n ε)⌉₊
def budget (n : ℕ) (ε : ℝ) := 12*n^3*rounds n ε + 3*n^2

lemma finalize (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1) (R : Rounded n) :
    ∃ P : Protocol n, ∀ V, Good hn he hu V R → RWTree.Spec V (Fair ε V) (3*n^2) P := by
  by_cases hex : ∃ V, Good hn he hu V R
  · obtain ⟨U,hU⟩ := hex
    obtain ⟨B,hB⟩ := public_bank hU
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨P,hP⟩ := distribute B ε univ univ 0 univ_nonempty rfl
    refine ⟨P,fun V hv => ?_⟩
    have hb := hB V hv
    have hs := hP V hb zero_mem_cake (B.initial_enough hb hn)
    rw [B.pot_all,card_univ,Fintype.card_fin,show n*(n*3) = 3*n^2 by ring] at hs
    exact hs.mono_post fun _ h => awards_fair hn he hv.1 h
  · exact ⟨.pure (fun _ => ∅),fun V hv => (hex ⟨V,hv⟩).elim⟩

/-- A single decision tree, chosen before the valuation profile, works for
    all normalized profiles and all legal answers, including plateaus. -/
theorem upper (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ P : Protocol n, SolvesFair ε (budget n ε) P := by
  choose Q hQ using finalize hn he hu
  refine ⟨(roundMomentsGeneral (task hn he hu) (tol n ε)).bind Q,fun V hV => ?_⟩
  have hp : 0 < tol n ε := by unfold tol; positivity
  have hl : tol n ε < 1 := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [tol,div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))]
    linarith
  have hspec := preserving_finitely_many_moments_general (task hn he hu) V (compatible hV) hp hl
  refine (hspec.bind (q₂ := 3*n^2) fun R hR => hQ R V ⟨hV,hR.1⟩).mono_budget ?_
  unfold budget rounds generalMomentConstant
  exact le_of_eq (by ring)

lemma SolvesFair.perfect {P : Protocol n} {q : ℕ} (h : SolvesFair ε q P) : Solves ε q P :=
  fun V hV => (h V hV).mono_post fun _ he => he.1

end CakePrecision
