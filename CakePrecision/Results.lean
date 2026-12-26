import CakePrecision.Pair

/-!
# High-precision cake cutting

The two query complexities are minima over deterministic, history-based
Robertson–Webb protocols with unrestricted finite interval output. All
constants below are absolute. The lower bound already holds on profiles
with unique cut replies. The upper guarantee allows every legal reply.
-/

noncomputable section
namespace CakePrecision
open LeanCubic Real
variable {n : ℕ} {ε : ℝ}

def feasible (n : ℕ) (G : Profile n → Allocation n → Prop) : Set ℕ :=
  {q | ∃ P : RWProtocol n, Works P q G}

def Qperf (n : ℕ) (ε : ℝ) := sInf (feasible n (Perfect ε))
def Qprop (n : ℕ) (ε : ℝ) := sInf (feasible n (Fair ε))

lemma weaker {q : ℕ} (h : q ∈ feasible n (Fair ε)) : q ∈ feasible n (Perfect ε) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P,fun V hV rs hr => ?_⟩
  obtain ⟨hl,ha,ho⟩ := hP V hV rs hr
  exact ⟨hl,ha,fun X h => (ho X h).1⟩

theorem attained (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1) :
    Qperf n ε ∈ feasible n (Perfect ε) ∧ Qprop n ε ∈ feasible n (Fair ε) ∧
    Qperf n ε ≤ Qprop n ε ∧ Qprop n ε ≤ budget n ε := by
  have h : budget n ε ∈ feasible n (Fair ε) := upper_history hn he hu
  have hp : Qprop n ε ∈ feasible n (Fair ε) := Nat.sInf_mem ⟨_,h⟩
  exact ⟨Nat.sInf_mem ⟨_,weaker h⟩,hp,Nat.sInf_le (weaker hp),Nat.sInf_le h⟩

/-- Explicit bounds for 0 < ε ≤ 1/n, except the trivial case n = 2, ε = 1/2. -/
theorem general_bounds (hn : 2 ≤ n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1)
    (hhalf : ε < 1/2) :
    (n:ℝ)^3 * (1 + max 0 (log (1 / ((n:ℝ)*√n*ε)))) ≤ 2000000000000 * Qperf n ε ∧
    Qperf n ε ≤ Qprop n ε ∧
    (Qprop n ε : ℝ) ≤ 60 * (n:ℝ)^3 * (1 + log (n/ε)) := by
  have hn' : 0 < n := by omega
  have h1 := eps_le hn' he hu
  obtain ⟨⟨P,hP⟩,_,hc,hb⟩ := attained hn' he h1
  exact ⟨lower_rate_all (P := P) hn he hu hhalf (fun V hV _ => hP V hV),hc,
    (Nat.cast_le.mpr hb).trans (upper_rate hn' he h1)⟩

/-- Both complexities are Θ(n³ log(1/ε)) uniformly for 0 < ε ≤ n⁻².
    There are no auxiliary trace, geometric or matrix hypotheses. -/
theorem high_precision_theta (hn : 2 ≤ n) (he : 0 < ε) (hu : (n:ℝ)^2*ε ≤ 1) :
    (n:ℝ)^3 * log (1/ε) ≤ 8000000000000 * Qperf n ε ∧
    Qperf n ε ≤ Qprop n ε ∧
    (Qprop n ε : ℝ) ≤ 180 * (n:ℝ)^3 * log (1/ε) := by
  obtain ⟨h1,_,h3⟩ := high_logs hn he hu
  have hn' : 0 < n := by omega
  have hε := eps_le hn' he h1
  obtain ⟨⟨P,hP⟩,_,hc,hb⟩ := attained hn' he hε
  have hr := (Nat.cast_le.mpr hb).trans (upper_rate hn' he hε)
  refine ⟨high_lower (P := P) hn he hu (fun V hV _ => hP V hV), hc, ?_⟩
  linarith only [hr,mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (n:ℝ)^3)]

end CakePrecision
