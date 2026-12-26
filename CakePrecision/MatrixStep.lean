import CakePrecision.Split

/-! A simultaneous split with protected coordinates, using the direction
property established in Directions.lean. -/
namespace CakePrecision
set_option maxRecDepth 4000

variable {g b : ℕ}
abbrev Vec (g : ℕ) := Fin g → ℝ
abbrev Rows (b g : ℕ) := Fin b → Vec g

noncomputable def dot (a f : Vec g) : ℝ := ∑ i, a i * f i
noncomputable def scale (θ : ℝ) := θ^4/64
noncomputable def bump (θ e : ℝ) (z f : Vec g) : Vec g :=
  fun i => f i + scale θ * z i * e

def Directions (A : Rows b g) (c : ℕ) : Prop :=
  ∀ (S : Finset (Fin g)) (j : Fin b), S.card ≤ c →
    ∃ z : Vec g, (∀ i ∈ S, z i = 0) ∧ (∀ i, |z i| ≤ 32) ∧
      (∀ l, dot (A l) z = if l = j then 1 else 0)

structure Cell (θ : ℝ) (A : Rows b g) (j : Fin b) (p r : ℝ) (f : Vec g) : Prop where
  safe : ∀ i, Safe θ p r (f i)
  /-- Centering permits a nonzero row sum. For one block we use row sum
      scale θ so the hidden mass is observable without a local agent. -/
  projected : ∀ l, dot (A l) f = dot (A l) (fun _ => 1) + if l = j then scale θ * (r-1) else 0

variable {θ p r x : ℝ} {A : Rows b g} {j : Fin b} {f : Vec g}

lemma Cell.start (ht : 0 < θ) (hu : θ ≤ 1) (hp : 0 < p) (hle : p ≤ 1) :
    Cell θ A j p 1 (fun _ => 1) := by
  exact ⟨fun _ => initial ht hu hp hle,fun l => by simp⟩

lemma dot_bump (a z : Vec g) (e : ℝ) :
    dot a (bump θ e z f) = dot a f + scale θ * e * dot a z := by
  unfold dot bump
  simp_rw [mul_add, show ∀ i, a i * (scale θ*z i*e) = scale θ*e*(a i*z i) from fun i => by ring]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

lemma Cell.project_bump (h : Cell θ A j p r f) (e : ℝ) {z : Vec g}
    (hz : ∀ l, dot (A l) z = if l = j then 1 else 0) (l : Fin b) :
    dot (A l) (bump θ e z f) = dot (A l) (fun _ => 1) + if l = j then scale θ * (r+e-1) else 0 := by
  rw [dot_bump, h.projected, hz]
  split <;> ring

/-- Every requested short length admits one pair of children with all of:
    density control, the hidden projection identity, per-agent conservation,
    unchanged recorded densities, and a transfer of constant digit cost. -/
theorem Cell.refine (h : Cell θ A j p r f) (hg : 0 < g)
    {c : ℕ} (hd : Directions A c) (S : Finset (Fin g)) (hc : S.card ≤ c)
    (hx : 0 < x) (hxx : x+x ≤ p) :
    ∃ (u v : ℝ) (F G : Vec g),
      Cell θ A j x u F ∧ Cell θ A j (p-x) v G ∧
      (∀ i, x * F i + (p-x) * G i = p * f i) ∧
      (∀ i ∈ S, F i = f i ∧ G i = f i) ∧
      x*u + (p-x)*v = p*r ∧
      (∀ k : ℕ, (2:ℝ)^k*θ^63 ≤ 1 → score k (x*u) ≤ 8) := by
  obtain ⟨z,hzero,hz,he⟩ := hd S j hc
  have hs := h.safe ⟨0,hg⟩
  obtain ⟨m,hbits,hchild⟩ := split hx hxx hs.scalar_pos hs.theta_pos hs.bounds.2.2
  let e := m-r*x
  have hxm : x * (r+e/x) = m := by
    unfold e
    field_simp
    ring
  refine ⟨r+e/x,r+(-e)/(p-x),bump θ (e/x) z f,bump θ ((-e)/(p-x)) z f,
    ⟨fun i => (hchild _ _ (h.safe i) (hz i)).1,h.project_bump _ he⟩,
    ⟨fun i => (hchild _ _ (h.safe i) (hz i)).2,h.project_bump _ he⟩,?_,?_,?_,?_⟩
  · intro i
    exact conserve (f := f i) (b := scale θ * z i) (e := e) hx (by linarith)
  · intro i hi
    simp [bump,hzero i hi]
  · simpa using conserve (f := r) (b := 1) (e := e) hx (show x < p by linarith)
  · rw [hxm]
    exact hbits

end CakePrecision
