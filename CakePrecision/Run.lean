import CakePrecision.Inputs
noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound MeasureTheory Set Tile
variable {b g c k n q : ℕ} {a θ ε : ℝ} {A : Rows b g} {L : Board b g}

/-- In the one-block game the two global agents suffice. Local roles
    are then bookkeeping only, and impose no fairness conditions. -/
def Covers (locals : Prop) (ρ : Fin n → Role b g) :=
  ∀ l, (Sum.isLeft l ∨ locals) → ∃ i, ρ i = l

def Terminal (L : Board b g) (ε : ℝ) (X : Fin n → Set ℝ) (locals : Prop := True) :=
  IsAllocation X ∧ IsComplete X ∧
    ∀ l, (Sum.isLeft l ∨ locals) → ∀ v, Fits L l v → ∀ j, |v.val (X j) - 1/n| ≤ ε

def Continues (ρ : Fin n → Role b g) (ε : ℝ) (L : Board b g) (q : ℕ) (P : Protocol n) :=
  ∀ V : Fin n → CakeValuation, (∀ i, Fits L (ρ i) (V i)) → RWTree.Spec V (Perfect ε V) q P

lemma step_run {ρ : Fin n → Role b g} (hp : Params a θ A c k)
    (h : Arena a θ A c L) (i : Fin n) {x y : ℝ} (hle : x ≤ y)
    (v : CakeValuation) (hv : ∀ X, MeasurableSet X → v.val X = total L (ordinary (ρ i) X)) :
    ∃ M, Arena a θ A c M ∧ total M (price a c k) ≤ total L (price a c k) + 64 ∧
      ∀ V : Fin n → CakeValuation, (∀ j, Fits M (ρ j) (V j)) →
        (∀ j, Fits L (ρ j) (V j)) ∧ (V i).val (Icc x y) = v.val (Icc x y) := by
  obtain ⟨M,hm,hc,he,hx,hy,hp'⟩ := observe hp h (ρ i) x y
  refine ⟨M,hm,hc,fun V hV => ⟨fun j => ⟨(hV j).1,fun z hz => ?_⟩,?_⟩⟩
  · exact ((hV j).2 z (he _ _ hz).1).trans (he _ _ hz).2
  · rw [(hV i).interval hx hy hle,hp',hp']
    have hpre (z) : pre L (ρ i) z = v.val (Iic z) := (hv _ measurableSet_Iic).symm
    rw [hpre,hpre]
    unfold CakeValuation.val
    rw [← measureReal_congr (Ioc_ae_eq_Icc (a := x) (b := y) (μ := v.measure)),
      ← measureReal_sdiff (Iic_subset_Iic.mpr hle) measurableSet_Iic,
      show Iic y \ Iic x = Ioc x y by ext; simp [and_comm]]

lemma finish_run {ρ : Fin n → Role b g} {locals : Prop} (hr : Covers locals ρ)
    (h : Arena a θ A c L) {X : Fin n → Set ℝ}
    (hs : Continues ρ ε L q (.pure X)) :
    ∃ M Y, Arena a θ A c M ∧ Terminal M ε (n := n) Y locals ∧
      total M (price a c k) ≤ total L (price a c k) + 64*q := by
  choose V hf hv using fun i => h.standard (ρ i)
  have base : Perfect ε V X := by cases hs V hf; assumption
  refine ⟨L,X,h,⟨base.1,base.2.1,?_⟩,by simp⟩
  intro l hl v hfit j
  obtain ⟨i,rfl⟩ := hr l hl
  let W : Fin n → CakeValuation := Function.update V i v
  have H := hs W (by
    intro w
    by_cases hw : w = i
    · subst w; simpa [W] using hfit
    · simpa [W,hw] using hf w)
  have hw : Perfect ε W X := by cases H; assumption
  simpa [W] using hw.2.2 i j

theorem run {ρ : Fin n → Role b g} {locals : Prop} (hr : Covers locals ρ)
    (hp : Params a θ A c k) (h : Arena a θ A c L)
    {P : Protocol n} (hs : Continues ρ ε L q P) :
    ∃ M X, Arena a θ A c M ∧ Terminal M ε (n := n) X locals ∧
      total M (price a c k) ≤ total L (price a c k) + 64*q := by
  induction q generalizing P L with
  | zero =>
    choose V hf hv using fun i => h.standard (ρ i)
    have spec := hs V hf
    cases spec with
    | pure hbase => exact finish_run hr h hs
  | succ q ih =>
    choose V hf hv using fun i => h.standard (ρ i)
    have spec := hs V hf
    cases P with
    | pure X => exact finish_run hr h hs
    | eval i x y next =>
      cases spec
      case eval h0 h1 hle _ =>
        obtain ⟨M,hm,hc,he⟩ := step_run (ρ := ρ) hp h i hle _ (hv i)
        have H : Continues ρ ε M q (next ((V i).val (Icc x y))) := by
          intro W hw
          obtain ⟨hf',eq⟩ := he W hw
          rw [← eq]
          cases hs W hf'; assumption
        obtain ⟨N,X,hn,ht,hh⟩ := ih hm H
        exact ⟨N,X,hn,ht,by rw [Nat.cast_succ]; linarith⟩
    | cut i x t next =>
      cases spec
      case cut h0 h1 ht0 ht1 _ =>
        obtain ⟨y,⟨hle,hy⟩,eq⟩ := (V i).exists_cut_point h0 h1 ht0 ht1
        obtain ⟨M,hm,hc,he⟩ := step_run (ρ := ρ) hp h i hle _ (hv i)
        have H : Continues ρ ε M q (next y) := by
          intro W hw
          obtain ⟨hf',eq'⟩ := he W hw
          cases hs W hf' with
          | cut _ _ _ _ hn => exact hn y hle hy (eq'.trans eq)
        obtain ⟨N,X,hn,ht,hh⟩ := ih hm H
        exact ⟨N,X,hn,ht,by rw [Nat.cast_succ]; linarith⟩

/-- Common interface between the adversary and the two counting arguments. -/
def PlayWith (locals : Prop) (n : ℕ) (ε : ℝ) (q : ℕ) :=
  ∀ {b g c k : ℕ} {a θ : ℝ} {A : Rows b g} {L : Board b g},
    (ρ : Fin n → Role b g) → Covers locals ρ →
    Params a θ A c k → Arena a θ A c L →
    ∃ M X, Arena a θ A c M ∧ Terminal M ε (n := n) X locals ∧
      total M (price a c k) ≤ total L (price a c k) + 64*q

abbrev Play := PlayWith True

lemma Solves.play {P : Protocol n} (hP : Solves ε q P) : Play n ε q :=
  fun _ hr hp hL => run (P := P) hr hp hL (fun V hf => hP V (fun i => (hf i).1))

end CakePrecision
