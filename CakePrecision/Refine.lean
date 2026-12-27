import CakePrecision.Trays

/-! Refine only undecided cells. Freeze the rest and reuse all readings. -/
noncomputable section
namespace CakePrecision.Zoom
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory
open Finset
variable {n : ℕ} {ε x y h H : ℝ} {V : Profile n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def halve : Mix n → RWTree n (Mix n)
  | [] => .pure []
  | u::L => (bisect u.1).bind fun r => (halve L).bind fun T =>
      .pure ((r.1,u.2)::(r.2,u.2)::T)

lemma halve_spec {L : Mix n} (g : Sound V h (bare L)) (r : Rates L) :
    RWTree.Spec V (fun T => Sound V (3/4*h) (bare T) ∧ Rates T ∧
      area (bare T) = area (bare L) ∧ ∀ i, gain T i = gain L i)
      (L.length*(2*n)) (halve L) := by
  induction L with
  | nil => exact .pure ⟨sound_nil,r,rfl,fun _ => rfl⟩
  | cons u L ih =>
    obtain ⟨⟨gu,wu⟩,gl,d⟩ := sound_cons.mp g
    have s := ih gl (fun a ha => r a (by simp [ha]))
    rw [halve]
    refine ((bisect_spec gu).bind (q₂ := L.length*(2*n)+0) ?_).mono_budget
      (by rw [List.length_cons, Nat.add_mul]; simp [add_comm])
    rintro ⟨a,b⟩ f
    refine s.bind (q₂ := 0) ?_
    rintro T ⟨gt,rt,e,m⟩
    change Halves V u.1 a b at f
    apply RWTree.Spec.pure
    change Sound V _ ([a,b]++bare T) ∧ _ ∧ area (a::b::bare T) = area (u.1::bare L) ∧ _
    refine ⟨sound_app.mpr ⟨?_,gt,?_⟩,?_,?_,fun i => ?_⟩
    · exact sound_cons.mpr ⟨⟨f.left,by linarith [f.wl]⟩,
        sound_one.mpr ⟨f.right,by linarith [f.wr]⟩,by simpa using f.sep⟩
    · simp [e,f.cover]; exact d
    · intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl|rfl|hv
      · exact r u (by simp)
      · exact r u (by simp)
      · exact rt _ hv
    · rw [area_cons,area_cons,area_cons,← Set.union_assoc,f.cover,e]
    · specialize m i
      simp only [gain,tot_cons] at m ⊢
      rw [m,← f.add gu i]; ring

def Select (V : Profile n) (H e : ℝ) (L : Tray n) (f : Fin n → ℝ)
    (r : Tray n × Tray n) :=
  Sound V H (r.1++r.2) ∧ area (r.1++r.2) = area L ∧ ∀ i, |val r.1 i - f i| ≤ e

theorem refineMix (L : Mix n) (J : ℕ) (r : Rates L) (hh : 0 < h) (up : h ≤ H) :
    ∃ P : RWTree n (Tray n × Tray n), ∀ V, Sound V h (bare L) →
      RWTree.Spec V (Select V H ((3/4)^J*h) (bare L) (gain L)) (J*(2*n*n)) P := by
  induction J generalizing L h with
  | zero =>
    by_cases ok : ∃ V, Sound V h (bare L)
    · obtain ⟨V,g⟩ := ok
      obtain ⟨A,B,p,e⟩ := floatRound L r hh fun a ha =>
        ⟨(g.2 a ha).1.nn,(g.2 a ha).2⟩
      exact ⟨.pure (A,B),fun _ G => .pure ⟨(G.perm p.symm).raise up,area_perm p,by simpa using e⟩⟩
    · exact ⟨.pure ([],[]),fun V G => (ok ⟨V,G⟩).elim⟩
  | succ J ih =>
    obtain ⟨A,B,U,p,ru,hl,eq⟩ := sparse L r Finset.univ
    simp only [Finset.card_univ,Fintype.card_fin] at hl
    have next (T : Mix n) : ∃ P : RWTree n (Tray n × Tray n), ∀ V,
        Sound V (3/4*h) (bare T) → Rates T →
        RWTree.Spec V (Select V H ((3/4)^J*(3/4*h)) (bare T) (gain T)) (J*(2*n*n)) P := by
      by_cases ht : Rates T
      · obtain ⟨P,hP⟩ := ih T ht (show 0 < 3/4*h by positivity) (by linarith)
        exact ⟨P,fun V g _ => hP V g⟩
      exact ⟨.pure ([],[]),fun _ _ ht' => (ht ht').elim⟩
    choose Q hQ using next
    refine ⟨(halve U).bind fun T => (Q T).bind fun z => .pure (A++z.1,B++z.2),fun V g => ?_⟩
    obtain ⟨gab,gu,d⟩ := sound_app.mp (g.perm p.symm)
    refine ((halve_spec gu ru).bind (q₂ := J*(2*n*n)+0) ?_).mono_budget ?_
    · rintro T ⟨gt,rt,e,m⟩
      refine (hQ T V gt rt).bind (q₂ := 0) ?_
      rintro ⟨Y,Z⟩ ⟨gz,ez,hz⟩
      dsimp at gz ez hz
      have f := ez.trans e
      have perm := shuffle A B Y Z
      apply RWTree.Spec.pure
      refine ⟨(sound_app.mpr ⟨gab.raise up,gz,by rw [f]; exact d⟩).perm perm.symm,
        (area_perm perm).trans ?_,fun i => ?_⟩
      · rw [area_app,f,← area_app,area_perm p]
      · dsimp
        rw [val_app,← eq i (Finset.mem_univ _),add_sub_add_left_eq_sub,← m,pow_succ,mul_assoc]
        exact hz i
    · rw [Nat.succ_mul J,add_zero,add_comm,Nat.mul_comm U.length]; gcongr

theorem select (L : Tray n) (J : ℕ) (hh : 0 < H) (ht : 0 ≤ x) (hu : x ≤ 1)
    (he : (3/4)^J*H ≤ ε) :
    ∃ P : RWTree n (Tray n × Tray n), ∀ V, Sound V H L →
      RWTree.Spec V (Select V H ε L (fun i => x*val L i)) (J*(2*n*n)) P := by
  let T : Mix n := L.map fun a => (a,x)
  have r : Rates T := by
    intro u hu'
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu'
    exact ⟨ht,hu⟩
  have f : bare T = L := by simp [T,bare,Function.comp_def]
  have m : gain T = fun i => x*val L i := by
    funext i; rw [val,← tot_mul]; simp [T,gain,total,Function.comp_def]
  obtain ⟨P,hP⟩ := refineMix T J r hh le_rfl
  simp only [f,m] at hP
  exact ⟨P,fun V g => (hP V g).mono_post fun _ hz =>
    ⟨hz.1,hz.2.1,fun i => (hz.2.2 i).trans he⟩⟩

end CakePrecision.Zoom
