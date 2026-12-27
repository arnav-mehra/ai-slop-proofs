import CakePrecision.Trays

/-! Pay once for the shared partition. Each split uses one unit of fuel,
and the lower bound on the mass of a cell rules out exhausting it. -/
noncomputable section
namespace CakePrecision.Zoom
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory
open Finset
variable {n : ℕ} {ε x y h H : ℝ} {V : Profile n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def cap (n : ℕ) : ℝ := 1/(16*(n:ℝ))
lemma cap_pos (hn : 0 < n) : 0 < cap n := by unfold cap; positivity

theorem flatten (L : Tray n) (k : ℕ) (hh : 0 < H)
    (hm : ∀ u ∈ L, H/4 ≤ wt u) (hs : total L wt ≤ ((k+L.length:ℕ):ℝ)*(H/4)) :
    ∃ P : RWTree n (Tray n), ∀ V, Sound V h L →
      RWTree.Spec V (fun T => Sound V H T ∧ area T = area L) (k*(2*n)) P := by
  induction k generalizing L with
  | zero =>
    refine ⟨.pure L,fun V g => .pure ⟨⟨g.1,fun u hu => ⟨(g.2 _ hu).1,?_⟩⟩,rfl⟩⟩
    obtain ⟨A,B,rfl⟩ := List.append_of_mem hu
    have fa : (A.length:ℝ)*(H/4) ≤ total A wt := by
      rw [← constant_total]; exact tot_mono fun a ha => hm a (by simp [ha])
    have fb : (B.length:ℝ)*(H/4) ≤ total B wt := by
      rw [← constant_total]; exact tot_mono fun a ha => hm a (by simp [ha])
    simp only [tot_app,tot_cons,List.length_append,List.length_cons,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one] at hs
    linarith
  | succ k ih =>
    by_cases done : ∀ u ∈ L, wt u ≤ H
    · exact ⟨.pure L,fun V g => .pure ⟨⟨g.1,fun u hu => ⟨(g.2 _ hu).1,done _ hu⟩⟩,rfl⟩⟩
    push Not at done
    obtain ⟨u,hu,big⟩ := done
    obtain ⟨A,B,rfl⟩ := List.append_of_mem hu
    have p : (u::(A++B)).Perm (A++u::B) := List.perm_middle.symm
    let T (r : Piece n × Piece n) := r.1::r.2::(A++B)
    have next (r : Piece n × Piece n) : ∃ P : RWTree n (Tray n), ∀ V, Sound V h (u::(A++B)) →
        Halves V u r.1 r.2 →
        RWTree.Spec V (fun Z => Sound V H Z ∧ area Z = area (A++u::B)) (k*(2*n)) P := by
      by_cases ok : ∃ V, Sound V h (u::(A++B)) ∧ Halves V u r.1 r.2
      · obtain ⟨V,g,f⟩ := ok
        have su := f.sum (sound_cons.mp g).1.1
        have mt : ∀ v ∈ T r, H/4 ≤ wt v := by
          intro v hv
          simp only [T,List.mem_cons] at hv
          rcases hv with rfl|rfl|hv
          · linarith [f.wr]
          · linarith [f.wl]
          · exact hm _ (p.mem_iff.mp (List.mem_cons_of_mem _ hv))
        have st : total (T r) wt ≤ ((k+(T r).length:ℕ):ℝ)*(H/4) := by
          rw [← tot_perm p,← p.length_eq] at hs
          simp only [T,tot_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hs ⊢
          linarith
        obtain ⟨P,hP⟩ := ih (T r) mt st
        refine ⟨P,fun V g F => ?_⟩
        obtain ⟨⟨_,wu⟩,gg,d⟩ := sound_cons.mp g
        have gt : Sound V h ([r.1,r.2]++(A++B)) := by
          apply sound_app.mpr
          refine ⟨sound_cons.mpr ⟨⟨F.left,by linarith [F.wl]⟩,
            sound_one.mpr ⟨F.right,by linarith [F.wr]⟩,by simpa using F.sep⟩,gg,?_⟩
          simpa [F.cover] using d
        exact (hP V gt).mono_post fun Z hz => ⟨hz.1,hz.2.trans (by
          rw [← area_perm p]; simp only [T,area_cons,← Set.union_assoc,F.cover])⟩
      exact ⟨.pure [],fun V g f => (ok ⟨V,g,f⟩).elim⟩
    choose Q hQ using next
    refine ⟨(bisect u).bind Q,fun V G => ?_⟩
    have g := G.perm p.symm
    rw [Nat.succ_mul k,add_comm]
    exact (bisect_spec (sound_cons.mp g).1.1).bind fun r f => hQ r V g f

theorem grid (hn : 0 < n) :
    ∃ P : RWTree n (Tray n), ∀ V, Normal V →
      RWTree.Spec V (fun L => Sound V (cap n) L ∧ area L = Cake) (128*n^3) P := by
  let u : Piece n := ⟨⟨0,1,true⟩,fun _ => 1⟩
  have w : wt u = n := by simp [wt,u]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have c : cap n/4 ≤ (n:ℝ) := by
    unfold cap; rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    nlinarith
  have bd : total [u] wt ≤ ((64*n^2+[u].length:ℕ):ℝ)*(cap n/4) := by
    simp only [tot_cons,tot_nil,w,add_zero,List.length_singleton,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_one,cap]
    norm_num; field_simp; nlinarith
  obtain ⟨P,hP⟩ := flatten (h := (n:ℝ)) [u] (64*n^2) (cap_pos hn)
    (by simpa [w] using c) bd
  refine ⟨P,fun V hv => ?_⟩
  have g : Sound V (n:ℝ) [u] := sound_one.mpr ⟨⟨⟨le_rfl,zero_le_one,le_rfl⟩,
    fun i => (hv i).symm⟩,w.le⟩
  rw [show 128*n^3 = 64*n^2*(2*n) by ring]
  exact (hP V g).mono_post fun L hL => ⟨hL.1,hL.2.trans (by simp; rfl)⟩

end CakePrecision.Zoom
