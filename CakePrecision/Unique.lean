import CakePrecision.History

noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.UpperBound Set Tile
variable {n q : ℕ} {ε : ℝ} {P : RWProtocol n}
set_option maxHeartbeats 900000

lemma mixed_reply {F : CakeValuation → CakeValuation} (hm : MixLaw F ε)
    (V : Profile n) (act : RWAction n) (ha : ValidAction (F ∘ V) act)
    (hne : ¬∃ X, act = .done X) :
    ∃ (i : Fin n) (x y r : ℝ), x ≤ y ∧ ∀ W : Profile n,
      (W i).val (Icc x y) = (V i).val (Icc x y) → LegalReply (F ∘ W) act r := by
  cases act with
  | done X => exact (hne ⟨X,rfl⟩).elim
  | eval i x y =>
    obtain ⟨h0,h1,h2⟩ := ha
    refine ⟨i,x,y,(F (V i)).val (Icc x y),h1,fun W eq => ⟨h0,h1,h2,?_⟩⟩
    rw [hm,Function.comp_apply,hm,eq]
  | cut i x t =>
    obtain ⟨h0,h1,ht,ht'⟩ := ha
    obtain ⟨y,⟨hy,hy'⟩,eq⟩ := (F (V i)).exists_cut_point h0 h1 ht ht'
    refine ⟨i,x,y,y,hy,fun W ew => ?_⟩
    have et : (F (W i)).val (Icc x y) = t := by rw [hm,ew,← hm,eq]
    exact ⟨h0,h1,ht,et.ge.trans ((F (W i)).val_mono (Icc_subset_Icc_right hy')),hy,hy',et⟩

lemma WorksUnique.playWith (locals : Prop) (hP : WorksUnique P q ε)
    (he : 0 < ε) (hu : ε ≤ 1) : PlayWith locals n (2*ε) q := by
  choose F hm using mix_exists he hu
  have law : MixLaw F ε := hm
  intro b g c k a θ A L ρ hr hp h
  have aux (f : ℕ) (L : Board b g) (rs : List ℝ) (hf : q < rs.length + f)
      (hL : Arena a θ A c L)
      (hrun : ∀ V : Profile n, (∀ j, Fits L (ρ j) (V j)) → IsReachableTranscript P (F ∘ V) rs) :
      ∃ M X, Arena a θ A c M ∧ Terminal M (2*ε) (n := n) X locals ∧
        total M (price a c k) + 64*rs.length ≤ total L (price a c k) + 64*q := by
    induction f generalizing L rs with
    | zero =>
      choose V hV hv using fun i => hL.standard (ρ i)
      have valid := law.valid he hu (V := V) (fun j => (hV j).1)
      have := (hP _ valid.1 valid.2 rs (hrun V hV)).1
      omega
    | succ f ih =>
      choose V hV hv using fun i => hL.standard (ρ i)
      have H (W : Profile n) (hw : ∀ j, Fits L (ρ j) (W j)) :=
        let valid := law.valid he hu (V := W) (fun j => (hw j).1)
        hP _ valid.1 valid.2 rs (hrun _ hw)
      obtain ⟨hlen,hleg,hpost⟩ := H V hV
      by_cases done : ∃ X, P.step rs = .done X
      · obtain ⟨X,hX⟩ := done
        have all (W : Profile n) (hw : ∀ j, Fits L (ρ j) (W j)) :
            Perfect (2*ε) W X := law.undo he (fun j => (hw j).1) ((H W hw).2.2 X hX)
        have hg := all V hV
        refine ⟨L,X,hL,⟨hg.1,hg.2.1,?_⟩,by gcongr⟩
        intro l hl v hfit j
        obtain ⟨i,rfl⟩ := hr l hl
        let W := Function.update V i v
        have hw : ∀ u, Fits L (ρ u) (W u) := by
          intro u
          by_cases eq : u = i
          · subst u; simpa [W] using hfit
          · simpa [W,eq] using hV u
        simpa [W] using (all W hw).2.2 i j
      obtain ⟨i,x,y,r,hle,hreply⟩ := mixed_reply law V (P.step rs) hleg done
      obtain ⟨D,hD,hcost,hkeep⟩ := step_run (ρ := ρ) hp hL i hle _ (hv i)
      have reach (W : Profile n) (hw : ∀ j, Fits D (ρ j) (W j)) :
          IsReachableTranscript P (F ∘ W) (rs ++ [r]) :=
        (hrun W (hkeep W hw).1).snoc (hreply _ (hkeep W hw).2)
      obtain ⟨M,X,hM,hX,hh⟩ := ih D (rs ++ [r]) (by simp; omega) hD reach
      simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at hh
      exact ⟨M,X,hM,hX,by linarith only [hh,hcost]⟩
  simpa using aux (q+1) L [] (by simp) h (fun _ _ => .nil)

lemma WorksUnique.play (hP : WorksUnique P q ε)
    (he : 0 < ε) (hu : ε ≤ 1) : Play n (2*ε) q := hP.playWith True he hu

end CakePrecision
