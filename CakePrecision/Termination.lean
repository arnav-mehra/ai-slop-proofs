import CakePrecision.History

/-! Consequences of the transcript definition. The specification rules
    out a protocol that consumes its full budget and asks another question. -/
namespace CakePrecision
open LeanCubic Set
variable {n q : ℕ} {V : Profile n} {P : RWProtocol n}
    {post : Allocation n → Prop} {rs : List ℝ}

theorem Bounded.progress (h : Bounded P V q post) (hr : IsReachableTranscript P V rs) :
    (∃ X, P.step rs = .done X ∧ post X) ∨
      (rs.length < q ∧ ∃ r, LegalReply V (P.step rs) r) := by
  obtain ⟨_,hleg,hout⟩ := h rs hr
  by_cases hd : ∃ X, P.step rs = .done X
  · obtain ⟨X,e⟩ := hd
    exact .inl ⟨X,e,hout X e⟩
  have he : ∃ r, LegalReply V (P.step rs) r := by
    cases heq : P.step rs with
    | done X => exact (hd ⟨X,heq⟩).elim
    | eval i x y =>
      rw [heq] at hleg
      exact ⟨_,hleg.1,hleg.2.1,hleg.2.2,rfl⟩
    | cut i x t =>
      rw [heq] at hleg
      obtain ⟨h0,h1,ht,ht'⟩ := hleg
      obtain ⟨y,⟨hy,hy'⟩,eq⟩ := (V i).exists_cut_point h0 h1 ht ht'
      exact ⟨y,h0,h1,ht,ht',hy,hy',eq⟩
  obtain ⟨r,hr'⟩ := he
  have hl := (h _ (hr.snoc hr')).1
  simp only [List.length_append,List.length_singleton] at hl
  exact .inr ⟨hl,r,hr'⟩

theorem Bounded.halts (h : Bounded P V q post) (hr : IsReachableTranscript P V rs) :
    ∃ ys X, rs.IsPrefix ys ∧ IsReachableTranscript P V ys ∧ ys.length ≤ q ∧
      P.step ys = .done X ∧ post X := by
  suffices aux : ∀ k : ℕ, ∀ xs, IsReachableTranscript P V xs → q ≤ xs.length + k →
      ∃ ys X, xs.IsPrefix ys ∧ IsReachableTranscript P V ys ∧ ys.length ≤ q ∧
        P.step ys = .done X ∧ post X from aux q rs hr (by omega)
  intro k
  induction k with
  | zero =>
    intro xs hx hk
    rcases h.progress hx with ⟨X,he,hp⟩|⟨hl,_⟩
    · exact ⟨xs,X,List.prefix_rfl,hx,(h _ hx).1,he,hp⟩
    · omega
  | succ k ih =>
    intro xs hx hk
    rcases h.progress hx with ⟨X,he,hp⟩|⟨_,r,hr'⟩
    · exact ⟨xs,X,List.prefix_rfl,hx,(h _ hx).1,he,hp⟩
    obtain ⟨ys,X,hp,hh⟩ := ih _ (hx.snoc hr') (by simp; omega)
    exact ⟨ys,X,(List.prefix_append xs _).trans hp,hh⟩

theorem UniqueCuts.leftmost (h : UniqueCuts V) {i : Fin n} {a t r : ℝ}
    (hr : LegalReply V (.cut i a t) r) :
    ∀ b ∈ Icc a 1, (V i).val (Icc a b) = t → r ≤ b := by
  obtain ⟨ha,_,_,_,_,hr1,he⟩ := hr
  intro b hb he'
  exact le_of_not_gt fun lt => (h i a b r ha hb.1 lt hr1).ne (he'.trans he.symm)

end CakePrecision
