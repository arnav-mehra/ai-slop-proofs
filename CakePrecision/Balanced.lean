import CakePrecision.Grid
import CakePrecision.Divide

/-! Recursion on the number of intended recipients, with a fixed set of
observers throughout. The decision tree is chosen before the profile. -/
noncomputable section
namespace CakePrecision.Zoom
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory
open Finset
variable {n : ℕ} {ε x y h H : ℝ} {V : Profile n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {S : Finset (Fin n)} {L : Tray n} {k J : ℕ} {z : Pairing n} {X Y : Allocation n}

structure Won (V : Profile n) (ε : ℝ) (S : Finset (Fin n)) (U : Set ℝ) (X : Allocation n) : Prop where
  ok : ∀ j ∈ S, IsCakeBundle (X j) ∧ 1/(n:ℝ) ≤ (V j).val (X j) ∧
    ∀ i, |(V i).val (X j) - 1/n| ≤ ε
  disj : (S : Set (Fin n)).PairwiseDisjoint X
  cover : (⋃ i ∈ S, X i) = U

def merge (z : Pairing n) (X Y : Allocation n) : Allocation n :=
  fun i => if i ∈ z.l then X i else Y i

lemma join (c : Children V H ε S L k z) (a : Won V ε z.l (area z.a) X)
    (b : Won V ε z.r (area z.b) Y) : Won V ε S (area L) (merge z X Y) := by
  have l (i) (hi : i ∈ z.l) : merge z X Y i = X i := ite_eq_left hi
  have r (i) (hi : i ∈ z.r) : merge z X Y i = Y i :=
    ite_eq_right fun hl => Finset.disjoint_left.mp c.groups.sep hl hi
  have sep (i) (hi : i ∈ z.l) (j) (hj : j ∈ z.r) : Disjoint (X i) (Y j) := by
    have ds := c.sep
    rw [← a.cover,← b.cover] at ds
    exact ds.mono (fun _ h => Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)
      (fun _ h => Set.mem_iUnion₂.mpr ⟨j,hj,h⟩)
  have cases' (i) (hi : i ∈ S) : i ∈ z.l ∨ i ∈ z.r := Finset.mem_union.mp (c.groups.cover.symm ▸ hi)
  constructor
  · intro i hi
    rcases cases' i hi with h|h
    · rw [l _ h]; exact a.ok i h
    · rw [r _ h]; exact b.ok i h
  · intro i hi j hj ne
    unfold Function.onFun
    rcases cases' i hi with u|u <;> rcases cases' j hj with v|v
    · rw [l _ u,l _ v]; exact a.disj u v ne
    · rw [l _ u,r _ v]; exact sep _ u _ v
    · rw [r _ u,l _ v]; exact (sep _ v _ u).symm
    · rw [r _ u,r _ v]; exact b.disj u v ne
  · rw [← c.cover,← a.cover,← b.cover]
    ext x
    simp only [Set.mem_iUnion,exists_prop,Set.mem_union]
    constructor
    · rintro ⟨i,hi,hx⟩
      rcases cases' i hi with h|h
      · rw [l _ h] at hx; exact .inl ⟨i,h,hx⟩
      · rw [r _ h] at hx; exact .inr ⟨i,h,hx⟩
    · rintro (⟨i,hi,hx⟩|⟨i,hi,hx⟩)
      · exact ⟨i,c.groups.cover ▸ Finset.mem_union_left _ hi,by rw [l _ hi]; exact hx⟩
      · exact ⟨i,c.groups.cover ▸ Finset.mem_union_right _ hi,by rw [r _ hi]; exact hx⟩

theorem recurse (hn : 0 < n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1) (hh : 0 < H)
    (lim : (3/4)^J*H ≤ ε/16) (m : ℕ) (S : Finset (Fin n)) (L : Tray n) (hs : S.card = m+1) :
    ∃ P : Protocol n, ∀ V, Group V H ε S L →
      RWTree.Spec V (Won V ε S (area L)) (m*cost n J) P := by
  induction m using Nat.strong_induction_on generalizing S L with
  | ind m ih =>
    by_cases h : S.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      refine ⟨.pure (fun _ => area L),fun V g => .pure ⟨?_,by simp,by simp⟩⟩
      intro j hj
      refine ⟨g.sound.bundle,?_,fun u => ?_⟩
      · simpa [g.sound.read] using g.own j hj
      · simpa [Near,g.sound.read] using g.near u
    have big : 2 ≤ S.card := by omega
    obtain ⟨P,hP⟩ := divide S L big J hn he hu hh lim
    have next (z : Pairing n) : ∃ Q : Protocol n, ∀ V, Children V H ε S L (S.card/2) z →
        RWTree.Spec V (Won V ε S (area L)) ((m-1)*cost n J) Q := by
      by_cases ok : Groups S (S.card/2) z
      · have l := ok.size
        have r := ok.other
        obtain ⟨A,hA⟩ := ih (z.l.card-1) (by omega) z.l z.a (by omega)
        obtain ⟨B,hB⟩ := ih (z.r.card-1) (by omega) z.r z.b (by omega)
        refine ⟨A.bind fun X => B.bind fun Y => .pure (merge z X Y),fun V c => ?_⟩
        rw [show m-1 = z.l.card-1+(z.r.card-1) by omega,Nat.add_mul]
        exact (hA V c.left).bind fun X a =>
          (hB V c.right).bind (q₂ := 0) fun Y b => .pure (join c a b)
      exact ⟨.pure (fun _ => ∅),fun V c => (ok c.groups).elim⟩
    choose Q hQ using next
    refine ⟨P.bind Q,fun V g => ?_⟩
    have eq : m*cost n J = cost n J+(m-1)*cost n J := by
      rw [add_comm,← Nat.succ_mul,show (m-1).succ = m by omega]
    rw [eq]
    exact (hP V g).bind fun z c => hQ z V c

def charge (n J : ℕ) := 128*n^3+(n-1)*cost n J

theorem balanced (hn : 0 < n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1)
    (lim : (3/4)^J*cap n ≤ ε/16) :
    charge n J ∈ feasible n (Fair ε) := by
  obtain ⟨P,hP⟩ := grid hn
  have sz : (Finset.univ : Finset (Fin n)).card = n-1+1 := by simp; omega
  choose Q hQ using fun L : Tray n => recurse hn he hu (cap_pos hn) lim (n-1) Finset.univ L sz
  refine ⟨(P.bind Q).toProtocol,fun V hv => spec_sound ?_⟩
  refine (hP V hv).bind ?_
  rintro L ⟨g,e⟩
  have group : Group V (cap n) ε Finset.univ L := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    constructor
    · exact g
    · intro i; simp [Near,g.read,e,hv i,div_self hn',he.le]
    · intro i _; simp [g.read,e,hv i,div_self hn']
  apply (hQ L V group).mono_post
  intro X w
  have ha : IsAllocation X := ⟨fun i => (w.ok i (Finset.mem_univ _)).1,
    fun _ _ ne => w.disj (Finset.mem_univ _) (Finset.mem_univ _) ne⟩
  have hc : LeanCubic.IsComplete X := by simpa [LeanCubic.IsComplete,e] using w.cover
  exact ⟨⟨ha,hc,fun i j => (w.ok j (Finset.mem_univ _)).2.2 i⟩,
    fun i => (w.ok i (Finset.mem_univ _)).2.1⟩

end CakePrecision.Zoom
