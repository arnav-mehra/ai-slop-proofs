import CakePrecision.Floating

/-! Public interval lists with cached values, and a query for splitting a cell. -/
noncomputable section
namespace CakePrecision.Zoom
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory
open Finset
variable {n : ℕ} {ε x y h H : ℝ} {V : Profile n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {A B L : Tray n} {u : Piece n}
def area (L : Tray n) := ⋃ u ∈ L, u.c.toSet
def Read (V : Profile n) (u : Piece n) :=
  u.c.Valid ∧ ∀ i, u.w i = (V i).val u.c.toSet
def Sound (V : Profile n) (h : ℝ) (L : Tray n) :=
  L.Pairwise (fun u v => Disjoint u.c.toSet v.c.toSet) ∧ ∀ u ∈ L, Read V u ∧ wt u ≤ h

@[simp] lemma area_nil : area ([] : Tray n) = ∅ := by simp [area]
@[simp] lemma area_cons (u : Piece n) (L : Tray n) :
    area (u::L) = u.c.toSet ∪ area L := by simp [area]
@[simp] lemma area_app (A B : Tray n) : area (A++B) = area A ∪ area B := by
  induction A <;> simp [*,Set.union_assoc]
lemma area_perm (p : A.Perm B) : area A = area B := by
  unfold area; simp_rw [p.mem_iff]
lemma Sound.perm (g : Sound V h A) (p : A.Perm B) : Sound V h B :=
  ⟨(List.Perm.pairwise_iff (R := fun u v : Piece n => Disjoint u.c.toSet v.c.toSet)
    (fun d => d.symm) p).mp g.1,fun a ha => g.2 a (p.mem_iff.mpr ha)⟩
lemma Sound.raise (g : Sound V h A) (e : h ≤ H) : Sound V H A :=
  ⟨g.1,fun a ha => ⟨(g.2 a ha).1,(g.2 a ha).2.trans e⟩⟩
@[simp] lemma sound_app : Sound V h (A++B) ↔ Sound V h A ∧ Sound V h B ∧
    Disjoint (area A) (area B) := by
  simp only [Sound,List.pairwise_append,List.forall_mem_append,area,Set.disjoint_iUnion_left,
    Set.disjoint_iUnion_right]
  constructor
  · rintro ⟨⟨a,b,d⟩,x,y⟩
    exact ⟨⟨a,x⟩,⟨b,y⟩,fun j hj i hi => d i hi j hj⟩
  · rintro ⟨⟨a,x⟩,⟨b,y⟩,d⟩
    exact ⟨⟨a,b,fun i hi j hj => d j hj i hi⟩,x,y⟩
@[simp] lemma sound_nil : Sound V h [] := by simp [Sound]
@[simp] lemma sound_one : Sound V h [u] ↔ Read V u ∧ wt u ≤ h := by simp [Sound]
lemma sound_cons : Sound V h (u::L) ↔ (Read V u ∧ wt u ≤ h) ∧ Sound V h L ∧
    Disjoint u.c.toSet (area L) := by
  simpa using (sound_app (V := V) (h := h) (A := [u]) (B := L))
lemma Sound.bundle (g : Sound V h L) : IsCakeBundle (area L) := by
  induction L with
  | nil => rw [area_nil]; exact VerifiedReturns.isCakeBundle_empty
  | cons u L ih =>
    obtain ⟨⟨hu,_⟩,gl,_⟩ := sound_cons.mp g
    rw [area_cons]
    exact VerifiedReturns.IsCakeBundle.union
      ⟨[u.c.toSet],by simpa using hu.1.isCakeInterval,by simp⟩ (ih gl)
lemma Sound.read (g : Sound V h L) (i) : val L i = (V i).val (area L) := by
  induction L with
  | nil => simp [CakeValuation.val]
  | cons u L ih =>
    obtain ⟨⟨hu,_⟩,gl,d⟩ := sound_cons.mp g
    rw [val_cons,area_cons,(V i).val_union_disjoint d gl.bundle.measurableSet,ih gl,hu.2]
lemma Read.nn (g : Read V u) (i) : 0 ≤ u.w i := by rw [g.2]; exact (V i).val_nonneg _
lemma Sound.nn (g : Sound V h L) (i) : 0 ≤ val L i := by rw [g.read]; exact (V i).val_nonneg _
lemma Sound.wt (g : Sound V h L) : total L Zoom.wt = ∑ i, (V i).val (area L) := by
  simp_rw [← g.read]; exact (tot_sum L Piece.w).symm

structure Halves (V : Profile n) (u a b : Piece n) : Prop where
  left : Read V a
  right : Read V b
  sep : Disjoint a.c.toSet b.c.toSet
  cover : a.c.toSet ∪ b.c.toSet = u.c.toSet
  wl : wt a ≤ 3/4*wt u
  wr : wt b ≤ 3/4*wt u

lemma Halves.add {a b : Piece n} (g : Read V u) (f : Halves V u a b) (i) :
    a.w i + b.w i = u.w i := by
  rw [g.2,← f.cover,(V i).val_union_disjoint f.sep f.right.1.measurableSet,f.left.2,f.right.2]
lemma Halves.sum {a b : Piece n} (g : Read V u) (f : Halves V u a b) :
    wt a + wt b = wt u := by
  unfold wt; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => f.add g i

def bisect (u : Piece n) : RWTree n (Piece n × Piece n) :=
  (weightedMedianBisectAndRead id (fun _ => 1) Finset.univ u.c u.w).bind fun r =>
    .pure (⟨r.2.1,r.2.2.2.1⟩,⟨r.2.2.1,r.2.2.2.2⟩)
lemma bisect_spec (g : Read V u) :
    RWTree.Spec V (fun r => Halves V u r.1 r.2) (2*n) (bisect u) := by
  have s := spec_weightedMedianBisectAndRead V (@id (Fin n)) (fun _ => 1) (by simp)
    Finset.univ u.c g.1 u.w (fun i _ => g.2 i)
  rw [Finset.card_univ,Fintype.card_fin] at s
  refine (s.bind (q₂ := 0) ?_).mono_budget le_rfl
  rintro ⟨x,a,b,v,w⟩ ⟨_,_,_,_,ha,hb,hd,hu,hv,hw,hl,hr⟩
  simp only [Finset.mem_univ,forall_true_left,id_eq,one_mul] at hv hw hl hr
  apply RWTree.Spec.pure
  exact ⟨⟨ha,hv⟩,⟨hb,hw⟩,hd,hu,by simpa [wt,hv] using hl,by simpa [wt,hw] using hr⟩

end CakePrecision.Zoom
