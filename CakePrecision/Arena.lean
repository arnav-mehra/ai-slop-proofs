import CakePrecision.Record
noncomputable section
namespace CakePrecision
open LeanCubic MeasureTheory Set Tile
variable {b g c k : ℕ} {a θ : ℝ} {A : Rows b g}
abbrev Board (b g : ℕ) := List (Tile b g)
abbrev Role (b g : ℕ) := Fin g ⊕ Fin b
structure Arena (a θ : ℝ) (A : Rows b g) (c : ℕ) (L : Board b g) : Prop where
  good : ∀ t ∈ L, OK a θ A c t
  sep : separated L
  norm : ∀ l, total L (load l) = 1

def pre (L : Board b g) (l : Role b g) (y : ℝ) := total L (reading l y)
def Extends (L M : Board b g) :=
  ∀ l y, Knows L l y → Knows M l y ∧ pre M l y = pre L l y

variable {L M : Board b g}
lemma Arena.perm (h : Arena a θ A c L) (hp : L.Perm M) : Arena a θ A c M :=
  ⟨fun t ht => h.good t (hp.mem_iff.mpr ht),
   (hp.pairwise_iff (fun h => Disjoint.symm h)).mp h.sep,
   fun l => (tot_perm hp _).symm.trans (h.norm l)⟩

lemma endpoint (hp : Params a θ A c k) (h : Arena a θ A c L) (l : Role b g) (x : ℝ) :
    ∃ M, Arena a θ A c M ∧ total M (price a c k) ≤ total L (price a c k) + 32 ∧
      Extends L M ∧ Knows M l x ∧ ∀ y, pre M l y = pre L l y := by
  by_cases known : Knows L l x
  · exact ⟨L,h,by linarith,fun _ _ h => ⟨h,rfl⟩,known,fun _ => rfl⟩
  classical
  unfold Knows knows at known
  push Not at known
  obtain ⟨t,ht,i,rfl,hi,_⟩ := known
  let N := L.erase t
  have p : L.Perm (t::N) := List.perm_cons_erase ht
  have hh := h.perm p
  obtain ⟨D,hd⟩ := update_exists hp (h.good _ ht) i hi
  obtain ⟨hn,hs⟩ := List.pairwise_cons.mp hh.sep
  have out (s) (hmem : s ∈ N) : ¬ s.inside x :=
    fun he => Set.disjoint_left.mp (hn s hmem) (show x ∈ t.seg from ⟨hi.1,hi.2.le⟩)
      ⟨he.1,he.2.le⟩
  refine ⟨D++N,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro s hmem
    exact (List.mem_append.mp hmem).elim (hd.valid s) (fun e => hh.good _ (List.mem_cons_of_mem t e))
  · exact List.pairwise_append.mpr ⟨hd.sep,hs,fun s hs u hu => (hn u hu).mono_left (hd.sub _ hs)⟩
  · intro j
    rw [tot_app,hd.norm,← tot_cons,hh.norm]
  · rw [tot_app,tot_perm p,tot_cons]
    linarith only [hd.cost]
  · intro j y hy
    have e : Knows (t::N) j y := fun s hs => hy s (p.mem_iff.mpr hs)
    obtain ⟨hm,hr⟩ := hd.keep j y (.inl (e _ (by simp)))
    refine ⟨fun s hs => (List.mem_append.mp hs).elim (hm s)
      (fun hw => e s (List.mem_cons_of_mem t hw)),?_⟩
    rw [pre,pre,tot_perm p,tot_app,hr,tot_cons]
  · intro s hs
    exact (List.mem_append.mp hs).elim ((hd.keep _ _ (.inr ⟨rfl,rfl⟩)).1 s)
      (fun hw _ _ hy => (out _ hw hy).elim)
  · intro y
    rw [pre,pre,tot_perm p,tot_app,hd.active,tot_cons]

theorem observe (hp : Params a θ A c k) (h : Arena a θ A c L) (l : Role b g) (x y : ℝ) :
    ∃ M, Arena a θ A c M ∧ total M (price a c k) ≤ total L (price a c k) + 64 ∧
      Extends L M ∧ Knows M l x ∧ Knows M l y ∧ ∀ z, pre M l z = pre L l z := by
  obtain ⟨D,hd,hdc,hde,hx,hdp⟩ := endpoint hp h l x
  obtain ⟨M,hm,hmc,hme,hy,hmp⟩ := endpoint hp hd l y
  refine ⟨M,hm,by linarith,?_,(hme _ _ hx).1,hy,fun z => (hmp z).trans (hdp z)⟩
  intro j z hz
  obtain ⟨he,hr⟩ := hde _ _ hz
  exact ⟨(hme _ _ he).1,(hme _ _ he).2.trans hr⟩

end CakePrecision
