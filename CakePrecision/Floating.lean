import CakePrecision.Results

/-! Binary rounding with a column sum bound, using the two-color case of
the basic feasible solution lemma from LeanCubic. All data are public. -/
noncomputable section
namespace CakePrecision.Zoom
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory
open Finset
variable {n : ℕ} {ε x y h H : ℝ} {V : Profile n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

structure Piece (n : ℕ) where
  c : ChartCell
  w : Fin n → ℝ

abbrev Tray (n : ℕ) := List (Piece n)
abbrev Mix (n : ℕ) := List (Piece n × ℝ)
def wt (u : Piece n) := ∑ i, u.w i
def bare (L : Mix n) : Tray n := L.map Prod.fst
def val (L : Tray n) (i : Fin n) := total L (fun u => u.w i)
def gain (L : Mix n) (i : Fin n) := total L (fun u => u.2 * u.1.w i)
def Rates (L : Mix n) := ∀ u ∈ L, 0 ≤ u.2 ∧ u.2 ≤ 1
def sizeF (L : Mix n) : ℕ := (L.map fun u => if u.2 = 1 ∨ u.2 = 0 then 0 else 1).sum
@[simp] lemma val_app (A B : Tray n) (i) : val (A++B) i = val A i + val B i := tot_app _ _ _
@[simp] lemma val_cons (a : Piece n) (A : Tray n) (i) :
    val (a::A) i = a.w i + val A i := tot_cons _ _ _
@[simp] lemma val_nil (i : Fin n) : val [] i = 0 := rfl

lemma shuffle (A B C D : Tray n) :
    ((A++C)++(B++D)).Perm ((A++B)++(C++D)) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := B)).append_right D

lemma unpack (L : Mix n) (h : Rates L) :
    ∃ (A B : Tray n) (U : Mix n), (A++B++bare U).Perm (bare L) ∧ Rates U ∧
      U.length = sizeF L ∧ ∀ i, val A i + gain U i = gain L i := by
  induction L with
  | nil => exact ⟨[],[],[],.refl _,h,rfl,fun _ => zero_add _⟩
  | cons u L ih =>
    obtain ⟨A,B,U,hp,hr,hl,hv⟩ := ih fun v hv => h v (by simp [hv])
    have shift (T S : Tray n) : (T++u.1::S).Perm (u.1::(T++S)) := List.perm_middle
    by_cases e : u.2 = 1
    · refine ⟨u.1::A,B,U,hp.cons _,hr,by simpa [sizeF,e] using hl,fun i => ?_⟩
      rw [val_cons,add_assoc,hv]; simp [gain,e]
    by_cases z : u.2 = 0
    · refine ⟨A,u.1::B,U,?_,hr,by simpa [sizeF,z] using hl,fun i => ?_⟩
      · simpa only [List.append_assoc,List.cons_append,bare,List.map_cons] using
          ((shift A B).append_right (bare U)).trans (hp.cons u.1)
      · rw [hv]; simp [gain,z]
    refine ⟨A,B,u::U,(shift _ _).trans (hp.cons _),?_,?_,fun i => ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact h _ (by simp)
      · exact hr v hv
    · simp [sizeF,e,z] at hl ⊢; omega
    · specialize hv i; simp only [gain,tot_cons] at hv ⊢; linarith

lemma sparse (L : Mix n) (h : Rates L) (D : Finset (Fin n)) :
    ∃ (A B : Tray n) (U : Mix n), (A++B++bare U).Perm (bare L) ∧ Rates U ∧
      U.length ≤ D.card ∧ ∀ i ∈ D, val A i + gain U i = gain L i := by
  let p (j : Fin L.length) (b : Bool) := if b then (L.get j).2 else 1-(L.get j).2
  let W (i : Fin D.card) (j : Fin L.length) (b : Bool) :=
    if b then (L.get j).1.w (D.equivFin.symm i) else 0
  have hn (j) (b) : 0 ≤ p j b := by
    have a := h _ (List.get_mem L j)
    cases b
    · exact sub_nonneg.mpr a.2
    · exact a.1
  obtain ⟨q,hq,_,hs,hw,_,hc,_⟩ := bfs_rate_sparsification W p hn (by simp [p])
  simp only [Fintype.sum_bool] at hs
  let R : Mix n := List.ofFn fun j => ((L.get j).1,q j true)
  have hr : Rates R := by
    intro u hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨hq _ _,by dsimp; linarith [hs j,hq j false]⟩
  have he : bare R = bare L := by
    rw [bare]
    simp only [R,List.map_ofFn,Function.comp_def]
    exact (List.map_ofFn (f := L.get) (g := Prod.fst)).symm.trans (by rw [List.ofFn_get]; rfl)
  obtain ⟨A,B,U,hp,ht,hl,hv⟩ := unpack R hr
  refine ⟨A,B,U,he ▸ hp,ht,?_,fun i hi => ?_⟩
  · rw [hl,sizeF]; simp only [R,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    refine le_trans (Finset.sum_le_sum ?_) hc
    intro j _
    split
    · exact Nat.zero_le _
    next he =>
      have hf : rateSupp q j = Finset.univ := by
        ext b
        simp only [mem_rateSupp,Finset.mem_univ,iff_true]
        rcases not_or.mp he with ⟨a,b'⟩
        cases b
        · exact lt_of_le_of_ne (hq _ _) fun hz => a (by linarith [hs j])
        · exact lt_of_le_of_ne (hq _ _) (Ne.symm b')
      simp [hf]
  · rw [hv]
    have e := hw (D.equivFin ⟨i,hi⟩)
    have ef : gain L i = ∑ j : Fin L.length, (L.get j).2 * (L.get j).1.w i := by
      have a := congrArg (fun T : Mix n => gain T i) (List.ofFn_get L)
      simpa only [gain,total,List.map_ofFn,List.sum_ofFn,Function.comp_def] using a.symm
    rw [ef]
    simpa [gain,total,R,List.map_ofFn,List.sum_ofFn,Function.comp_def,Fintype.sum_bool,W,p,
      mul_comm] using e


lemma constant_total {α : Type} (L : List α) (a : ℝ) :
    total L (fun _ => a) = L.length * a := by
  induction L <;> simp [*,add_mul,add_comm]

lemma floatRound (L : Mix n) (hr : Rates L) (hh : 0 < h)
    (hc : ∀ a ∈ bare L, (∀ i, 0 ≤ a.w i) ∧ wt a ≤ h) :
    ∃ A B : Tray n, (A++B).Perm (bare L) ∧ ∀ i, |val A i - gain L i| ≤ h := by
  by_cases hz : L = []
  · subst L; exact ⟨[],[],.refl _,fun i => by simpa [gain] using hh.le⟩
  let D := Finset.univ.filter fun i => h < val (bare L) i
  have pos (a) (ha : a ∈ L) (i) := (hc a.1 (List.mem_map_of_mem ha)).1 i
  have hv (i) : 0 ≤ val (bare L) i := tot_pos fun a ha => (hc a ha).1 i
  have hd : D.card < L.length := by
    by_cases hm : D.Nonempty
    · have s : (D.card:ℝ)*h < (L.length:ℝ)*h := calc
        _ = ∑ _i ∈ D, h := by simp
        _ < ∑ i ∈ D, val (bare L) i := sum_lt_sum_of_nonempty hm fun i hi => (mem_filter.mp hi).2
        _ ≤ ∑ i, val (bare L) i :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hv i
        _ = total (bare L) wt := tot_sum (bare L) Piece.w
        _ ≤ total (bare L) (fun _ => h) := tot_mono fun a ha => (hc a ha).2
        _ = _ := by simp [constant_total,bare]
      exact_mod_cast (lt_of_mul_lt_mul_right s hh.le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hm,Finset.card_empty]
      exact List.length_pos_iff.mpr hz
  obtain ⟨A,B,U,hp,hu,hl,eq⟩ := sparse L hr D
  have sub (a) (ha : a ∈ bare U) := hc a (hp.mem_iff.mp (by simp [ha]))
  obtain ⟨Y,Z,hy,he⟩ := floatRound U hu hh sub
  have p := ((shuffle A B Y Z).trans (hy.append_left (A++B))).trans hp
  refine ⟨A++Y,B++Z,p,fun i => ?_⟩
  by_cases hi : i ∈ D
  · rw [val_app,← eq _ hi,add_sub_add_left_eq_sub]; exact he i
  have small := le_of_not_gt fun e => hi (mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have m : 0 ≤ gain L i := tot_pos fun a ha => mul_nonneg (hr a ha).1 (pos _ ha i)
  have u : gain L i ≤ val (bare L) i := by
    simp only [val,bare,total,List.map_map,Function.comp_def]
    exact tot_mono fun a ha => mul_le_of_le_one_left (pos _ ha i) (hr _ ha).2
  have v : val (A++Y) i + val (B++Z) i = val (bare L) i := by
    rw [← val_app]; exact tot_perm p _
  have l : 0 ≤ val (A++Y) i := tot_pos fun a ha =>
    (hc a (p.mem_iff.mp (List.mem_append_left _ ha))).1 i
  have r : 0 ≤ val (B++Z) i := tot_pos fun a ha =>
    (hc a (p.mem_iff.mp (List.mem_append_right _ ha))).1 i
  rw [abs_le]; constructor <;> linarith
termination_by L.length
decreasing_by exact hl.trans_lt hd

end CakePrecision.Zoom
