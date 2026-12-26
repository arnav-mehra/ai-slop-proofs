import CakePrecision.Directions
import LeanCubic.LowerBound.Grids
import LeanCubic.UpperBound.RWTree

noncomputable section
namespace CakePrecision
open MeasureTheory LeanCubic Set
variable {α : Type} {b g n k c : ℕ}

def total (L : List α) (v : α → ℝ) := (L.map v).sum
@[simp] lemma tot_nil (v : α → ℝ) : total [] v = 0 := rfl
@[simp] lemma tot_cons (x : α) (L : List α) (v : α → ℝ) :
    total (x::L) v = v x + total L v := by simp [total]
@[simp] lemma tot_app (L M : List α) (v : α → ℝ) :
    total (L++M) v = total L v + total M v := by simp [total]
@[simp] lemma tot_zero (L : List α) : total L (fun _ => 0) = 0 := by simp [total]
lemma tot_congr {L : List α} {v w : α → ℝ} (h : ∀ x ∈ L, v x = w x) :
    total L v = total L w := congrArg List.sum (List.map_congr_left h)
lemma tot_mono {L : List α} {v w : α → ℝ} (h : ∀ x ∈ L, v x ≤ w x) :
    total L v ≤ total L w := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [tot_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
lemma tot_pos {L : List α} {v : α → ℝ} (h : ∀ x ∈ L, 0 ≤ v x) :
    0 ≤ total L v := by simpa using tot_mono (v := fun _ => 0) h
lemma tot_add (L : List α) (v w : α → ℝ) :
    total L (fun t => v t + w t) = total L v + total L w := List.sum_map_add
lemma tot_sub (L : List α) (v w : α → ℝ) :
    total L (fun t => v t - w t) = total L v - total L w := by
  induction L <;> simp_all; ring
lemma tot_abs (L : List α) (v : α → ℝ) :
    |total L v| ≤ total L (fun t => |v t|) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [tot_cons,tot_cons]; exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
lemma tot_mul (L : List α) (x : ℝ) (v : α → ℝ) :
    total L (fun t => x*v t) = x*total L v := List.sum_map_mul_left _ _ _
lemma tot_sum {ι : Type} [Fintype ι] (L : List α) (v : α → ι → ℝ) :
    (∑ i, total L fun t => v t i) = total L fun t => ∑ i, v t i := by
  induction L <;> simp_all [Finset.sum_add_distrib]
lemma tot_perm {L M : List α} (h : L.Perm M) (v : α → ℝ) :
    total L v = total M v := (h.map v).sum_eq

abbrev Book (g : ℕ) := List (ℝ × Fin g)

lemma median (R : Book g) (h : 0 < R.length) :
    ∃ p ∈ R, 2*(R.filter fun a => decide (a.1 < p.1)).length ≤ R.length ∧
              2*(R.filter fun a => decide (p.1 < a.1)).length ≤ R.length := by
  let cmp (x y : ℝ × Fin g) := decide (x.1 ≤ y.1)
  let T := R.mergeSort cmp
  have hp : T.Perm R := List.mergeSort_perm R cmp
  have ho : T.Pairwise (fun x y => x.1 ≤ y.1) := by
    have hh := List.pairwise_mergeSort (le := cmp)
      (by simp only [cmp,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp [cmp]; exact fun a _ b _ => le_total a b) R
    simpa [T,cmp] using hh
  let i := R.length/2
  have hi : i < T.length := by rw [hp.length_eq]; unfold i; omega
  let p := T[i]
  let U := T.take i
  let V := T.drop (i+1)
  have ht : T = U ++ p::V := by
    simpa only [U,V,p,List.drop_eq_getElem_cons hi] using (List.take_append_drop i T).symm
  rw [ht,List.pairwise_append,List.pairwise_cons] at ho
  refine ⟨p,hp.mem_iff.mp (by rw [ht]; simp),?_,?_⟩
  · let f (x : ℝ × Fin g) := decide (x.1 < p.1)
    have hz : V.filter f = [] := List.filter_eq_nil_iff.mpr fun a ha => by
      simp [f,not_lt.mpr (ho.2.1.1 a ha)]
    rw [← (hp.filter f).length_eq,ht,List.filter_append]
    have e : f p = false := by simp [f]
    simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,hz,List.append_nil]
    have hu := List.length_filter_le f U
    have hh : U.length ≤ i := by simp [U]
    unfold i at hh
    omega
  · let f (x : ℝ × Fin g) := decide (p.1 < x.1)
    have hz : U.filter f = [] := List.filter_eq_nil_iff.mpr fun a ha => by
      simp [f,not_lt.mpr (ho.2.2 a ha p (by simp))]
    rw [← (hp.filter f).length_eq,ht,List.filter_append]
    have e : f p = false := by simp [f]
    simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,hz,List.nil_append]
    have hv := List.length_filter_le f V
    have hh : V.length = R.length - (R.length/2+1) := by simp [V,i,hp.length_eq]
    omega

structure Tile (b g : ℕ) where
  lo : ℝ
  hi : ℝ
  tag : Fin b
  f : Vec g
  r : ℝ
  recs : Book g

namespace Tile
variable {a θ : ℝ} {A : Rows b g}
def seg (t : Tile b g) := Ioc t.lo t.hi
def len (t : Tile b g) := t.hi - t.lo
def inside (t : Tile b g) (x : ℝ) := t.lo < x ∧ x < t.hi
def seen (t : Tile b g) := (t.recs.map Prod.snd).toFinset
def mass (a : ℝ) (t : Tile b g) := a*t.len*t.r
/-- At depth zero the potential counts live cells for the baseline cubic bound. -/
def charge (k : ℕ) (r : ℝ) := if k = 0 then (1:ℝ) else score k r
def price (a : ℝ) (c k : ℕ) (t : Tile b g) :=
  (c:ℝ)*charge k (t.mass a) + 16*((2*t.recs.length-c : ℕ):ℝ)
def weightAt (t : Tile b g) : Fin g ⊕ Fin b → ℝ
  | .inl i => t.f i
  | .inr j => if j = t.tag then b else 0
def reading (i : Fin g ⊕ Fin b) (x : ℝ) (t : Tile b g) :=
  t.weightAt i * volume.real (Iic x ∩ t.seg)
def knows (t : Tile b g) (i : Fin g ⊕ Fin b) (x : ℝ) :=
  ∀ j, i = Sum.inl j → t.inside x → (x,j) ∈ t.recs

structure OK (a θ : ℝ) (A : Rows b g) (c : ℕ) (t : Tile b g) : Prop where
  lo0 : 0 ≤ t.lo
  hi1 : t.hi ≤ 1
  lt : t.lo < t.hi
  cell : Cell θ A t.tag (a*t.len) t.r t.f
  records : ∀ z ∈ t.recs, t.inside z.1
  small : t.recs.length < c

variable {t : Tile b g}
lemma OK.sub (h : OK a θ A c t) : t.seg ⊆ Cake :=
  fun _ hx => ⟨h.lo0.trans hx.1.le,hx.2.trans h.hi1⟩
lemma OK.vol (h : OK a θ A c t) : volume.real t.seg = t.len := by
  rw [seg,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h.lt.le)]; rfl
lemma OK.bounds (h : OK a θ A c t) (i : Fin g) : 1/2 ≤ t.f i ∧ t.f i ≤ 3/2 :=
  ⟨(h.cell.safe i).bounds.1,(h.cell.safe i).bounds.2.1⟩
lemma OK.nonneg (h : OK a θ A c t) (i : Fin g ⊕ Fin b) : 0 ≤ t.weightAt i := by
  cases i with
  | inl i => exact le_trans (by norm_num) (h.bounds i).1
  | inr j => simp [weightAt]; split <;> positivity
lemma OK.few (h : OK a θ A c t) : t.seen.card < c := by
  apply lt_of_le_of_lt (List.toFinset_card_le _)
  simpa using h.small
end Tile
end CakePrecision
