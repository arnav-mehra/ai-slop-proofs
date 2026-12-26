import CakePrecision.Lower
noncomputable section
namespace CakePrecision
open LeanCubic MeasureTheory Tile Finset
variable {b g c k n q : ℕ} {a θ ε : ℝ} {A : Rows b g} {L : Board b g} {X : Fin n → Set ℝ}
set_option maxHeartbeats 800000

lemma total_one (h : Arena a θ A c L) (hb : 0 < b) : total L Tile.len = 1 := by
  have he : ∑ j : Fin b, total L (load (.inr j)) = (b:ℝ) := by simp [h.norm]
  have e : ∑ j : Fin b, total L (load (.inr j)) = (b:ℝ)*total L Tile.len := by
    rw [tot_sum (v := fun t j => load (.inr j) t),← tot_mul]
    exact tot_congr fun t _ => by simp [load,weightAt,ite_mul]
  rw [e] at he
  exact mul_left_cancel₀ (by positivity : (b:ℝ) ≠ 0) (by simpa using he)

lemma member_le {α : Type} {L : List α} {f : α → ℝ} (hf : ∀ t ∈ L, 0 ≤ f t)
    {t : α} (ht : t ∈ L) : f t ≤ total L f := by
  classical
  have e := List.perm_cons_erase ht
  rw [tot_perm e,tot_cons]
  exact le_add_of_nonneg_right (tot_pos fun u hu => hf u (List.mem_of_mem_erase hu))

lemma local_cap (h : Arena a θ A c L) (hx : Terminal L ε X)
    (hn : 0 < n) (he : (n:ℝ)*ε ≤ 2) (t : Tile b g) (ht : t ∈ L) (j : Fin n) :
    (n:ℝ)*b*portion (X j) t ≤ 3 := by
  obtain ⟨w,hw,eq⟩ := h.standard (.inr t.tag)
  have hv := (abs_le.mp (hx.2.2 _ (.inr trivial) _ hw j)).2
  rw [eq _ (hx.1.1 j).measurableSet] at hv
  have hh : (b:ℝ)*portion (X j) t ≤ 1/n + ε := by
    have hl := member_le (f := ordinary (.inr t.tag) (X j))
      (fun s hs => mul_nonneg ((h.good _ hs).nonneg _) measureReal_nonneg) ht
    simp only [ordinary,weightAt,ite_true] at hl
    unfold portion
    linarith only [hv,hl]
  have hi := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [mul_add,mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')] at hi
  linarith only [hi,he]

lemma many_cells (h : Arena a θ A c L) (hx : Terminal L ε X) (hb : 0 < b)
    (hg : 0 < g) (hc : 2*c ≤ g) (hn : 0 < n) (he : (n:ℝ)*ε ≤ 2) :
    n*b ≤ 51*L.length := by
  have hm (t : Tile b g) (ht : t ∈ L) :
      (n:ℝ)*b*t.len^2 ≤ 3*(t.len + ∑ j, boundary (X j) t) := by
    have aux (j : Fin n) :
        (n:ℝ)*b*t.len*portion (X j) t ≤ 3*(portion (X j) t + boundary (X j) t) := by
      have hp : 0 ≤ portion (X j) t := measureReal_nonneg
      have hl := mul_le_mul_of_nonneg_right (local_cap h hx hn he t ht j)
        (show 0 ≤ t.len from sub_nonneg.mpr (h.good _ ht).lt.le)
      unfold boundary
      split
      · linarith only [hl,hp]
      · next e =>
        rcases hp.eq_or_lt with hz|hz
        · simp [← hz]
        have hf : t.len ≤ portion (X j) t := le_of_not_gt fun he => e ⟨hz,he⟩
        linarith only [hl,hf]
    have hh := sum_le_sum (s := univ) fun j _ => aux j
    rw [← mul_sum,← mul_sum,sum_add_distrib,portion_sum h hx.1 hx.2.1 t ht] at hh
    linarith only [hh]
  have h1 := total_one h hb
  have H := tot_mono hm
  rw [tot_mul,tot_mul,tot_add,h1,← tot_sum] at H
  have hh := sum_le_sum (s := univ) fun j _ => boundary_bound h hx hg hc j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have he' : (n:ℝ)*b * total L (fun t => t.len^2) ≤ 51 := by linarith only [he,H,hh]
  have hs : 1 ≤ (L.length:ℝ) * total L (fun t => t.len^2) := by
    have ht : ∀ f : Tile b g → ℝ, total L f = ∑ i, f (L.get i) := fun f => by
      change total L f = ∑ i, (f ∘ L.get) i
      rw [← List.sum_ofFn,← List.map_ofFn,List.ofFn_get]; rfl
    have hh' := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin L.length)) (fun _ => (1:ℝ)) (fun i => (L.get i).len)
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh'
    rw [ht] at h1 ⊢
    rw [h1,one_pow] at hh'
    exact hh'
  have hl : (n:ℝ)*b ≤ 51*L.length := by
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)*b),
      mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg L.length : 0 ≤ (L.length:ℝ))]
  exact_mod_cast hl

theorem play_cubic (hn : 3000 ≤ n) (he : (n:ℝ)*ε ≤ 2)
    (hP : Play n ε q) : n^3 ≤ 7520256000*q := by
  let m := n/3
  let b := m/1000
  let c := m/32
  have hb : 0 < b := by unfold b m; omega
  have hc : 0 < c := by unfold c m; omega
  obtain ⟨A,_,hs⟩ := support_exists (m := m) (b := b) (by omega) (by unfold b; omega)
  have hp : Params b 1 A c 0 :=
    ⟨by positivity,one_pos,le_rfl,by norm_num,by omega,hc,hs.directions⟩
  obtain ⟨ρ,hr⟩ := roles_exist hp.hg (show m+m+b ≤ n by unfold b m; omega)
  obtain ⟨L,hL,hcost⟩ := arena_start (fun _ => rfl) hp hb
  obtain ⟨M,X,hM,hX,hpay⟩ := hP ρ (fun l _ => hr l) hp hL
  have hh := many_cells hM hX hb hp.hg (by unfold c; omega) (by omega) he
  have hl : (M.length:ℝ)*c ≤ total M (price b c 0) := by
    have h := tot_mono (L := M) (v := fun _ => (c:ℝ)) (w := price b c 0)
      (fun t _ => by simp [price,charge])
    simpa [total] using h
  simp only [allowance,ite_true] at hcost
  have hu : M.length*c ≤ b*c + 64*q := by exact_mod_cast hl.trans (hpay.trans (add_le_add hcost le_rfl))
  have hi : c*(n*b) ≤ 6528*q := by
    have hx : 102*(b*c) ≤ n*b*c := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hw := Nat.mul_le_mul_right c hh
    nlinarith only [hx,hw,hu]
  have hb' : n ≤ 6000*b := by unfold b m; omega
  have hc' : n ≤ 192*c := by unfold c m; omega
  calc
    _ = n*(n*n) := by ring
    _ ≤ (192*c)*(n*(6000*b)) := Nat.mul_le_mul hc' (Nat.mul_le_mul_left _ hb')
    _ = 1152000*(c*(n*b)) := by ring
    _ ≤ 1152000*(6528*q) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

end CakePrecision
