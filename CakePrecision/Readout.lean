import CakePrecision.Geometry
noncomputable section
namespace CakePrecision
open LeanCubic MeasureTheory Set Tile Finset
variable {b g c k n : ℕ} {a θ ε : ℝ} {A : Rows b g} {L : Board b g} {X : Fin n → Set ℝ}
set_option maxHeartbeats 800000
def part (L : Board b g) (v : Tile b g → ℝ) (s : Fin b) :=
  total L fun t => if s = t.tag then v t else 0
def vector (L : Board b g) (v : Tile b g → ℝ) : Vec g :=
  fun i => total L fun t => t.f i * v t

lemma part_error (L : Board b g) (v w : Tile b g → ℝ) :
    (∑ s, |part L v s - part L w s|) ≤ total L fun t => |v t - w t| := by
  calc
    _ ≤ ∑ s, total L fun t => if s = t.tag then |v t - w t| else 0 := by
      refine sum_le_sum fun s _ => ?_
      unfold part
      rw [← tot_sub]
      refine (tot_abs _ _).trans (tot_mono fun t _ => ?_)
      split <;> simp
    _ = _ := by rw [tot_sum]; simp

lemma length_close (h : Arena a θ A c L) (hx : Terminal L ε X)
    (hb : 0 < b) (j : Fin n) (v : Tile b g → ℝ)
    (hv : total L (fun t => |v t - portion (X j) t|) ≤ 8*ε) :
    (∑ s, |1/((n:ℝ)*b) - part L v s|) ≤ 9*ε := by
  have hb' : (0:ℝ) < b := by positivity
  have H (s : Fin b) : |1/((n:ℝ)*b) - part L (portion (X j)) s| ≤ ε/b := by
    obtain ⟨w,hw,he⟩ := h.standard (.inr s)
    have hh := hx.2.2 _ (.inr trivial) _ hw j
    rw [he _ (hx.1.1 j).measurableSet] at hh
    have e : total L (ordinary (.inr s) (X j)) = b * part L (portion (X j)) s := by
      unfold part
      rw [← tot_mul]
      refine tot_congr fun t _ => ?_
      simp [ordinary,weightAt,portion,ite_mul,mul_ite]
    rw [e] at hh
    rw [le_div_iff₀ hb',← abs_of_pos hb',← abs_mul,abs_of_pos hb',sub_mul,
      show 1/((n:ℝ)*b)*b = 1/(n:ℝ) by rw [← div_div,div_mul_cancel₀ _ hb'.ne'],
      mul_comm,abs_sub_comm]
    exact hh
  have he := sum_le_sum (s := univ) fun s _ => H s
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hb'.ne'] at he
  have he' := (part_error L v (portion (X j))).trans hv
  have hh := sum_le_sum (s := univ) fun s _ =>
    abs_sub_le (1/((n:ℝ)*b)) (part L (portion (X j)) s) (part L v s)
  rw [sum_add_distrib] at hh
  simp_rw [abs_sub_comm (part L (portion (X j)) _) (part L v _)] at hh
  linarith only [hh,he,he']

lemma vector_close {locals : Prop} (h : Arena a θ A c L) (hx : Terminal L ε X locals)
    (j : Fin n) (v : Tile b g → ℝ)
    (hv : total L (fun t => |v t - portion (X j) t|) ≤ 8*ε) (i : Fin g) :
    |vector L v i - 1/n| ≤ 13*ε := by
  obtain ⟨w,hw,he⟩ := h.standard (.inl i)
  have hh := hx.2.2 (.inl i) (.inl rfl) _ hw j
  have hi : |vector L v i - w.val (X j)| ≤ 3/2 * total L (fun t => |v t - portion (X j) t|) := by
    rw [he _ (hx.1.1 j).measurableSet,vector,← tot_sub,← tot_mul]
    refine (tot_abs _ _).trans (tot_mono fun t ht => ?_)
    have hf := (h.good t ht).bounds i
    simp only [ordinary,weightAt,portion,← mul_sub,abs_mul,abs_of_nonneg (by linarith : 0 ≤ t.f i)]
    exact mul_le_mul_of_nonneg_right hf.2 (abs_nonneg _)
  linarith only [abs_sub_le (vector L v i) (w.val (X j)) (1/(n:ℝ)),hi,hh,hv]

lemma projected_close (hz : ∀ s, dot (A s) (fun _ => 1) = 0) (hs : Support A c)
    (h : Arena a θ A c L) (hx : Terminal L ε X) (he : 0 < ε)
    (j : Fin n) (v : Tile b g → ℝ)
    (hv : total L (fun t => |v t - portion (X j) t|) ≤ 8*ε) :
    (∑ s, |dot (A s) (vector L v)|) ≤ 156 * Real.sqrt b * ε := by
  let w : Vec g := fun i => vector L v i - 1/n
  have hh := hs.project w (by positivity : (0:ℝ) ≤ 13*ε) (vector_close h hx j v hv)
  have eq (s : Fin b) : dot (A s) w = dot (A s) (vector L v) := by
    have hz := hz s
    simp only [dot,mul_one] at hz
    simp only [dot,w,mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
  simp_rw [eq] at hh
  linarith only [hh]

lemma hidden (hz : ∀ s, dot (A s) (fun _ => 1) = 0) (h : Arena a θ A c L) (v : Tile b g → ℝ) (s : Fin b) :
    dot (A s) (vector L v) = scale θ * (part L (fun t => v t * t.r) s - part L v s) := by
  unfold dot vector part
  simp_rw [← tot_mul,tot_sum,← tot_sub,← tot_mul]
  refine tot_congr fun t ht => ?_
  have e := (h.good t ht).cell.projected s
  simp_rw [← mul_assoc,← sum_mul]
  rw [hz,zero_add] at e
  unfold dot at e
  rw [e]
  split <;> ring

def amt (a : ℝ) (C : Tile b g → Fin n) (j : Fin n) (t : Tile b g) :=
  a * (colored C j t * t.r)

lemma label_error (hz : ∀ s, dot (A s) (fun _ => 1) = 0) (hp : Params a θ A c k) (hs : Support A c)
    (h : Arena a θ A c L) (hx : Terminal L ε X) (he : 0 < ε)
    (hn : 0 < n) (hb : 0 < b) (hc : 2*c ≤ g) (hnorm : a = (n:ℝ)*b/3)
    {C : Tile b g → Fin n} (hC : ∀ t ∈ L, ∀ j, |colored C j t - portion (X j) t| ≤ boundary (X j) t)
    (j : Fin n) :
    scale θ * (∑ s, |1/3 - part L (amt a C j) s|) ≤ a*(9*ε + 156 * Real.sqrt b * ε) := by
  let v := colored C j
  have hv : total L (fun t => |v t - portion (X j) t|) ≤ 8*ε :=
    (tot_mono fun t ht => hC t ht j).trans (boundary_bound h hx hp.hg hc j)
  have ht := hp.ht
  have hscale : 0 < scale θ := by unfold scale; positivity
  have hs1 : scale θ ≤ 1 := by unfold scale; linarith [pow_le_one₀ ht.le hp.hu (n := 4)]
  have ha := hp.ha
  have h1 := length_close h hx hb j v hv
  have h2 := projected_close hz hs h hx he j v hv
  have aux (s : Fin b) :
      scale θ * |1/3 - part L (amt a C j) s| ≤
        a * (|1/((n:ℝ)*b) - part L v s| + |dot (A s) (vector L v)|) := by
    have eq : part L (amt a C j) s = a * part L (fun t => v t*t.r) s := by
      unfold part
      rw [← tot_mul]
      refine tot_congr fun t _ => ?_
      unfold amt v; split <;> simp
    have e : scale θ * (1/3 - part L (amt a C j) s) =
        a * (scale θ * (1/((n:ℝ)*b) - part L v s) - dot (A s) (vector L v)) := by
      rw [eq,hidden hz h,hnorm]
      field_simp
      ring
    rw [← abs_of_pos hscale,← abs_mul,e,abs_mul,abs_of_pos ha]
    apply mul_le_mul_of_nonneg_left _ ha.le
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_pos hscale]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1
  rw [mul_sum]
  apply (sum_le_sum fun s _ => aux s).trans
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha.le

end CakePrecision
