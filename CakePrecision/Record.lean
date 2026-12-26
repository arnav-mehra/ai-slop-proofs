import CakePrecision.Tiles
noncomputable section
namespace CakePrecision
open LeanCubic MeasureTheory Set Tile
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable {b g c k : ℕ} {a θ : ℝ} {A : Rows b g}

structure Params (a θ : ℝ) (A : Rows b g) (c k : ℕ) : Prop where
  ha : 0 < a
  ht : 0 < θ
  hu : θ ≤ 1
  hk : (2:ℝ)^k*θ^63 ≤ 1
  hg : 0 < g
  hc : 0 < c
  zero : ∀ j, dot (A j) (fun _ => 1) = 0
  dirs : Directions A c

lemma bisect {p x y r : ℝ} {j : Fin b} {f : Vec g}
    (hp : Params a θ A c k) (h : Cell θ A j p r f) (S : Finset (Fin g)) (hs : S.card ≤ c)
    (hx : 0 < x) (hy : 0 < y) (he : x+y = p) :
    ∃ u v F G, Cell θ A j x u F ∧ Cell θ A j y v G ∧
      (∀ i, x*F i+y*G i=p*f i) ∧ (∀ i ∈ S, F i=f i ∧ G i=f i) ∧
      score k (x*u) + score k (y*v) ≤ score k (p*r) + 16 := by
  have aux {s t : ℝ} (es : 0 < s) (el : s ≤ t) (eq : s+t=p) :
      ∃ u v F G, Cell θ A j s u F ∧ Cell θ A j t v G ∧
        (∀ i, s*F i+t*G i=p*f i) ∧ (∀ i ∈ S, F i=f i ∧ G i=f i) ∧
        score k (s*u)+score k (t*v) ≤ score k (p*r)+16 := by
    obtain ⟨u,v,F,G,hF,hG,hm,hz,hc,hd⟩ := h.refine hp.hg hp.dirs S hs es (by linarith)
    rw [show p-s=t by linarith] at hG hm hc
    refine ⟨u,v,F,G,hF,hG,hm,hz,?_⟩
    have hi := score_add k (p*r) (-(s*u))
    rw [show p*r + -(s*u)=t*v by linarith] at hi
    linarith only [hi,hd k hp.hk,score_neg_le k (s*u)]
  rcases le_total x y with hl|hl
  · exact aux hx hl he
  obtain ⟨u,v,F,G,hF,hG,hm,hz,hc⟩ := aux hy hl (by linarith)
  exact ⟨v,u,G,F,hG,hF,fun i => by rw [add_comm,hm],fun i hi => (hz i hi).symm,
    by rw [add_comm]; exact hc⟩

def separated (L : List (Tile b g)) := L.Pairwise (fun s t => Disjoint s.seg t.seg)
def Knows (L : List (Tile b g)) (i : Fin g ⊕ Fin b) (x : ℝ) :=
  ∀ t ∈ L, t.knows i x
def load (i : Fin g ⊕ Fin b) (t : Tile b g) := t.weightAt i * t.len

/-- A local replacement includes the current endpoint in all future observations. -/
structure Update (a θ : ℝ) (A : Rows b g) (c k : ℕ) (t : Tile b g)
    (i : Fin g) (x : ℝ) (L : List (Tile b g)) : Prop where
  valid : ∀ s ∈ L, OK a θ A c s
  sep : separated L
  sub : ∀ s ∈ L, s.seg ⊆ t.seg
  norm : ∀ l, total L (load l) = load l t
  cost : total L (price a c k) ≤ price a c k t + 32
  keep : ∀ l y, t.knows l y ∨ (l = .inl i ∧ y = x) →
    Knows L l y ∧ total L (reading l y) = reading l y t
  active : ∀ y, total L (reading (.inl i) y) = reading (.inl i) y t

lemma read_split {t u v : Tile b g} {l : Fin g ⊕ Fin b}
    (he : u.seg ∪ v.seg = t.seg) (hd : Disjoint u.seg v.seg)
    (hw : u.weightAt l = t.weightAt l ∧ v.weightAt l = t.weightAt l) (y : ℝ) :
    reading l y u + reading l y v = reading l y t := by
  unfold reading
  rw [hw.1,hw.2,← mul_add,← he,inter_union_distrib_left,
    measureReal_union (hd.mono inter_subset_right inter_subset_right)
      (measurableSet_Iic.inter measurableSet_Ioc)
      (measure_ne_top_of_subset inter_subset_right (by simp [Tile.seg]))
      (measure_ne_top_of_subset inter_subset_right (by simp [Tile.seg]))]

lemma read_out {t : Tile b g} (l : Fin g ⊕ Fin b) (y : ℝ) (h : t.lo < t.hi) :
    (y ≤ t.lo → reading l y t = 0) ∧ (t.hi ≤ y → reading l y t = load l t) := by
  constructor
  · intro hy
    have e : Iic y ∩ t.seg = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz =>
      hz.2.1.not_ge (hz.1.trans hy)
    simp [reading,e]
  · intro hy
    have e : t.seg ⊆ Iic y := fun _ hz => hz.2.trans hy
    rw [reading,inter_eq_self_of_subset_right e,Tile.seg,Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr h.le)]
    rfl

lemma update_exists (hp : Params a θ A c k) {t : Tile b g} (h : OK a θ A c t)
    (i : Fin g) {x : ℝ} (hx : t.inside x) :
    ∃ L, Update a θ A c k t i x L := by
  let R : Book g := (x,i)::t.recs
  have hr : ∀ z ∈ R, t.inside z.1 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact h.records _ hz
  have hold (l : Fin g ⊕ Fin b) (y : ℝ) (hl : t.knows l y ∨ (l = .inl i ∧ y = x))
      (j : Fin g) (hj : l = .inl j) (hy : t.inside y) : (y,j) ∈ R := by
    rcases hl with hh | ⟨rfl,rfl⟩
    · exact List.mem_cons_of_mem _ (hh _ hj hy)
    · cases hj; simp [R]
  have hrn : R.length = t.recs.length+1 := rfl
  have hi := h.small
  have cr : (((2*R.length-c : ℕ):ℝ)) ≤ ((2*t.recs.length-c : ℕ):ℝ)+2 := by
    exact_mod_cast (show 2*R.length-c ≤ 2*t.recs.length-c+2 by omega)
  by_cases hs : R.length < c
  · let u := {t with recs := R}
    refine ⟨[u],⟨?_,by simp [separated],?_,?_,?_,?_,?_⟩⟩
    · simpa using (show OK a θ A c u from ⟨h.lo0,h.hi1,h.lt,h.cell,hr,hs⟩)
    · simp [u,Tile.seg]
    · simp [u,load,weightAt,len]
    · simp only [tot_cons,tot_nil,price,mass,u,len]; linarith only [cr]
    · intro l y hl
      exact ⟨by simpa [Knows] using (show u.knows l y from hold l y hl),by simp [u,reading,weightAt,Tile.seg]⟩
    · simp [u,reading,weightAt,Tile.seg]
  have hc : R.length = c := by omega
  obtain ⟨⟨d,j⟩,hd,hl,hr'⟩ := median R (by omega)
  have hh : t.lo < d ∧ d < t.hi := hr _ hd
  let S := (R.map Prod.snd).toFinset
  have H : S.card ≤ c := (List.toFinset_card_le _).trans (by simp [hc])
  have ha := hp.ha
  obtain ⟨r,s,F,G,hF,hG,hm,hz,hcost⟩ := bisect hp h.cell S H
    (mul_pos ha (sub_pos.mpr hh.1)) (mul_pos ha (sub_pos.mpr hh.2)) (by unfold len; ring)
  let u : Tile b g := ⟨t.lo,d,t.tag,F,r,R.filter fun z => decide (z.1 < d)⟩
  let v : Tile b g := ⟨d,t.hi,t.tag,G,s,R.filter fun z => decide (d < z.1)⟩
  change 2*u.recs.length ≤ R.length at hl
  change 2*v.recs.length ≤ R.length at hr'
  have hu : OK a θ A c u := by
    refine ⟨h.lo0,hh.2.le.trans h.hi1,hh.1,hF,?_,by omega⟩
    intro z hz
    simp only [u,List.mem_filter,decide_eq_true_eq] at hz
    exact ⟨(hr _ hz.1).1,hz.2⟩
  have hv : OK a θ A c v := by
    refine ⟨h.lo0.trans hh.1.le,h.hi1,hh.2,hG,?_,by omega⟩
    intro z hz
    simp only [v,List.mem_filter,decide_eq_true_eq] at hz
    exact ⟨hz.2,(hr _ hz.1).2⟩
  have hdj : Disjoint u.seg v.seg := Ioc_disjoint_Ioc_of_le (le_refl d)
  have he : u.seg ∪ v.seg = t.seg := Ioc_union_Ioc_eq_Ioc hh.1.le hh.2.le
  have hw (l : Fin g ⊕ Fin b) : load l u + load l v = load l t := by
    cases l with
    | inl w =>
      apply mul_left_cancel₀ ha.ne'
      simp only [load,weightAt,len,u,v]
      unfold len at hm
      linarith only [hm w]
    | inr w =>
      simp only [load,weightAt,len,u,v]
      ring
  have hpz (w : Fin g) (hw : w ∈ S) (y : ℝ) :=
    read_split (l := .inl w) he hdj (hz w hw) y
  refine ⟨[u,v],⟨by simp [hu,hv],by simp [separated,hdj],?_,?_,?_,?_,?_⟩⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro z (rfl|rfl) <;> rw [← he]
    · exact subset_union_left
    · exact subset_union_right
  · intro l; simpa using hw l
  · have ez : (2*u.recs.length-c : ℕ) = 0 := by omega
    have ez' : (2*v.recs.length-c : ℕ) = 0 := by omega
    have ec : (2*R.length-c : ℕ) = c := by omega
    rw [ec] at cr
    change score k (u.mass a) + score k (v.mass a) ≤ score k (t.mass a) + 16 at hcost
    have hsum : charge k (u.mass a) + charge k (v.mass a) ≤ charge k (t.mass a) + 16 := by
      by_cases e : k = 0
      · norm_num [charge,e]
      simpa [charge,e] using hcost
    simp only [tot_cons,tot_nil,price,ez,ez',Nat.cast_zero]
    linarith only [cr,mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg c : 0 ≤ (c:ℝ))]
  · intro l y hy
    constructor
    · intro z hz w hw' hz'
      simp at hz
      rcases hz with rfl|rfl
      · exact List.mem_filter.mpr ⟨hold l y hy w hw' ⟨hz'.1,hz'.2.trans hh.2⟩,decide_eq_true hz'.2⟩
      · exact List.mem_filter.mpr ⟨hold l y hy w hw' ⟨hh.1.trans hz'.1,hz'.2⟩,decide_eq_true hz'.1⟩
    · simp only [tot_cons,tot_nil,add_zero]
      by_cases hin : t.inside y
      · cases l with
        | inr w => exact read_split he hdj ⟨rfl,rfl⟩ y
        | inl w => exact hpz w (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hold _ _ hy w rfl hin,rfl⟩)) y
      unfold inside at hin
      rcases le_total y t.lo with le|le
      · rw [(read_out l y hu.lt).1 le,(read_out l y hv.lt).1 (le.trans hh.1.le),
          (read_out l y h.lt).1 le,add_zero]
      by_cases eq : y = t.lo
      · rw [(read_out l y hu.lt).1 eq.le,(read_out l y hv.lt).1 (eq.le.trans hh.1.le),
          (read_out l y h.lt).1 eq.le,add_zero]
      have le' : t.hi ≤ y := le_of_not_gt (fun e => hin ⟨lt_of_le_of_ne le (Ne.symm eq),e⟩)
      rw [(read_out l y hu.lt).2 (hh.2.le.trans le'),(read_out l y hv.lt).2 le',
        (read_out l y h.lt).2 le',hw]
  · intro y
    simp only [tot_cons,tot_nil,add_zero]
    exact hpz i (by simp [S,R]) y

end CakePrecision
