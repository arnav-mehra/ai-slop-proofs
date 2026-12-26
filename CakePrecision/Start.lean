import CakePrecision.Arena
noncomputable section
namespace CakePrecision
open Set Tile
variable {b g c k : ℕ} {a θ : ℝ} {A : Rows b g}

def rate (j : Fin b) : Role b g → ℝ
  | .inl _ => 1
  | .inr w => if w = j then b else 0

structure Strip (a θ : ℝ) (A : Rows b g) (c : ℕ) (x y : ℝ) (L : Board b g) : Prop where
  good : ∀ t ∈ L, OK a θ A c t
  sep : separated L
  sub : ∀ t ∈ L, t.seg ⊆ Ioc x y

lemma Strip.append {x y z : ℝ} {L M : Board b g} (h : Strip a θ A c x y L)
    (h' : Strip a θ A c y z M) (hx : x ≤ y) (hy : y ≤ z) : Strip a θ A c x z (L++M) := by
  refine ⟨fun t ht => (List.mem_append.mp ht).elim (h.good _) (h'.good _),
    List.pairwise_append.mpr ⟨h.sep,h'.sep,fun t ht u hu =>
      (Ioc_disjoint_Ioc_of_le (le_refl y)).mono (h.sub _ ht) (h'.sub _ hu)⟩,?_⟩
  rw [← Ioc_union_Ioc_eq_Ioc hx hy]
  exact fun t ht => (List.mem_append.mp ht).elim (fun e => (h.sub _ e).trans subset_union_left)
    (fun e => (h'.sub _ e).trans subset_union_right)

lemma single_strip (hp : Params a θ A c k) (j : Fin b) {x y : ℝ} (hx : 0 ≤ x)
    (hy : y ≤ 1) (hlt : x < y) (hs : a*(y-x) ≤ 1) :
    ∃ L, Strip a θ A c x y L ∧ (∀ i, total L (load i) = rate j i * (y-x)) ∧
      total L (price a c k) = c * charge k (a*(y-x)) := by
  let t : Tile b g := ⟨x,y,j,fun _ => 1,1,[]⟩
  have ht : OK a θ A c t :=
    ⟨hx,hy,hlt,Cell.start hp.ht hp.hu (mul_pos hp.ha (sub_pos.mpr hlt)) hs hp.zero,
      by simp [t],hp.hc⟩
  refine ⟨[t],⟨by simpa,by simp [separated],by simp [t,seg]⟩,?_,?_⟩
  · intro i; cases i <;> simp [t,load,weightAt,rate,len]
  · simp [price,t,mass,len]

lemma block_strip (hk : k ≠ 0) (hp : Params a θ A c k) (j : Fin b) {x y : ℝ} (hx : 0 ≤ x)
    (hy : y ≤ 1) (hlt : x < y) (d : ℕ) (hs : a*(y-x) ≤ d) :
    ∃ L, Strip a θ A c x y L ∧ (∀ i, total L (load i) = rate j i * (y-x)) ∧
      total L (price a c k) ≤ (c:ℝ)*k/2 := by
  have ha := hp.ha
  induction d generalizing x with
  | zero => have := mul_pos ha (sub_pos.mpr hlt); simp at hs; linarith
  | succ d ih =>
    rcases le_or_gt (a*(y-x)) 1 with h|h
    · obtain ⟨L,hl,hn,hc⟩ := single_strip hp j hx hy hlt h
      exact ⟨L,hl,hn,by rw [hc,charge,ite_eq_right hk]; linarith only [mul_le_mul_of_nonneg_left (score_cap k (a*(y-x))) (Nat.cast_nonneg c : 0 ≤ (c:ℝ))]⟩
    let z := x + 1/a
    have hz : x < z := lt_add_of_pos_right _ (by positivity)
    have e : a*(z-x) = 1 := by unfold z; field_simp; ring
    have hzy : z < y := by apply lt_of_mul_lt_mul_left _ ha.le; linarith
    obtain ⟨L,hl,hn,hc⟩ := single_strip hp j hx (hzy.le.trans hy) hz e.le
    rw [e,charge,ite_eq_right hk,show score k 1 = 0 by simpa using score_int k 1,mul_zero] at hc
    rw [Nat.cast_succ] at hs
    obtain ⟨M,hm,hn',hc'⟩ := ih (hx.trans hz.le) hzy (by linarith)
    refine ⟨L++M,hl.append hm hz.le hzy.le,fun i => ?_,by simpa [hc] using hc'⟩
    rw [tot_app,hn,hn']; ring

def allowance (c k : ℕ) : ℝ := if k = 0 then c else (c:ℝ)*k/2

theorem arena_start (h0 : k = 0 → a = b) (hp : Params a θ A c k) (hb : 0 < b) :
    ∃ L, Arena a θ A c L ∧ total L (price a c k) ≤ (b:ℝ)*allowance c k := by
  have hb' : (0:ℝ) < b := by positivity
  have aux (S : Finset (Fin b)) :
      ∃ L, Strip a θ A c 0 (S.card/b) L ∧
        (∀ i, total L (load i) = ∑ j ∈ S, rate j i * (1/b)) ∧
        total L (price a c k) ≤ (S.card:ℝ)*allowance c k := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],⟨by simp,by simp [separated],by simp⟩,by simp,by simp⟩
    | @insert j S hj ih =>
      obtain ⟨L,hl,hn,hc⟩ := ih
      let x : ℝ := S.card / b
      let y : ℝ := (insert j S).card / b
      have he : y-x = 1/b := by simp [x,y,Finset.card_insert_of_notMem hj]; ring
      have hy : y ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast
        (show (insert j S).card ≤ b by simpa using Finset.card_le_univ (insert j S)))
      have hx : 0 ≤ x := by unfold x; positivity
      have hlt : x < y := sub_pos.mp (he.symm ▸ (show (0:ℝ) < 1/b by positivity))
      obtain ⟨d,hd⟩ := exists_nat_gt (a*(y-x))
      have aux' : ∃ M, Strip a θ A c x y M ∧ (∀ i, total M (load i) = rate j i * (y-x)) ∧
          total M (price a c k) ≤ allowance c k := by
        by_cases heq : k = 0
        · obtain ⟨M,hm,hn',hc'⟩ := single_strip hp j hx hy hlt
            (by rw [h0 heq,he,mul_one_div_cancel hb'.ne'])
          exact ⟨M,hm,hn',by rw [hc']; simp [allowance,charge,heq]⟩
        · simpa [allowance,heq] using block_strip heq hp j hx hy hlt d hd.le
      obtain ⟨M,hm,hn',hc'⟩ := aux'
      refine ⟨L++M,hl.append hm hx hlt.le,fun i => ?_,?_⟩
      · rw [tot_app,hn,hn',he,Finset.sum_insert hj,add_comm]
      · rw [tot_app,Finset.card_insert_of_notMem hj,Nat.cast_succ]
        linarith only [hc,hc']
  obtain ⟨L,h,hn,hc⟩ := aux Finset.univ
  refine ⟨L,⟨h.good,h.sep,fun i => ?_⟩,by simpa using hc⟩
  rw [hn]
  cases i with
  | inl i => simp [rate,hb'.ne']
  | inr j => simp [rate,ite_mul,hb'.ne']

end CakePrecision
