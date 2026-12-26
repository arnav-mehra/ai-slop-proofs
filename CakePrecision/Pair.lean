import CakePrecision.Rates
import CakePrecision.Termination

/-! A single block with two global agents. No local valuation is queried.
The row (1 + λ, -1) has sum λ. It recovers the auxiliary mass directly:
λr = (1 + λ)f₀ - f₁. The unqueried coordinate can always absorb a split. -/
noncomputable section
namespace CakePrecision
open LeanCubic LeanCubic.LowerBound MeasureTheory Set Tile Real
variable {n q k : ℕ} {ε a θ : ℝ} {L : Board 1 2}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def pairRow (θ : ℝ) : Rows 1 2 :=
  fun _ i => if i = 0 then 1 + scale θ else -1

lemma pair_dot (s : Fin 1) (f : Vec 2) :
    dot (pairRow θ s) f = (1 + scale θ)*f 0 - f 1 := by
  simp [dot,Fin.sum_univ_two,pairRow,sub_eq_add_neg]

lemma pair_directions (θ : ℝ) : Directions (pairRow θ) 1 := by
  intro S j hS
  have hs : 0 ≤ scale θ := by unfold scale; positivity
  by_cases h : (0 : Fin 2) ∈ S
  · have he : S = {0} := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr h) (by simpa using hS) |>.symm
    refine ⟨fun i => if i = 0 then 0 else -1,?_,?_,?_⟩
    · simp [he]
    · intro i; dsimp only; split <;> norm_num
    · intro s; rw [pair_dot]; simp [Subsingleton.elim s j]
  · have hh : 0 < 1 + scale θ := by linarith
    refine ⟨fun i => if i = 0 then (1 + scale θ)⁻¹ else 0,?_,?_,?_⟩
    · intro i hi; simp [show i ≠ 0 from fun e => h (e ▸ hi)]
    · intro i; dsimp only; split
      · rw [abs_of_pos (inv_pos.mpr hh),← one_div,div_le_iff₀ hh]; linarith
      · norm_num
    · intro s; rw [pair_dot]; simp [Subsingleton.elim s j,hh.ne']

lemma pair_cover (hn : 2 ≤ n) : ∃ ρ : Fin n → Role 1 2, Covers False ρ := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 2) ≤ Fintype.card (Fin n) by simpa)
  refine ⟨fun i => .inl (Function.invFun f i),?_⟩
  rintro (i|j) hi
  · exact ⟨f i, congrArg Sum.inl (Function.leftInverse_invFun f.injective i)⟩
  · simp at hi

lemma pair_identity (h : Arena a θ (pairRow θ) 1 L) (v : Tile 1 2 → ℝ) :
    scale θ * total L (fun t => v t * t.r) =
      (1 + scale θ) * vector L v 0 - vector L v 1 := by
  unfold vector
  rw [← tot_mul,← tot_mul,← tot_sub]
  refine tot_congr fun t ht => ?_
  have e := (h.good t ht).cell.projected t.tag
  rw [pair_dot,pair_dot,ite_eq_left rfl] at e
  linarith only [congrArg (fun x : ℝ => x * v t) e]

lemma pair_error (hp : Params ((n:ℝ)/3) θ (pairRow θ) 1 k)
    (h : Arena ((n:ℝ)/3) θ (pairRow θ) 1 L)
    {X : Allocation n} (hx : Terminal L ε X False) (he : 0 < ε) (hn : 2 ≤ n)
    (hd : θ^16 = (n:ℝ)*√n*ε) (hscale : (2:ℝ)^k*(55*θ^16) ≤ scale θ)
    {C : Tile 1 2 → Fin n} (hC : ∀ t ∈ L, ∀ j,
      |colored C j t - portion (X j) t| ≤ boundary (X j) t) (j : Fin n) :
    (2:ℝ)^k * |1/3 - part L (amt ((n:ℝ)/3) C j) 0| ≤ 1 := by
  let v := colored C j
  have hv : total L (fun t => |v t - portion (X j) t|) ≤ 8*ε :=
    (tot_mono fun t ht => hC t ht j).trans (boundary_bound h hx (by decide) (by decide) j)
  have ht := hp.ht
  have hs : 0 < scale θ := by unfold scale; positivity
  have hu : scale θ ≤ 1 := by unfold scale; linarith [pow_le_one₀ ht.le hp.hu (n := 4)]
  have h0 := abs_le.mp (vector_close h hx j v hv 0)
  have h1 := abs_le.mp (vector_close h hx j v hv 1)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht' : 0 < (n:ℝ) := by linarith
  have h2 : |scale θ * (1/n - total L (fun t => v t * t.r))| ≤ 39*ε := by
    rw [mul_sub,pair_identity h,abs_le]
    have h3 := mul_le_mul_of_nonneg_left h0.1 hs.le
    have h4 := mul_le_mul_of_nonneg_left h0.2 hs.le
    have h5 := mul_le_mul_of_nonneg_right hu he.le
    constructor <;> linarith
  have eq : part L (amt ((n:ℝ)/3) C j) 0 = n/3 * total L (fun t => v t * t.r) := by
    rw [← tot_mul]; unfold part
    exact tot_congr fun t _ => ite_eq_left (Subsingleton.elim _ _)
  rw [eq,show (1:ℝ)/3 = (n:ℝ)/3*(1/n) by field_simp,← mul_sub]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_one,← mul_assoc,mul_comm (scale θ),mul_assoc,← abs_of_pos hs,← abs_mul,
    mul_left_comm (scale θ) ((n:ℝ)/3),abs_mul,abs_of_pos (show 0 < (n:ℝ)/3 by positivity)]
  rw [abs_of_pos hs]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hscale
  rw [hd]
  have hv' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ)/3 by positivity)
  have hg := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hn') (show 0 ≤ (n:ℝ)*ε by positivity)
  linarith only [hg,hv',mul_pos ht' he]

/-- At k ≥ 24 the k/2 allowance for the initial remainder still leaves
    nk/24 to be paid, even with just two bundles. -/
theorem pair_lower (hn : 2 ≤ n) (he : 0 < ε) (hk : 24 ≤ k)
    (hprec : (2:ℝ)^(16*k)*((n:ℝ)*√n*ε) ≤ 1) (hP : PlayWith False n ε q) :
    (n:ℝ)*k ≤ 1536*q := by
  have hpos : 0 < n := by omega
  have ht : 0 < parameter n ε := by unfold parameter; positivity
  have hθ : (2:ℝ)^k * parameter n ε ≤ 1 := by
    by_contra! h
    have h16 := one_lt_pow₀ h (by decide : 16 ≠ 0)
    rw [mul_pow,← pow_mul,Nat.mul_comm k 16,param_pow he] at h16
    exact h16.not_ge hprec
  obtain ⟨hu,hk',hs⟩ := precision_scale ht (by omega : 12 ≤ k) hθ
  have hp : Params ((n:ℝ)/3) (parameter n ε) (pairRow (parameter n ε)) 1 k :=
    ⟨by positivity,ht,hu,hk',by decide,by decide,pair_directions _⟩
  obtain ⟨ρ,hr⟩ := pair_cover hn
  obtain ⟨L,hL,hcost⟩ := arena_start (by omega) hp (by decide)
  obtain ⟨M,X,hM,hX,hpay⟩ := hP ρ hr hp hL
  obtain ⟨C,hC⟩ := coloring hM hX
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk24 : (24:ℝ) ≤ k := by exact_mod_cast hk
  have need (j : Fin n) : (7:ℝ)*k/24 ≤ ∑ s, score k (part M (amt ((n:ℝ)/3) C j) s) := by
    rw [Fin.sum_univ_one]
    have cost := pair_error hp hM hX he hn (param_pow he) hs hC j
    let x := part M (amt ((n:ℝ)/3) C j) 0
    linarith only [hk24,cost,third_cost k x,abs_nonneg (1/3-x)]
  have totalNeed := Finset.sum_le_sum (s := Finset.univ) fun j _ => need j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at totalNeed
  have hlow := price_lower (by omega : k ≠ 0) M ((n:ℝ)/3) 1 C
  simp only [allowance,ite_eq_right (by omega : k ≠ 0),Nat.cast_one,one_mul] at hcost hlow
  linarith only [hcost,hpay,hlow,totalNeed,mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

/-- Only the agents named in the transcript can affect its legality. -/
lemma queried_agents {P : RWProtocol n} {V : Profile n} {rs : List ℝ}
    (hr : IsReachableTranscript P V rs) :
    ∃ S : Finset (Fin n), S.card ≤ rs.length ∧
      ∀ W : Profile n, (∀ i ∈ S, W i = V i) → IsReachableTranscript P W rs := by
  induction hr with
  | nil => exact ⟨∅,by simp,fun _ _ => .nil⟩
  | @snoc xs r _ hl ih =>
    obtain ⟨S,hS,keep⟩ := ih
    have step (i : Fin n) (hi : ∀ W : Profile n, W i = V i → LegalReply W (P.step xs) r) :
        ∃ T : Finset (Fin n), T.card ≤ (xs ++ [r]).length ∧
          ∀ W : Profile n, (∀ j ∈ T, W j = V j) → IsReachableTranscript P W (xs ++ [r]) := by
      refine ⟨insert i S,?_,fun W hw => ?_⟩
      · simpa using (Finset.card_insert_le i S).trans (Nat.succ_le_succ hS)
      · exact (keep W (fun j hj => hw j (Finset.mem_insert_of_mem hj))).snoc
          (hi W (hw i (by simp)))
    cases e : P.step xs with
    | done X => rw [e] at hl; exact False.elim hl
    | eval i x y =>
      refine step i (fun W hw => ?_)
      rw [e] at hl ⊢
      simpa only [LegalReply,hw] using hl
    | cut i x t =>
      refine step i (fun W hw => ?_)
      rw [e] at hl ⊢
      simpa only [LegalReply,hw] using hl

/-- On the uniform profile, an unqueried agent could concentrate nearly
    all mass on any positive-length output piece without changing a reply. -/
lemma needs_every_agent {P : RWProtocol n} (he : 0 < ε)
    (hcap : 1/(n:ℝ) + ε < 1) (hP : WorksUnique P q ε) : n ≤ q := by
  let U : Profile n := fun _ => uniformValuation
  have hU : UniqueCuts U := by
    intro i x y z hx hxy hyz hz
    simp only [U,uniformValuation_val_Icc hx hxy (hyz.le.trans hz),
      uniformValuation_val_Icc hx (hxy.trans hyz.le) hz]
    linarith
  obtain ⟨rs,X,_,hr,hq,hX,hf⟩ := (hP U (fun _ => uniformValuation_val_cake) hU).halts .nil
  obtain ⟨S,hS,keep⟩ := queried_agents hr
  suffices h : S = Finset.univ by simpa [h] using hS.trans hq
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hi
  have hex : ∃ j, 0 < volume.real (X j) := by
    by_contra! h
    have hsum := Finset.sum_nonpos (s := Finset.univ) fun j _ => h j
    rw [hf.1.sum_volume_real hf.2.1] at hsum
    norm_num at hsum
  obtain ⟨j,hv⟩ := hex
  have hs := (hf.1.1 j).subset_cake
  obtain ⟨v,hv'⟩ := sum_valuation [()] (fun _ => X j) (fun _ => (volume.real (X j))⁻¹)
    (fun _ _ => ⟨hs,by positivity⟩)
  have hc : v.val Cake = 1 := by
    rw [hv' Cake measurableSet_cake]
    simp [inter_eq_self_of_subset_right hs,hv.ne']
  have hj : v.val (X j) = 1 := by
    rw [hv' _ (hf.1.1 j).measurableSet]
    simp [hv.ne']
  let δ := (1 - (1/(n:ℝ) + ε))/2
  have hd : 0 < δ := by unfold δ; linarith
  have hd' : δ ≤ 1 := by unfold δ; linarith [show 0 ≤ 1/(n:ℝ) by positivity]
  choose F hF using mix_exists hd hd'
  have law : MixLaw F δ := hF
  have hy := law.valid hd hd' (V := fun _ : Fin n => v) (fun _ => hc)
  let W := Function.update U i (F v)
  have hw (u) (hu : u ≠ i) : W u = U u := Function.update_of_ne hu _ _
  have hwi : W i = F v := Function.update_self _ _ _
  have hn : Normal W := by
    intro u
    by_cases h : u = i
    · rw [h,hwi]; exact hy.1 i
    · rw [hw u h]; exact uniformValuation_val_cake
  have hun : UniqueCuts W := by
    intro u x y z
    by_cases h : u = i
    · rw [h,hwi]; exact hy.2 i x y z
    · rw [hw u h]; exact hU u x y z
  have hr' := keep W (fun u hu => hw u (fun e => hi (e ▸ hu)))
  have hb := (abs_le.mp (((hP W hn hun rs hr').2.2 X hX).2.2 i j)).2
  rw [hwi,hF,hj] at hb
  have hpos := mul_nonneg hd.le (uniformValuation.val_nonneg (X j))
  unfold δ at hb hpos
  linarith only [hb,hpos,hcap]

/-- The many-block constant also holds below 3000. At small logarithms
    the linear bound suffices. For large logarithms use the pair game. -/
theorem lower_rate_all {P : RWProtocol n} (hn : 2 ≤ n) (he : 0 < ε)
    (hu : (n:ℝ)*ε ≤ 1) (hhalf : ε < 1/2) (hp : WorksUnique P q ε) :
    (n:ℝ)^3 * difficulty n ε ≤ 2000000000000 * q := by
  by_cases hs : 3000 ≤ n
  · exact lower_rate hs he hu hp
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have ht : 1/(n:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ hn0 (by norm_num : (0:ℝ)<2)]; linarith
  have hq : (n:ℝ) ≤ q := by exact_mod_cast needs_every_agent he (by linarith : 1/(n:ℝ)+ε < 1) hp
  have hsu : (n:ℝ) ≤ 3000 := by exact_mod_cast (show n ≤ 3000 by omega)
  have hs2 : (n:ℝ)^2 ≤ 3000^2 := by gcongr
  let D := (n:ℝ)*√n*ε
  let L := log (1/D)
  have hd : 0 < D := by unfold D; positivity
  have q0 : 0 ≤ (q:ℝ) := by positivity
  have hb : (n:ℝ)^3 ≤ 9000000*q := by
    linarith only [hq,mul_le_mul_of_nonneg_right hs2 hn0.le]
  by_cases hh : L ≤ 384
  · have hl' : difficulty n ε ≤ 385 := by
      change 1 + max 0 L ≤ 385
      linarith only [max_le (by norm_num : (0:ℝ) ≤ 384) hh]
    linarith only [hb,q0,mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ (n:ℝ)^3)]
  let k := ⌊L / 16⌋₊
  have hk : 24 ≤ k := (Nat.le_floor (by push_cast; linarith))
  have hk' : (k:ℝ) ≤ L/16 := Nat.floor_le (by linarith)
  have hprec : (2:ℝ)^(16*k)*((n:ℝ)*√n*(2*ε)) ≤ 1 := by
    rw [show (2:ℝ)^(16*k)*((n:ℝ)*√n*(2*ε)) = (2:ℝ)^(16*k+1)*D by
      unfold D; rw [pow_succ]; ring,← le_div_iff₀ hd,← log_le_log_iff (by positivity) (by positivity),
      log_pow]
    push_cast
    change (16*(k:ℝ)+1)*log 2 ≤ L
    linarith only [hk',hh,log_two_lt_d9,
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hl := pair_lower hn (by positivity : 0 < 2*ε) hk hprec
    (hp.playWith False he (eps_le (by omega : 0 < n) he hu))
  have hcost : (n:ℝ)^3 * k ≤ 13824000000*q := by
    linarith only [hl,mul_le_mul_of_nonneg_right hs2 (show 0 ≤ (n:ℝ)*k by positivity)]
  have nn : 0 ≤ (n:ℝ)^3 := by positivity
  have he' : difficulty n ε ≤ 16*(k:ℝ) + 17 := by
    change 1 + max 0 L ≤ _
    rw [max_eq_right (by linarith : 0 ≤ L)]
    have hfl : L/16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  linarith only [hcost,hb,q0,mul_le_mul_of_nonneg_left he' nn]

theorem high_lower {P : RWProtocol n} (hn : 2 ≤ n) (he : 0 < ε)
    (hu : (n:ℝ)^2*ε ≤ 1) (hP : WorksUnique P q ε) :
    (n:ℝ)^3 * log (1/ε) ≤ 8000000000000 * q := by
  obtain ⟨h1,h2,_⟩ := high_logs hn he hu
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hhalf : ε < 1/2 := by linarith [mul_le_mul_of_nonneg_right h4 he.le]
  have hl := lower_rate_all hn he h1 hhalf hP
  linarith only [hl,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n:ℝ)^3)]

end CakePrecision
