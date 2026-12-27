import CakePrecision.Fronts
import CakePrecision.Shares

/-! A balanced group split. Both bases are valued by all original agents.
Only members of the group make marks. -/
noncomputable section
namespace CakePrecision.Zoom
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory
open Finset
variable {n : ℕ} {ε x y h H : ℝ} {V : Profile n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {S : Finset (Fin n)} {L : Tray n} {p q d : ℝ} {k : ℕ} {B : Bins n}
structure Group (V : Profile n) (H ε : ℝ) (S : Finset (Fin n)) (L : Tray n) : Prop where
  sound : Sound V H L
  near : ∀ i, Near n ε S.card (val L i)
  own : ∀ i ∈ S, S.card/(n:ℝ) ≤ val L i

structure Children (V : Profile n) (H ε : ℝ) (S : Finset (Fin n)) (L : Tray n)
    (k : ℕ) (z : Pairing n) : Prop where
  groups : Groups S k z
  left : Group V H ε z.l z.a
  right : Group V H ε z.r z.b
  sep : Disjoint (area z.a) (area z.b)
  cover : area z.a ∪ area z.b = area L

lemma Groups.other {z : Pairing n} (g : Groups S k z) : z.r.card = S.card-k := by
  have e := Finset.card_union_of_disjoint g.sep
  rw [g.cover,g.size] at e
  omega

lemma Bases.mass (b : Bases V H ε p q d L B) (g : Sound V H L) (i) :
    val B.left i + val B.right i + val B.rest i = val L i := by
  rw [← val_app,← val_app,b.valid.read,b.cover,← g.read]

def target (L : Tray n) (B : Bins n) (p : ℝ) (i) := p*val L i - val B.left i
def attach (B : Bins n) (z : Pairing n) : Pairing n :=
  ⟨z.l,z.r,B.left++z.a,B.right++z.b⟩

lemma combine (G : Group V H ε S L) (b : Bases V H ε p q d L B)
    (rl : Ratio n ε S.card k p d) (rr : Ratio n ε S.card (S.card-k : ℕ) q d)
    (sum : p+q = 1) (z : Pairing n) (f : Groups S k z)
    (gz : Sound V H (z.a++z.b)) (e : area (z.a++z.b) = area B.rest)
    (lo : ∀ i ∈ z.l, target L B p i ≤ val z.a i)
    (hi : ∀ i ∈ z.r, val z.a i ≤ target L B p i) :
    Children V H ε S L k (attach B z) := by
  obtain ⟨gab,_,ds⟩ := sound_app.mp b.valid
  have gs := (sound_app.mpr ⟨gab,gz,by rw [e]; exact ds⟩).perm
    (shuffle B.left B.right z.a z.b).symm
  obtain ⟨gl,gr,sep⟩ := sound_app.mp gs
  have cov : area ((B.left++z.a)++(B.right++z.b)) = area L := by
    rw [area_perm (shuffle B.left B.right z.a z.b),area_app,e,← area_app,b.cover]
  have mass (i) : val (B.left++z.a) i + val (B.right++z.b) i = val L i := by
    rw [← val_app,gs.read,cov,← G.sound.read]
  have s (i) : p*val L i + q*val L i = val L i := by rw [← add_mul,sum,one_mul]
  refine ⟨⟨f.cover,f.sep,f.size⟩,⟨gl,?_,?_⟩,⟨gr,?_,?_⟩,sep,by rw [area_app] at cov; exact cov⟩
  · intro i
    change Near n ε z.l.card (val (B.left++z.a) i)
    rw [f.size]
    apply rl.near rr sum (G.near i) (b.left i) (b.right i)
    · rw [val_app]; exact le_add_of_nonneg_right ((sound_app.mp gz).1.nn _)
    · have m := mass i
      rw [val_app B.right] at m
      linarith [(sound_app.mp gz).2.1.nn i]
  · intro i hi'
    change (z.l.card:ℝ)/n ≤ val (B.left++z.a) i
    rw [f.size,val_app]
    have own := G.own i (f.cover ▸ Finset.mem_union_left z.r hi')
    exact (rl.low (b.left i) own).1.trans (by
      have h := lo i hi'; unfold target at h; linarith)
  · intro i
    change Near n ε z.r.card (val (B.right++z.b) i)
    rw [f.other]
    apply rr.near rl (by rw [add_comm,sum]) (G.near i) (b.right i) (b.left i)
    · rw [val_app]; exact le_add_of_nonneg_right ((sound_app.mp gz).2.1.nn _)
    · have m := mass i
      rw [val_app B.left] at m
      linarith [(sound_app.mp gz).1.nn i]
  · intro i hi'
    change (z.r.card:ℝ)/n ≤ val (B.right++z.b) i
    rw [f.other]
    have own := G.own i (f.cover ▸ Finset.mem_union_right z.l hi')
    apply (rr.low (b.right i) own).1.trans
    have h := hi i hi'
    unfold target at h
    have m := mass i
    rw [val_app B.left] at m
    linarith [s i]

def cost (n J : ℕ) := 2*(J*(2*n*n))+2*n

theorem divide (S : Finset (Fin n)) (L : Tray n) (hs : 2 ≤ S.card) (J : ℕ)
    (hn : 0 < n) (he : 0 < ε) (hu : (n:ℝ)*ε ≤ 1) (hh : 0 < H)
    (lim : (3/4)^J*H ≤ ε/16) :
    ∃ P : RWTree n (Pairing n), ∀ V, Group V H ε S L →
      RWTree.Spec V (Children V H ε S L (S.card/2)) (cost n J) P := by
  let a := S.card/2
  let b := S.card-a
  have poss : 0 < a ∧ 0 < b ∧ a ≤ S.card ∧ a+b = S.card ∧
      3*a ≤ 2*S.card ∧ 3*b ≤ 2*S.card := by unfold a b; unfold a; omega
  let K := (S.card:ℝ)
  let p := (a:ℝ)/K
  let q := (b:ℝ)/K
  let d := (n:ℝ)*(ε/8)/K
  have hK : (2:ℝ) ≤ K := by unfold K; exact_mod_cast hs
  have pos : 0 < K := by linarith
  obtain ⟨ha,hb,hle,hadd,h3,h4⟩ := poss
  have ratio (s : ℕ) (hs' : 0 < s) (h3' : 3*s ≤ 2*S.card) : Ratio n ε K s (s/K) d := by
    refine ⟨by positivity,he,hu,hK,by exact_mod_cast hs',?_,div_mul_cancel₀ _ pos.ne',
      div_mul_cancel₀ _ pos.ne'⟩
    have eq : 3*(s:ℝ) ≤ 2*K := by unfold K; exact_mod_cast h3'
    rw [div_le_iff₀ pos]; linarith
  have rl := ratio a ha h3
  have rr := ratio b hb h4
  have sum : p+q = 1 := by
    unfold p q; rw [← add_div,← Nat.cast_add,hadd]; exact div_self pos.ne'
  obtain ⟨P,hP⟩ := getBases L J hh lim rl rr sum
  choose Q hQ using fun B : Bins n => apportion S a ha hle B.rest H (target L B p)
  refine ⟨P.bind fun B => (Q B).bind fun z => .pure (attach B z),fun V G => ?_⟩
  refine (hP V G.sound).bind ?_
  intro B bb
  have t (i) (hi : i ∈ S) : 0 ≤ target L B p i ∧ target L B p i ≤ val B.rest i := by
    have h1 := (rl.low (bb.left i) (G.own i hi)).2
    have h2 := (rr.low (bb.right i) (G.own i hi)).2
    have e : p*val L i + q*val L i = val L i := by rw [← add_mul,sum,one_mul]
    change val B.left i ≤ p*val L i at h1
    change val B.right i ≤ q*val L i at h2
    unfold target
    exact ⟨sub_nonneg.mpr h1,by linarith [bb.mass G.sound i]⟩
  refine (hQ B V (sound_app.mp bb.valid).2.1 t).bind (q₂ := 0) ?_
  rintro z ⟨f,gz,e,lo,hi⟩
  exact .pure (combine G bb rl rr sum z f gz e lo hi)

end CakePrecision.Zoom
