import CakePrecision.Refine

/-! Numerical invariants for a balanced split, and selection of the two
bases by sequential binary rounding. -/
noncomputable section
namespace CakePrecision.Zoom
open LeanCubic LeanCubic.UpperBound TrialToolkit.TK Set MeasureTheory
open Finset
variable {n : ℕ} {ε x y h H : ℝ} {V : Profile n}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {p q N K a b v l r s t d : ℝ}

def Near (N ε s v : ℝ) := |v - s/N| ≤ ε
def Base (ε t d v l : ℝ) := |l - (t-d)*v| ≤ ε/8

structure Ratio (N ε K s t d : ℝ) : Prop where
  pn : 0 < N
  pe : 0 < ε
  lim : N*ε ≤ 1
  pk : 2 ≤ K
  ps : 1 ≤ s
  max : t ≤ 2/3
  eq : t*K = s
  tax : d*K = N*(ε/8)

lemma Ratio.rates (g : Ratio N ε K s t d) : 0 ≤ d ∧ 0 ≤ t-d ∧ t-d ≤ 1 := by
  have hp : 0 < K := by linarith [g.pk]
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_left (show 0 ≤ d*K by
    rw [g.tax]; exact mul_nonneg g.pn.le (by linarith [g.pe])) hp
  have ht : 0 ≤ t-d := nonneg_of_mul_nonneg_left (by
    rw [sub_mul,g.eq,g.tax]; linarith [g.lim,g.ps]) hp
  exact ⟨hd,ht,by linarith [g.max]⟩

lemma Ratio.low (g : Ratio N ε K s t d) (e : Base ε t d v l) (m : K/N ≤ v) :
    s/N ≤ t*v ∧ l ≤ t*v := by
  have hn := g.pn
  have hd := g.rates
  have ht : 0 ≤ t := by linarith [hd.1,hd.2.1]
  have f := mul_le_mul_of_nonneg_left m ht
  have u := mul_le_mul_of_nonneg_left m hd.1
  rw [← mul_div_assoc,g.eq] at f
  rw [← mul_div_assoc,g.tax,mul_div_cancel_left₀ _ hn.ne'] at u
  exact ⟨f,by linarith [(abs_le.mp e).2]⟩

lemma Ratio.floor (g : Ratio N ε K s t d) (e : Base ε t d v l) (m : Near N ε K v) :
    s/N - ε ≤ l ∧ t*v-5*ε/16 ≤ l := by
  have hn := g.pn
  have he := g.pe
  have hd := g.rates
  have ht : 0 ≤ t := by linarith [hd.1,hd.2.1]
  have htax : d ≤ 1/16 := by nlinarith [g.tax,g.pk,hd.1,g.lim]
  obtain ⟨ml,mr⟩ := abs_le.mp m
  have u := mul_le_mul_of_nonneg_left mr hd.1
  rw [mul_sub,← mul_div_assoc,g.tax,mul_div_cancel_left₀ _ hn.ne'] at u
  have f := mul_le_mul_of_nonneg_left ml ht
  rw [mul_sub,← mul_div_assoc,g.eq] at f
  have l1 := (abs_le.mp e).1
  constructor <;> nlinarith [g.max]

lemma Ratio.near (g : Ratio N ε K a p d) (f : Ratio N ε K b q d)
    (sum : p+q = 1) (m : Near N ε K v) (e : Base ε p d v l) (z : Base ε q d v r)
    {u : ℝ} (lo : l ≤ u) (hi : u+r ≤ v) : Near N ε a u := by
  have he := g.pe
  have ht : 0 ≤ p := by linarith [g.rates.1,g.rates.2.1]
  have f1 := mul_le_mul_of_nonneg_left (abs_le.mp m).2 ht
  rw [mul_sub,← mul_div_assoc,g.eq] at f1
  have l1 := (g.floor e m).1
  have r1 := (f.floor z m).2
  rw [show q = 1-p by linarith,sub_mul,one_mul] at r1
  exact abs_le.mpr ⟨by linarith,by nlinarith [g.max]⟩

structure Bins (n : ℕ) where
  left : Tray n
  right : Tray n
  rest : Tray n

structure Bases (V : Profile n) (H ε p q d : ℝ) (L : Tray n) (B : Bins n) : Prop where
  valid : Sound V H ((B.left++B.right)++B.rest)
  cover : area ((B.left++B.right)++B.rest) = area L
  left : ∀ i, Base ε p d (val L i) (val B.left i)
  right : ∀ i, Base ε q d (val L i) (val B.right i)

theorem getBases (L : Tray n) (J : ℕ) (hh : 0 < H) (he : (3/4)^J*H ≤ ε/16)
    (g : Ratio N ε K a p d) (f : Ratio N ε K b q d) (sum : p+q = 1) :
    ∃ P : RWTree n (Bins n), ∀ V, Sound V H L →
      RWTree.Spec V (Bases V H ε p q d L) (2*(J*(2*n*n))) P := by
  have hd := g.rates.1
  have hp : 0 < 1-(p-d) := by linarith [g.max]
  let y := (q-d)/(1-(p-d))
  have yn : 0 ≤ y := div_nonneg f.rates.2.1 hp.le
  have yu : y ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have ye : y*(1-(p-d)) = q-d := div_mul_cancel₀ _ hp.ne'
  obtain ⟨P,hP⟩ := select L J hh g.rates.2.1 g.rates.2.2 he
  choose Q hQ using fun T : Tray n => select T J hh yn yu he
  refine ⟨P.bind fun z => (Q z.2).bind fun w => .pure ⟨z.1,w.1,w.2⟩,fun V G => ?_⟩
  rw [two_mul]
  refine (hP V G).bind ?_
  rintro ⟨A,T⟩ ⟨h1,e1,hA⟩
  dsimp at h1 e1 hA
  obtain ⟨ga,gt,ds⟩ := sound_app.mp h1
  refine (hQ T V gt).bind (q₂ := 0) ?_
  rintro ⟨B,R⟩ ⟨h2,e2,hB⟩
  dsimp at h2 e2 hB
  apply RWTree.Spec.pure
  constructor
  · change Sound V H ((A++B)++R)
    rw [List.append_assoc]
    exact sound_app.mpr ⟨ga,h2,by rw [e2]; exact ds⟩
  · change area ((A++B)++R) = _
    rw [List.append_assoc,area_app,e2,← area_app,e1]
  · exact fun i => (hA i).trans (by linarith [g.pe])
  · intro i
    have v : val A i + val T i = val L i := by rw [← val_app,h1.read,e1,← G.read]
    have e := abs_le.mp (hA i)
    have z := abs_le.mp (hB i)
    have u := mul_le_mul_of_nonneg_left e.1 yn
    have w := mul_le_mul_of_nonneg_left e.2 yn
    have j := mul_le_mul_of_nonneg_right yu g.pe.le
    have eq := congrArg (fun x => x * val L i) ye
    change |val B i - (q-d)*val L i| ≤ ε/8
    rw [abs_le]; constructor <;> linarith [congrArg (fun x => y*x) v]

end CakePrecision.Zoom
