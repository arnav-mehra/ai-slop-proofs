// Standalone source. Compile with Typst 0.15 or later using its bundled fonts.
#set document(title: "The query complexity of high-precision cake cutting",
              description: "A research note on approximate perfection with and without exact proportionality.")
#let ink = rgb("#162337")
#let accent = rgb("#00635e")
#let muted = rgb("#4c5e72")
#let faint = rgb("#ebf4f2")
#let hair = rgb("#b3c8c8")
#let repo = "https://github.com/arnav-mehra/ai-slop-proofs"
#let sha = "515fa92d814e13e6ff0a956ce472a2ebe085c503"
#let base = repo + "/blob/" + sha + "/"
#let lean(file, body) = link(base + "CakePrecision/" + file + ".lean", body)
#let mp = "https://proceedings.neurips.cc/paper_files/paper/2025/file/4e275ba8056d85a088ecf26403142b1b-Paper-Conference.pdf"
#let az = "https://arxiv.org/pdf/2611.30002"
#let ef = "https://hexagonmath.org/2612.00180v3"
#let bn = "https://arxiv.org/pdf/1705.02946"
#let pw = "https://procaccia.info/wp-content/uploads/2020/03/equitable.pdf"
#let ag = "https://doi.org/10.4230/LIPIcs.ICALP.2021.14"
#let small(body) = text(font:"Libertinus Serif",size:9.6pt,fill:muted,body)
#let tag(body) = text(font:"Libertinus Serif",size:9.6pt,weight:"bold",tracking:0.08em,fill:accent,body)
#let rule = line(length:100%,stroke:0.55pt+hair)
#set page(paper:"us-letter",margin:(top:59pt,bottom:58pt,left:57pt,right:57pt),
  header:context [
    #set par(leading:3pt)
    #tag[FAIR DIVISION] #h(7pt) #small[Research note] #h(1fr) #small[26 December 2026]
    #v(3pt)
    #rule
  ],
  footer:context [
    #rule
    #v(2pt)
    #small[#link(repo + "/tree/" + sha)[Lean 4 formalization] #h(5pt) · #h(5pt) #link(base+"AUDIT.md")[Specification audit] #h(1fr) #counter(page).display() #h(2pt) / #h(2pt) #counter(page).final().first()]
  ])
#set text(font:"Libertinus Serif",size:11.45pt,fill:ink,lang:"en")
#set par(leading:0.55em,spacing:0.96em,justify:true)
#show link: set text(fill:accent)
#show math.equation.where(block:true): set block(above:0.72em,below:0.72em)
#show math.equation.where(block:false): it => box(it)
#show heading: it => {
  let main = it.level == 1
  block(above:if main {0pt} else {13pt},below:if main {13pt} else {7.5pt},sticky:true)[
    #set par(justify:false)
    #text(size:if main {21pt} else {14.3pt},weight:"bold",
          hyphenate:false,fill:if main {ink} else {accent},
          tracking:if main {-0.02em} else {0pt},it.body)
  ]
}
#let panel(body) = block(width:100%,inset:(x:12pt,y:9pt),fill:faint,stroke:(left:1.8pt+accent),above:11pt,below:11pt,body)
#let perf = $Q_"perf"$
#let prop = $Q_("prop"+"perf")$
#let dist = math.op("dist")
#let one = $bold(1)$
#let bm = "https://ijcai.org/proceedings/2015/0074.pdf#page=6"
#let moment = "https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop/blob/480925fa8f2acbafdc7b56118721337415340ef8/cubic_cake_cutting/lean/LeanCubic/UpperBound/MomentRounding.lean"

= The query complexity of high-precision cake cutting

*Abstract.* For every $n>=2$ and $0 < epsilon <= n^(-2)$, making every agent value every share within $epsilon$ of $1\/n$ takes $Theta(n^3 log(1\/epsilon))$ queries. Exact proportionality adds no asymptotic cost. At $epsilon=1\/n^2$ this takes $Theta(log n)$ times as many queries as #link(ef)[exact envy-freeness], which requires $Theta(n^3)$.

== 1. Model and result
Each agent $i$ has a normalized nonatomic measure $V_i$ on $[0,1]$. A deterministic Robertson–Webb protocol asks one agent to value an interval or to mark an endpoint giving a feasible target value from a specified start. We count worst-case queries. Computation is free. The output is a complete partition $X_1, dots, X_n$ into finite unions of intervals with unrestricted endpoints.

For *$epsilon$-perfection*, we require $abs(V_i (X_j) - 1\/n) <= epsilon$ for every $i,j$. Call the minimum query budget $perf$. For $prop$, we also require *exact proportionality*, $V_i (X_i) >= 1\/n$ for every $i$.

#panel[
  *Theorem.* For $n >= 2$ and $0 < epsilon <= n^(-2)$, uniformly in both parameters,
  $ (n^3 log(1\/epsilon))/(8 dot 10^12) <= perf (n,epsilon) <= prop (n,epsilon) <= 180 n^3 log(1\/epsilon). $
  The #link(base+"Audit.lean#L365")[lower bound] holds even for strictly positive piecewise-constant densities and leftmost cuts. The upper bound allows any valid cut reply.
]

For $n>=2$ and $0 < epsilon <= 1\/n$ with $epsilon < 1\/2$, the #lean("Results")[general bounds] are
$ Omega(n^3 (1+ log_+ (1/(n^(3\/2) epsilon)))) <= perf <= prop <= O(n^3 log(n\/epsilon)), $
where $log$ is natural and $log_+ x = max(0,log x)$. At $n=2$, $epsilon=1\/2$, every partition is $epsilon$-perfect. At $epsilon=1\/n$ the gap grows as $log n$.

== 2. Prior work and the matching lower bound
#block(above:8pt,below:8pt)[
  #set text(size:10.9pt)
  #set par(justify:false)
  #show math.equation.where(block:true): set block(above:0pt,below:0pt)
  #table(
    columns:(.94fr,1.52fr,1.32fr,.8fr),align:(left+horizon,left+horizon,center+horizon,center+horizon),inset:(x:5pt,y:5pt),
    stroke:(x:none,y:0.45pt+hair),
    fill:(x,y)=>if y==0 {rgb("#eff4f5")},
    table.header([*Guarantee*],[*Source*],[*Query upper bound*],[*At $epsilon = 1\/n^2$*]),
    [$epsilon$-perfection],[#link(bm)[Brânzei–Miltersen (2015)]],[$O(n^3\/epsilon)$],[$O(n^5)$],
    [Both],[#link(mp+"#page=8")[Mehra–Psomas (2025, Thm. 2)]],
    [#text(size:11.6pt)[$ O(frac(n^5, epsilon) dot frac(ln(1\/epsilon), ln(n))) $]],[$O(n^7)$],
    [Both],[#link(az+"#page=25")[Aziz (2026)] + #link(mp+"#page=7")[Mehra–Psomas]],[$O(n^3 log(n\/epsilon))$],[$O(n^3 log n)$],
  )
]
#small[“Both” includes exact proportionality. The first count follows #link(bn+"#page=6")[Brânzei–Nisan, Cor. 1]. The last row combines two results.]

*Combining earlier results.* #link(az+"#page=25")[Aziz’s Lemma 10] gives $n$ shares worth at most $1\/n$ each to every agent, with residue worth at most $epsilon$ to each. Each agent’s deficits sum to their value of the residue. The #link(mp+"#page=7")[Mehra–Psomas rule] uses it to ensure proportionality while preserving $epsilon$-perfection.

*Earlier lower bounds.* Write $L=log(1\/epsilon)$. Own-share values differ by at most $2epsilon$ under $epsilon$-perfection, so #link(pw+"#page=4")[Procaccia and Wang (2017)] give $Omega(L\/(log L))$ queries via equitability. The #link(bn+"#page=4")[$Omega(L)$ two-agent bound] assumes two cuts. For $n>=3$ and $epsilon <= 1\/(2n)$, proportionality plus $epsilon$-perfection implies HCR-2. Each agent values their share together with any other at least $1\/(n-1)$. Thus #link(mp+"#page=21")[Mehra and Psomas, Thm. 6] give $Omega(n^2)$ queries.

*Contribution.* Our #lean("Lower")[lower bound] combines $Theta(n^2)$ targets, $Theta(L)$ binary scales per target and $Omega(n)$ queries per unit of progress on average. Even #lean("Pair")[two agents] require $Omega(L)$ queries with unrestricted cuts.

#v(1fr)
#small[AI-assisted draft. The linked Lean files contain the complete proofs. This note gives the algorithm and proof ideas.]
#pagebreak()
= 3. A nearly equal division with exact proportionality

Build $n$ shares called *bases*, each worth at most $1\/n$ to every agent. Keep the rest of the cake in a *reserve*. Any agent can then receive any base plus enough reserve to reach $1\/n$.

== The fractional assignment
Split the cake into intervals called cells. The aggregate value of cell $C$ is $sum_i V_i (C)$. A fraction $x_(C,j)>=0$ of each cell goes to base $B_j$ or, for $j=0$, to the reserve $R$. For target $t$, require
$ sum_(j=0)^n x_(C,j) = 1 quad (forall C), quad sum_C V_i (C) x_(C,j) = t quad (1 <= i,j <= n). $
Freeze *integral* cells (those assigned to one label). Choose each feasible vertex lexicographically.

#let step(i, ind, body) = grid(columns:(19pt,1fr),align:(right,left),
  pad(right:6pt,small[#i]),pad(left:14pt*ind,body))
#let phase(title) = block(above:8pt,below:6.5pt)[#text(size:10.5pt,weight:"bold",fill:accent,title)]
#block(width:100%,inset:(x:12pt,y:9pt),fill:rgb("#f1f5f6"),above:11pt,below:12pt)[
  #set text(size:11.25pt)
  #set par(leading:0.52em,spacing:0.52em,justify:false)
  #tag[ALGORITHM 1] #h(6pt) *Round, then fill deficits* #h(1fr) #small[Break ties by index.]
  #v(1pt)
  #rule
  #phase[Phase I. Build the bases]
  #step("1",0)[Set $tau <- epsilon\/(2n)$ and $t <- 1\/n - tau$.]
  #step("2",0)[Start with the whole cake as one cell. Assign fraction $t$ to each base and $epsilon\/2$ to $R$.]
  #step("3",0)[Choose a vertex. Send cells worth zero to all agents to $R$. Freeze all integral cells.]
  #step("4",0)[*while* the aggregate value of all unfrozen cells exceeds $tau$ *do*]
  #step("5",1)[Split each unfrozen cell at a weighted median of halfway marks. Record both child values.]
  #step("6",1)[Let each child inherit its parent’s fractions, then repeat step 3.]
  #step("7",0)[Send all unfrozen cells to $R$.]
  #phase[Phase II. Allocate the reserve]
  #step("8",0)[Let $U$ contain all agents. Order $R$ from left to right.]
  #step("9",0)[*for* $j = 1, dots, n - 1$ *do*]
  #step("10",1)[Each $i in U$ marks a prefix $P_i$ of $R$ worth $1\/n - V_i (B_j)$ to $i$.]
  #step("11",1)[Give the earliest marker $w$ the bundle $B_j union P_w$. Set $R <- R without P_w$ and $U <- U without {w}$.]
  #step("12",0)[Give the last agent $B_n union R$.]
]

== Why the rounding is efficient
If $f$ cells remain fractional, at least $2f$ variables are positive. At a vertex their columns are independent, giving $2f <= f+n^2$. Thus *at most $n^2$ cells* need refinement per round.

For each cell $C$, ask agents with $V_i (C)>0$ for halfway marks weighted by $V_i (C)$. At least half the weight lies at or left of the median, so the left child receives at least a quarter of the aggregate value. The same holds on the right. One evaluation per agent and subtraction give both child values.

Each child retains at most $3\/4$, leaving at most $n^3(3\/4)^h$ unfrozen after $h$ rounds. Thus $O(log(n\/epsilon))$ rounds of $O(n^3)$ queries suffice. Each base loses at most $tau$, giving $1\/n-epsilon\/n <= V_i (B_j) <= 1\/n$. This is #link(az+"#page=28")[Aziz’s refinement] of #link(ag)[Alon–Graur rounding]. The #lean("Bases")[Lean proof] uses #link(moment)[Lemma A.5 on moment rounding].

== Why the reserve suffices
With $s$ agents left, maintain that each values the remaining cake at least $s\/n$. The other $s-1$ bases together are worth at most $(s-1)\/n$, so every mark exists. The earliest prefix plus the base gives the winner exactly $1\/n$ and costs everyone else at most $1\/n$. This preserves the guarantee through the last round. Using recorded interval values, we need at most one evaluation and one cut per mark, or #lean("Reserve")[$O(n^2)$ queries overall].

Every bundle contains a base. Summing the lower bound $1\/n-epsilon\/n$ over the other $n-1$ bundles gives the upper bound $1\/n+(n-1)epsilon\/n$ for any bundle. The #lean("Upper")[total cost] is $O(n^3 log(n\/epsilon))$ queries.
#pagebreak()
= 4. Why precision costs a logarithmic factor

#set text(size:11pt)
#set par(leading:0.46em,spacing:0.84em,justify:true)
*Proof sketch.* The adversary limits how many binary scales a real-valued reply can resolve.

== Why each split needs many queries
For $n>=3000$, divide the cake into $b=floor(n\/3000)$ equal blocks $I_r$. Use one local agent uniform on each block and $g=Theta(n)$ initially uniform global agents. Duplicate roles as needed. #lean("Unique")[Mix] in an $epsilon$ fraction of uniform measure for unique cuts. Removing it increases the tolerance to $eta=2epsilon$.

Record the global agent at each interior query endpoint. After $c=Theta(n)$ records in a cell ($c<=g\/2$), #lean("Record")[split at the median] and discard boundary records. Each child inherits at most $c\/2$ records, so $q$ queries allow at most $4q\/c$ splits. Preserve all parent values and every recorded agent’s density there.

*Arbitrary endpoints.* A cell is mixed for bundle $X_j$ if it has positive length inside and outside $X_j$. In every mixed cell where a global agent has no record, move that agent’s mass entirely inside $X_j$ or entirely outside. Both choices preserve all replies, so their values differ by at most $2eta$. Each cell has at least $g\/2$ unrecorded agents of density at least $1\/2$. Summing bounds the #lean("Geometry")[mixed length] by $8eta$ per bundle.

*The cubic baseline.* Start with one cell per block and fixed densities. The local agent caps each bundle’s length there at $(1\/n+eta)\/b<=3\/(n b)$. A cell $C$ meets at least $n b abs(C)\/3$ bundles. Counting its length for each gives $(n b\/3) sum_C abs(C)^2 <=1+8 n eta <=17$. Cauchy–Schwarz forces at least $n b\/51$ cells, #lean("Baseline")[costing $Omega(n^3)$ queries].

== Forcing a third in every block
For small $D=n^(3\/2) eta$, set $a=n b\/3$ and $lambda=D^(1\/4)\/64$. A $b times g$ #lean("Embedding")[scaled sign matrix] $A$ satisfies $A one=0$ and $norm(A w)_1 <=12 sqrt(b) norm(w)_infinity$. Each $e_r$ has a #lean("Directions")[preimage] $z$ with $A z=e_r$, $norm(z)_infinity <=32$ and zeros on any $c$ specified coordinates. This protects recorded agents.

Let $v(C)$ be the global values of cell $C$ in block $I_r$. Keep $A v(C)$ supported on coordinate $r$ and define $M(C)=a(abs(C)+(A v(C))_r\/lambda)$. Assign each cell to a bundle occupying positive length there. This changes each bundle’s length by at most $8eta$ and each global value by at most $12eta$.

The target length is $1\/(n b)$ per block. Since $A$ sends constant vectors to zero, the #lean("Readout")[sum of $M(C)$] for bundle $j$ in block $r$, denoted $m_(r j)$, has target $1\/3$. For $k=floor(log_2 (1\/D)\/16)$,
$ sum_(r=1)^b abs(m_(r j)-1/3) <= (a eta (9+156 sqrt(b)))/lambda <= b dot 2^(-k). $

== Counting binary scales
Every $2^t\/3$ is $1\/3$ from an integer. Summing distances over $k$ scales gives the #lean("Digits")[score]
$ S_k (x) = sum_(t=0)^(k-1) dist(2^t x,ZZ) >= k/3 - 2^k abs(x-1/3). $
Start with cells of mass one and at most one remainder per block. At a split, #lean("Split")[round the shorter child’s mass] to eight binary digits of precision. To shift its mass by $Delta$, transfer $(lambda Delta\/a)z$ from its sibling’s global values. The #lean("Envelope")[densities] stay in $[1\/2,3\/2]$. If $a abs(C)<D^4$, no rounding is needed.

A power of two scores at most one. Subadditivity bounds each split’s gain by sixteen and prevents any gain from merging. Comparing the required score with the initial score and splits gives
$ n b (k\/3 - 1) <= b k\/2 + 64 q\/c. $
Thus $q=Omega(n^3 k)$. The cubic baseline and $log(1\/(n^(3\/2) epsilon))>= L\/4$ give the #lean("Rates")[high-precision bound].

*#lean("Pair")[The two-agent construction.]* For $2<=n<3000$, take $b=c=1$ and two global agents, duplicating roles as needed. Set $M(C)=a((1+lambda)v_0(C)-v_1(C))\/lambda$. At each split adjust only the unqueried agent’s density. At bundle values $v_0=v_1=1\/n$ the target is $a\/n=1\/3$ without a local agent. Each value is within $13eta$ of its target after coloring, so the mass error is at most $39a eta\/lambda<=2^(-k)$. For $k>=24$, we get $n k<=1536q$ and use $n^2<3000^2$. At lower precision, $q>=n$ because a skipped agent could concentrate nearly all value on one bundle.
