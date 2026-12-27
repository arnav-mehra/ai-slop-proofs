// Standalone source. Compile with Typst 0.15 or later using its bundled fonts.
#set document(title: "The query complexity of high-precision cake cutting",
              description: "Sharp bounds for approximate perfection with and without exact proportionality.")
#let ink = rgb("#162337")
#let accent = rgb("#00635e")
#let muted = rgb("#4c5e72")
#let faint = rgb("#ebf4f2")
#let hair = rgb("#b3c8c8")
#let repo = "https://github.com/arnav-mehra/ai-slop-proofs"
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
    #tag[FAIR DIVISION] #h(7pt) #small[Paper 1  /  Deterministic queries] #h(1fr) #small[26 December 2026]
    #v(3pt)
    #rule
  ],
  footer:context [
    #rule
    #v(2pt)
    #small[#link(repo)[Project repository] #h(5pt) · #h(5pt) Formal statements in Section 8 #h(1fr) #counter(page).display() #h(2pt) / #h(2pt) #counter(page).final().first()]
  ])
#set text(font:"Libertinus Serif",size:11.85pt,fill:ink,lang:"en")
#set par(leading:0.62em,spacing:0.98em,justify:true)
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
#let prop = $Q_"both"$
#let dist = math.op("dist")
#let moment = "https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop/blob/480925fa8f2acbafdc7b56118721337415340ef8/cubic_cake_cutting/lean/LeanCubic/UpperBound/MomentRounding.lean"

#let bf = "https://doi.org/10.1016/0166-218X(81)90022-6"
#let ep = "https://doi.org/10.1016/0166-218X(84)90005-2"
#let algo(body) = block(width:100%,inset:(x:12pt,y:10pt),fill:rgb("#f1f5f6"),above:10pt,below:11pt)[
  #set text(size:11.05pt)
  #set par(leading:0.47em,spacing:0.68em,justify:false)
  #body
]
#let endnote(body) = [#v(1fr) #small(body)]

#block(above:0pt,below:18pt)[
  #set par(leading:10pt,justify:false)
  #text(size:27pt,weight:"bold",tracking:-0.02em)[The query complexity of \ high-precision cake cutting]
]
*Abstract.* How many queries does it take to make all agents agree that every share is close to a fair share? For $n>=2$ agents and additive error $0<epsilon <= n^(-2)$, we prove a tight bound of $Theta(n^3 log(1\/epsilon))$, even with arbitrarily many cuts. The same rate holds if every agent must receive at least $1\/n$ by their own measure. At $epsilon=1\/n$ both problems have cubic complexity as $n$ grows. Our protocol refines only the cells still split fractionally between two groups. Our adversary forces the output to approximate one third across many blocks and charges queries for progress at successive binary scales.

== 1. Model and main theorem
Let $V_1,dots,V_n$ be nonatomic Borel probability measures on $[0,1]$. An allocation is a disjoint partition $X_1,dots,X_n$ into finite unions of intervals. It must cover the entire cake. We call it *$epsilon$-perfect* if $abs(V_i (X_j)-1\/n) <= epsilon$ for every $i,j$ and *proportional* if $V_i (X_i)>=1\/n$ for every $i$.

A deterministic Robertson–Webb protocol chooses each action from the history of replies. An evaluation returns $V_i ([x,y])$. A cut returns any $y in [x,1]$ with $V_i ([x,y])=t$, for a feasible target $t$. Each costs one query. Computation is free. Output endpoints need not have appeared in queries. Write $perf$ and $prop$ for the least worst-case budgets for perfection alone and for both requirements, respectively, at tolerance $epsilon$.

#panel[
  #set par(justify:false)
  *Theorem 1.* Let $n>=2$, $0<epsilon<=1\/n$ and $epsilon<1\/2$. With natural logarithms and $log_+ x=max(0,log x)$,
  $ frac(n^3,2 dot 10^12) (1+log_+ frac(1,n^(3\/2) epsilon)) <= perf <= prop
    <= n^3 (133 + 16 log frac(1,n epsilon)). $
  The lower bound holds even for strictly positive piecewise-constant densities with unique cuts. The upper bound permits every legal cut reply.
]

*Corollary 2.* Uniformly for $n>=2$ and $0<epsilon<=n^(-2)$,
$ frac(n^3 log(1\/epsilon),8 dot 10^12) <= perf <= prop <= 180 n^3 log(1\/epsilon). $
Indeed $log(1\/epsilon) >= 2 log n$, so the logarithm in the lower bound is at least one quarter of $log(1\/epsilon)$. The upper estimate follows by substitution.

== Why precision costs queries
A single cut can specify a real number to arbitrary precision. A bit count on the answers cannot explain the logarithm. Instead we track how the answers constrain the value of a whole bundle. The protocol must succeed for every profile consistent with those answers. We exploit that freedom to keep each query’s effect small, even when the protocol outputs many tiny intervals.

#endnote[AI-assisted manuscript. The main bounds have been checked in Lean 4. Section 8 gives the theorem names, verification scope and sources.]
#pagebreak()
= 2. What the bounds resolve

For any fixed $alpha>3\/2$ and $0<epsilon<=n^(-alpha)$, the same asymptotic rate as Corollary 2 holds. The fraction of the logarithm retained in the lower bound is at least $1-3\/(2 alpha)$. This explains why $n^(-2)$ is a convenient example. The proof works on a larger range, with a constant that deteriorates as $alpha$ decreases to $3\/2$.

#block(above:10pt,below:10pt)[
  #set text(size:11pt)
  #table(columns:(1fr,1fr,1fr),align:(left+horizon,center+horizon,center+horizon),
    inset:(x:7pt,y:5.5pt),stroke:(x:none,y:0.45pt+hair),fill:(x,y)=>if y==0 {faint},
    table.header([*Tolerance*],[*Lower bound for $perf$*],[*Upper bound for $prop$*]),
    [$1\/n$],[$Omega(n^3)$],[$O(n^3)$],
    [$1\/n^(3\/2)$],[$Omega(n^3)$],[$O(n^3 log n)$],
    [$1\/n^2$],[$Omega(n^3 log n)$],[$O(n^3 log n)$])
]
At $epsilon=1\/n$, Section 3 gives *fewer than $129 n^3$ queries*. This matches the cubic lower bound for $n>=3$. For $n=2$ and $epsilon=1\/2$, every complete partition is already perfect to that tolerance. For $n=2$ as $epsilon$ tends to zero, both problems require $Theta(log(1\/epsilon))$ queries.

*Comparison with envy-freeness.* Exact envy-freeness asks only that $V_i (X_i)>=V_i (X_j)$ for every $i,j$. Its deterministic query complexity is #link(ef)[$Theta(n^3)$]. At $epsilon=1\/n^2$, approximate perfection alone therefore takes a factor $Theta(log n)$ more queries. This comparison concerns worst-case costs. An exactly proportional and approximately perfect allocation can still have envy.

== 2.1. Earlier upper bounds
#link(bn+"#page=6")[Brânzei and Nisan, Corollary 1], give $O(n^3\/epsilon)$ queries for approximate perfection. For the joint guarantee, #link(mp+"#page=8")[Mehra and Psomas, Theorem 2], give
$ O(frac(n^5,epsilon) dot frac(ln(1\/epsilon),ln n)). $
At $epsilon=1\/n^2$ these are $O(n^5)$ and $O(n^7)$, respectively.

One can also combine #link(az+"#page=25")[Aziz, Lemma 10], with the #link(mp+"#page=7")[Mehra–Psomas reserve procedure] to obtain $O(n^3 log(n\/epsilon))$ queries. Take $n$ bases worth at most $1\/n$ each to everyone, leaving a reserve worth at most $epsilon$ to each agent. Each agent’s deficits sum to their reserve value. For each successive base, award it and the shortest marked prefix covering a recipient’s deficit. Each remaining agent loses at most the deficit for the base removed. Ordering the reserve intervals and storing their values makes a mark cost at most one additional cut. The selected mark splits just one interval and costs at most $n$ evaluations to update. No base starts below $1\/n-epsilon$, and even the entire reserve adds at most $epsilon$. Section 3 removes a logarithmic factor at $epsilon=1\/n$.

== 2.2. Earlier lower bounds
Perfection implies that own-share values differ by at most $2 epsilon$. Thus #link(pw+"#page=4")[Procaccia and Wang, Theorem 3.1], imply $Omega(L\/log L)$ for $L=log(1\/epsilon)$ as $epsilon$ tends to zero. The #link(bn+"#page=4")[two-agent $Omega(L)$ bound] assumes two cuts. For $n>=3$ and $epsilon<=1\/(2n)$, the joint guarantee implies HCR-2 since one’s own bundle together with any other is worth at least $3\/(2n)>=1\/(n-1)$. Hence #link(mp+"#page=21")[Mehra and Psomas, Theorem 6], imply $Omega(n^2)$ for that guarantee.

#pagebreak()
= 3. A proportional protocol

The task at an internal node is to split a piece between two groups. We first show how to extract a prescribed fraction of its value for all $n$ observers at once. We then use this operation twice, leaving a reserve. Throughout, a *cell* is an interval with all $n$ values recorded. Use half-open intervals and include the final endpoint in the last interval.

== 3.1. One partition shared by the whole recursion
Write $W(C)=sum_i V_i (C)$ and $H=1\/(16n)$. Start with the whole cake, whose weight is $n$. While some cell has weight greater than $H$, bisect it as follows.

#algo[
  #tag[BISECT] #h(5pt) *Split a cell $C$ and record both children*
  + Ask each agent with $V_i (C)>0$ to mark half their value of $C$ from its left end.
  + Cut at a weighted median of these marks, using weights $V_i (C)$.
  + Evaluate the left child for all agents. Subtract from the recorded values of $C$ to obtain the right child’s values.
]

The marks at or before the median carry at least half the weight, and each of their owners gives the left child at least half their value. By symmetry, both children have weight between $W(C)\/4$ and $3W(C)\/4$. This is the weighted median argument of #link(az+"#page=28")[Aziz, Lemma 11]. It costs at most $2n$ queries and works for all legal marks. If a later refinement encounters a cell of zero weight, it may return an empty left child and the unchanged right child without asking a query. During initialization each child has weight greater than $H\/4$, so there can be at most $64n^2$ current cells. Initialization costs less than $128n^3$ queries.

== 3.2. Rounding small cells without any queries
*Lemma 3.* Suppose $W(C)<=h$ for every current cell. Given fractional selections $x_C in [0,1]$, one can select whole cells so that each agent’s value differs from $sum_C x_C V_i (C)$ by at most $h$. All entries already equal to zero or one can be kept fixed.

*Proof.* Freeze the integral entries. With $f>0$ fractional cells, preserve the current value of an agent exactly if the sum of their coefficients $V_i (C)$ on those cells exceeds $h$. Summed over all agents, these coefficients total at most $f h$. Hence there are fewer than $f$ equations on the $f$ remaining variables.

Move in a nonzero null direction until a variable hits zero or one, then freeze and repeat. When an agent’s equation is first dropped, the remaining coefficients sum to at most $h$. Each variable changes by at most one from that point to termination. This bounds the final error by $h$ even if the equation was absent from the start. $square$

*Why use total weight?* A separate bound on each agent’s value of a cell would allow the sum of its coefficients to grow by a factor of $n$. Bounding the sum itself pays for all active equations at once. The initial bisections buy precisely this property.

The rounding in Lemma 3 follows #link(bf)[Beck–Fiala]. All coefficients are public. Fix an order for the variables and use elimination with deterministic pivoting to choose the directions.
#pagebreak()
= 3.3. Refinement and the recursive step

Let $J=ceil(4 log(1\/(n epsilon)))$. Each node starts with cells of weight at most $H$. To select a fraction $p in [0,1]$ of a piece $P$, start with $x_C=p$ on all its cells.

#algo[
  #tag[SELECT] #h(5pt) *Return a base and its complement in $P$*
  + Initialize the active list with the cells of $P$ and their fractions.
  + Repeat the following two steps $J$ times.
    - Preserve all $n$ value equations, moving as in Lemma 3 until at most $n$ fractional cells remain. Freeze each integral cell for the rest of this call.
    - Bisect each remaining fractional cell. Give both children the parent’s fraction. Keep all new readings.
  + After the rounds, apply Lemma 3 to the undecided cells. Return the selected cells, including those frozen at one, and all remaining cells separately.
]
If more than $n$ variables are fractional there is a nonzero null direction. Splitting a cell with inherited fractions preserves its contribution. Every undecided cell has undergone $J$ bisections, hence has weight at most $(3\/4)^J H <= epsilon\/16$ since $log(3\/4)<=-1\/4$. The base is therefore worth $p V_i (P) plus.minus epsilon\/16$ to every $i$. Each round costs at most $2n^2$ queries. This refinement follows #link(ag)[Alon and Graur].

== 3.4. Divide the recipients
For a group $S$ with $k=abs(S)$ recipients and piece $P$, maintain
$ abs(V_i (P)-k\/n)<=epsilon quad (i=1,dots,n), quad V_i (P)>=k\/n quad (i in S). $
These conditions hold at the root. The first keeps all observers in the argument, including recipients in other branches of the recursion.

#algo[
  #tag[DIVIDE] #h(5pt) *Start with all agents and the shared partition*
  + If $k=1$, give $P$ to the sole recipient and return.
  + Set $a=floor(k\/2)$, $b=k-a$, $beta=n epsilon\/8$, $p=(a-beta)\/k$, $q=(b-beta)\/k$.
  + Select fraction $p$ of $P$ for the left base $B_L$. From the complement, select fraction $q\/(1-p)$ for $B_R$. Call the remainder $R$.
  + Order the cells of $R$. Each $i in S$ marks a prefix worth $(a\/k)V_i (P)-V_i (B_L)$. Sort the marks by prefix inclusion, breaking ties by index.
  + Split $R$ at the $a$-th mark into prefix $U$ and suffix $T$. Recurse on the first $a$ agents with $B_L union U$ and the other $b$ with $B_R union T$.
]

Since $beta<=1\/8$ and $a,b>=1$, both calls use legal fractions. For $B_R$ the first error is multiplied by $q\/(1-p)<=1$. Adding the second error gives at most $epsilon\/8$. Thus for either base $B_s$ associated with a child of size $s$, every agent satisfies
$ abs(V_i (B_s) - frac(s-beta,k) V_i (P)) <= epsilon\/8. quad (1) $
#pagebreak()
= 3.5. Why the reserve works

For a group member $i$, the amount held back from each base satisfies
$ frac(beta,k) V_i (P) >= frac(beta,k) dot frac(k,n) = frac(epsilon,8). $
By (1), $V_i (B_L)<=(a\/k)V_i (P)$ and $V_i (B_R)<=(b\/k)V_i (P)$. The first inequality makes the requested prefix value nonnegative. The second ensures that $B_L union R$ reaches the target, so the prefix exists.

*Membership guarantee.* The first $a$ agents value the chosen prefix at least as much as their marks. Each values the left child at least $(a\/k)V_i (P)>=a\/n$. Each remaining agent values that child at most $(a\/k)V_i (P)$, hence values the right child at least $b\/n$. This uses the #link(ep)[Even–Paz ordering] on the reserve.

*All observers.* A child $P'$ of size $s$ contains its own base and excludes the other base. Applying (1) once to each base gives
$ abs(V_i (P')-frac(s,k)V_i (P)) <= frac(epsilon,8)+frac(beta,k)V_i (P)
  <= frac(epsilon,8)(2+frac(1,k)) <= frac(5 epsilon,16). $
The middle inequality uses $V_i (P)<=k\/n+epsilon<=(k+1)\/n$. The larger child has size at most $2k\/3$, including an odd split at $k=3$. The inherited error thus contracts, giving
$ abs(V_i (P')-frac(s,n)) <= (frac(2,3)+frac(5,16))epsilon = frac(47,48) epsilon < epsilon. $
Both invariants follow by induction. The children partition their parent exactly, so the leaves form a complete allocation with both guarantees.

== 3.6. Cost and implementation
Stored values locate the cell of a prefix mark for free. Skip full cells until the remaining target is strictly less than the next cell’s value. If the list ends, take the full prefix. Otherwise ask for a cut from that cell’s left endpoint. Strict inequality ensures that even on a plateau no legal reply can fall beyond the cell. If several marks give the same prefix, any ordering among them works. Only the chosen mark needs to divide a cell. At most $n$ evaluations update its two children, whose weights cannot increase.

There are $n-1$ internal nodes. Two selections and at most $2n$ queries for the reserve at each node give the budget
$ 128 n^3+(n-1)(4 J n^2+2 n) < (129+4J)n^3. $
Since $J<=4 log(1\/(n epsilon))+1$, this proves the upper bound in Theorem 1. At $epsilon=1\/n$, $J=0$. Every selection then uses only public values. The initial partition and the reserve marks account for the entire query cost.

#panel[
  *Example.* For three remaining recipients, the split has sizes one and two. The earliest marker takes the single share. Both others value what remains at least two thirds of the parent. An outside observer may value that remainder above or below its target. Even for this most uneven split, only two thirds of the observer’s previous error survives.
]

#pagebreak()
= 4. What an output can hide

The lower bound has two parts. First, every successful protocol must distinguish many small cells of the cake. Second, at high precision it must also control how their masses add up. We use the same transcript argument for both parts. Let $Q$ be the protocol’s worst-case query budget and set $eta=2 epsilon$.

== 4.1. A family of profiles for one transcript
For $n>=3000$, put
$ m=floor(n\/3), quad g=2m, quad b=floor(m\/1000), quad c=floor(m\/32). $
Partition the cake into $b$ equal blocks. Give each block one *local* agent, uniform on that block with total mass one. There are $g$ *global* agents with densities initially one. This uses $g+b<=n$ agents. Extra agents duplicate existing roles and a query to a copy counts as a query to its role.

Internally each block is partitioned into cells, with each global density constant on each cell and between $1\/2$ and $3\/2$. The protocol sees each internal measure $V$ through the mixture $(1-epsilon)V+epsilon U$, where $U$ is uniform on the cake. All cuts are unique. A bundle’s mixed and internal values differ by at most $epsilon$. Hence an output must be $eta$-perfect internally for every compatible profile.

*Recording replies.* Answer a query from the current mixed profile. For a global agent, record its role and each query endpoint strictly inside a cell, including the returned endpoint of a cut. When a cell acquires $c$ records, split at a median record. Discard boundary records. Each child retains at most $c\/2$ records, counting repetitions.

At a split we conserve each global agent’s mass on the parent and leave the density of every recorded role unchanged there. Section 5 constructs such changes. These rules preserve all earlier cumulative readings. They also preserve the acting agent’s entire cumulative function when processing the first endpoint, so the second endpoint remains valid. The local measures are fixed. Every finite transcript produced this way has a normalized, strictly positive piecewise-constant realization. In particular the protocol must stop within $Q$ queries on this adaptive run.

== 4.2. Fresh endpoints cannot bypass the transcript
*Lemma 4.* Call a final cell mixed for label $j$ if both $X_j$ and its complement occupy positive length there. The total length of such cells is at most $8 eta$ for each $j$.

*Proof.* Fix one global role. In every mixed cell where this role has no record, redistribute its entire internal mass uniformly onto the part in $X_j$, or uniformly onto the complement. Do this simultaneously on all eligible cells. Both profiles preserve the transcript because all relevant cumulative readings are unchanged. Both become strictly positive piecewise-constant densities after adding the uniform component. This uses finiteness of the output’s interval representation.

The difference between the two internal values of $X_j$ is at most $2 eta$. Sum over global roles. Every mixed cell is missing at least $g\/2$ roles, each with density at least $1\/2$. Thus its length is counted with weight at least $g\/4$. Dividing $2g eta$ by $g\/4$ proves the claim. $square$
#pagebreak()
= 4.3. A cubic bound at every precision

Start with one cell per block and keep global densities uniform throughout this argument. Let $M$ be the final number of cells. We prove that $M>=n b\/51$. For a final cell of length $ell$ let $r$ count its mixed labels. Each label occupies length at most $(1\/n+eta)\/b<=3\/(n b)$ by the block’s local agent. If only one label occupies positive length, this bounds $ell$ itself. Otherwise all positive labels are mixed. In either case
$ n b ell^2 <= 3 ell (1+r). $
Sum over the cells. Lemma 4 bounds $sum r ell$ by $8 n eta<=16$, so $n b sum ell^2 <=51$. Cauchy–Schwarz now gives $1=(sum ell)^2 <= M sum ell^2$, as required.

*Cost of producing cells.* A cell with $d$ records carries credit $16 max(2d-c,0)$. Adding an endpoint increases credit by at most 32. At a split the parent loses $16c$ in credit and the children start with zero. Thus the sum of credit plus $c$ per cell increases by at most 64 per query. It follows that
$ c (n b\/51 - b) <= c(M-b) <=64 Q. $
Since $n>=102$, we have $n b\/51-b>=n b\/102$. Using $n<=6000 b$ and $n<=192 c$ thus gives $n^3 <= 7.520256 dot 10^9 Q$. This argument needs no smallness assumption beyond $n eta<=2$.

== 5. Charging for higher precision
To obtain an additional logarithm, we will bound the total error in approximating $1\/3$ across $n b$ auxiliary masses. The reason for this choice is that doubling one third never brings it closer to an integer. For an integer $k>=1$ define
$ S_k (x)=sum_(t=0)^(k-1) dist(2^t x,ZZ). $
Distance to $ZZ$ is subadditive and unchanged by negation. Consequently $S_k$ has both properties, vanishes on integers, and is at most $k\/2$. Since $S_k (1\/3)=k\/3$,
$ k\/3 <= S_k (x)+(2^k-1) abs(x-1\/3). quad (2) $
Here we used $dist(y,ZZ)<=abs(y)$. Every integral power of two, including negative powers, has score at most one by summing a geometric series.

*Lemma 5.* For any $x>0$ there is $u$ with $abs(u-x)<=x\/128$ and $S_k (u)<=8$ at every depth $k$.

*Proof.* Choose a power of two $h$ with $64<=x\/h<128$ and round $x$ to the nearest multiple of $h$. The error is at most $h\/2<=x\/128$. Its nonnegative integer multiplier is at most 128, so the rounded number is a sum of at most eight powers of two. Apply subadditivity. $square$

Splitting mass $w$ into $u$ and $w-u$ increases the total score by at most $2 S_k (u)$. The query may place the split point anywhere, so there is no direct control over the length of either child. Instead the adversary will round a separate mass attached to the shorter child and compensate on the longer one. The key is to do this without changing any answer already given.
#pagebreak()
= 5.1. Controlling mass at a prescribed cut

We use a matrix to change many global densities at once while keeping the recorded ones fixed. Write $e_j$ for the $j$-th standard basis vector. Section 7 proves the following lemma independently.

#panel[
  *Lemma 6.* There exists a real $b times g$ matrix $A$ with $A bold(1)=0$ and $norm(A w)_1 <=12 sqrt(b) norm(w)_infinity$. For each block $j$ and each set of at most $c$ protected coordinates there is a vector $z$ vanishing on those coordinates with $A z=e_j$ and $norm(z)_infinity<=32$.
]

For now assume $k>=12$ and $2^(16 k) n sqrt(n) eta<=1$. Set
$ theta=(n sqrt(n) eta)^(1\/16), quad lambda=theta^4\/64, quad a=n b\/3. $
Thus $2^k theta<=1$. Measure a cell $I$ in normalized length $p=a abs(I)$. Initially split each block into cells of normalized length one and at most one shorter remainder. On each cell let $f$ denote the vector of global densities and $r$ an auxiliary scalar density. Both start at one. In block $j$ maintain
$ A f=lambda (r-1) e_j, quad "auxiliary mass" = p r. quad (3) $
The scalar is internal to the proof. Projecting the observed values by $A$ will recover its mass separately for each block.

== 5.2. The update and its accumulated error
For each cell maintain a witness $F$, initially one, satisfying
$ 1<=F, quad 0<r<=F, quad theta F<=1, quad F^64 p<=1, quad
  abs(f_i-1)<=theta (F-1)\/2. quad (4) $
Let $x<=p\/2$ be the shorter normalized child length. If $x<theta^64$, make no change. Its mass is at most $theta^63$, so its score is at most $2^k theta^63<=1$. Both children inherit (4).

Otherwise use Lemma 5 to round $r x$ to $u=r x+Delta$. Choose $z$ from Lemma 6 protecting all recorded roles. For a child of length $s$, let $E=Delta$ on the short side and $E=-Delta$ on the other side. Update
$ r'=r+E\/s, quad f'=f+lambda z E\/s, quad F'=F(1+x\/(128s)). $
The opposite transfers conserve parent masses. The protected densities stay fixed and $A z=e_j$ preserves (3). Since $abs(E)<=r x\/128$, we have $0<r'<=F'$. Moreover $abs(lambda z_i)<=theta\/2$, so the density change is at most $theta(F'-F)\/2$.

For $0<=t<=1$, $(1+t\/128)^64<=1+t$. Indeed its logarithm is at most $t\/2<=log(1+t)$. Taking $t=x\/s$ gives $(F')^64 s<=F^64 (s+x)<=1$. As $s>=theta^64$, this also gives $theta F'<=1$. Thus (4) holds indefinitely and all global densities stay in $[1\/2,3\/2]$.


== 5.3. How much score can a query buy?
Charge a cell with $d$ records the amount $c S_k (p r)+16 max(2d-c,0)$. At a split the two new scores together exceed the old one by at most 16, by Lemma 5 and subadditivity. The released credit $16 c$ pays for this in full. Each query adds at most 64. Initially only the remainder in each block can score, so
$ c sum_I S_k (p_I r_I) <= b c k\/2 + 64 Q. quad (5) $
#pagebreak()
= 5.4. Reading the targets from the allocation

Color each final cell by any output label occupying positive length there. Fix a label and let $Y$ be the union of cells in its color. By Lemma 4 the symmetric difference between $Y$ and its output bundle has length at most $8 eta$. Write $ell_j$ for the length of $Y$ in block $j$ and $v$ for its vector of internal global values.

The local agent of block $j$ gives the output bundle value within $eta$ of $1\/n$. Its length there therefore differs from $1\/(n b)$ by at most $eta\/b$. Summing over blocks, then charging the symmetric difference once, yields
$ sum_j abs(ell_j - 1\/(n b)) <= 9 eta. $
Each global density is at most $3\/2$. Thus $norm(v-bold(1)\/n)_infinity <= eta + (3\/2) 8 eta=13 eta$. Since $A bold(1)=0$, Lemma 6 gives
$ norm(A v)_1 <= 156 sqrt(b) eta. quad (6) $

*Recovering a mass for every block.* Let $M_j$ be the sum of $p_I r_I$ over the cells of $Y$ in block $j$. Integrating (3) over $Y$ gives
$ (A v)_j=lambda (M_j\/a-ell_j). $
This is why a single vector of $g$ global values suffices. Each block contributes in only one coordinate after projection. The local agents supply the lengths $ell_j$ needed to recover the baseline part of each mass.

The target is $a\/(n b)=1\/3$. Combining the two error estimates and writing $E=sum_j abs(M_j-1\/3)$, we get
$ lambda E <= a(9 eta+156 sqrt(b) eta) <= 55 b theta^16. $
It follows that $2^k E <= b$, because $2^k theta<=1$, $lambda=theta^4\/64$ and $3520 theta^11<=1$ for $k>=12$. Apply (2) in each block to obtain
$ sum_j S_k (M_j) >= b k\/3-2^k E >= b k\/4. $

*Counting all labels.* Subadditivity bounds this sum above by the scores of the cells colored with the fixed label. Every cell has just one color, so summing over labels and using (5) gives
$ c n b k\/4 <= b c k\/2 + 64 Q, quad "hence" quad n^3 k <= 4.42368 dot 10^8 Q. $
Indeed $n>=6$ implies $n\/4-1\/2>=n\/6$, and $n^2<=1.152 dot 10^6 b c$.

== 5.5. Choosing the depth
Let $L=log(1\/(n^(3\/2) epsilon))$. If $L<=192$, Section 4.3 already gives Theorem 1 since $193 dot 7.520256 dot 10^9<2 dot 10^12$. Otherwise take $k=floor(L\/16)>=12$. Then $(16k+1) log 2<=L$, which is exactly the needed precision inequality with $eta=2epsilon$. Since $1+L<=16k+17$, the score estimate proves the stated lower bound for $n>=3000$.
#pagebreak()
= 6. Two global agents suffice for small $n$

The cutoff 3000 is where the formula for $b$ first gives a block. It has no significance for the statement. When $2<=n<3000$, use one block, $a=n\/3$, $c=1$, and two global roles. Duplicate one of the roles as needed. In particular there is no local agent to measure length.

== 6.1. Replacing the block measurements
Take the same $theta,lambda$ as in Section 5.1, now with $k>=24$. Start with $r=f_0=f_1=1$ and maintain the identity
$ lambda r=(1+lambda) f_0-f_1. quad (7) $
Every interior endpoint causes a split. To change $r$ by $u$ on one side while protecting role zero, change $f_1$ by $-lambda u$. To protect role one, change $f_0$ by $lambda u\/(1+lambda)$. Make the compensating change on the sibling as before. The direction has maximum absolute coordinate at most one, so the entire estimate (4) still holds. Neither child retains any interior records.

For a color with global values $v_0,v_1$, Lemma 4 gives $abs(v_i-1\/n)<=13 eta$. By (7) its auxiliary mass is $M=a((1+lambda)v_0-v_1)\/lambda$, whence
$ abs(M-1\/3) <= 39 a eta\/lambda. $
As in Section 5.4, $2^k abs(M-1\/3)<=1$ since $39 a eta <= 13 theta^16$. Therefore every color requires score at least $k\/3-1>=7k\/24$. At most $k\/2$ score was present initially. Even for $n=2$ we have $7n k\/24-k\/2>=n k\/24$. Equation (5) now yields $n k<=1536 Q$.

== 6.2. Finishing the uniform estimate
A second observation handles moderate precision. Run the protocol on uniform measures. If some agent receives no queries, change only that agent’s measure to put almost all mass on one positive-length output bundle, retaining a small uniform component. This strictly positive piecewise-constant profile reproduces every reply. The chosen bundle can exceed $1\/n+epsilon$ whenever that quantity is less than one. Thus $Q>=n$ under the hypotheses of Theorem 1.

For $L<=384$, use $n^3<=3000^2 Q$, so $n^3 (1+max(0,L))<=385 dot 3000^2 Q$. For $L>384$, take $k=floor(L\/16)>=24$ as before. Then
$ n^3 (1+L) <= 3000^2 (16 dot 1536+17) Q < 2 dot 10^12 Q. $
Together with Section 5.5 this proves the lower bound, subject only to Lemma 6.

#panel[
  *Open question.* At $epsilon=n^(-3\/2)$, can unrestricted profiles be handled in $O(n^3)$ queries? The factor $sqrt(b)$ in (6) makes the lower bound lose its logarithm here. The upper bound still refines from weight $1\/(16n)$ down to $epsilon\/16$. These are limits of the two proofs. Neither establishes a change of rate at this precision.
]

#pagebreak()
= 7. A matrix that survives erasures

*Proof of Lemma 6.* We need directions that can modify one block even if $c$ global coordinates must stay fixed. We will choose sign columns that work simultaneously for every unit vector $u in RR^b$. Put $F(x)=min(1,abs(x))-abs(x)\/6$ and let $s$ be a vector of independent uniform signs.

== 7.1. Selecting columns
For $Z=chevron.l s,u chevron.r$, independence gives $EE Z^2=1$ and $EE Z^4=3-2 sum_i u_i^4 <=3$. We have
$ F(x) >= frac(x^2,2)-frac(x^4,16)-frac(1+x^2,12), quad "so" quad EE F(Z)>=7\/48. $
Indeed $abs(x)\/6<=(1+x^2)\/12$, and $x^2\/2-x^4\/16$ is bounded above by both one and $abs(x)$ on $abs(x)<=1$, and by one everywhere.

Let $s_1,dots,s_m$ be independent copies of $s$, and let $sigma_j$ be independent uniform signs. For a finite nonempty set $T$ of unit vectors put $X_j (u)=chevron.l s_j,u chevron.r$. Then
$ EE max_(u in T) sum_j (7\/48-F(X_j (u)))
  <= 2 EE max_(u in T) sum_j sigma_j F(X_j (u))
  <= 2 sqrt(m b). quad (8) $
For the first inequality replace $7\/48$ by the expectation of $F$ on an independent second sample and move its expectation outside the maximum. Exchanging each pair of samples independently preserves their law, so their differences can be multiplied by the signs. Bound the maximum of the difference by the sum of the two maxima, using symmetry.

For the second inequality, $F$ is 1-Lipschitz. Conditional on the columns and all other signs, the two maxima for the next sign have the form $max_u (h_u+F(x_u))$ and $max_u (h_u-F(x_u))$. At maximizers $u,v$ their sum is at most $h_u+h_v+abs(x_u-x_v)$, bounded by the sum of the corresponding maxima with $F(x)$ replaced by $x$. Repeat over the signs. Now use Cauchy–Schwarz and $EE norm(sum_j sigma_j s_j)_2^2=m b$.

Since $1000b<=m$, (8) gives a sample with mean $F$ at least $7\/48-2 sqrt(b\/m)>=1\/16$ throughout $T$. If every sign matrix failed somewhere on the sphere, take one failing witness per matrix for $T$. There are finitely many matrices. This contradicts the finite statement.

== 7.2. From projections to directions
Let $G$ consist of the selected columns and put $A=[G,-G]\/m$. Its row sums vanish. The linear penalty in $F$ gives $sum_j abs(X_j (u))<=6m$, hence $norm(A^top u)_1<=12$. Duality gives $norm(A w)_2<=12 norm(w)_infinity$, implying the required bound in the 1-norm.

After erasing any $c$ columns, the clipped sum on the first copy alone is at least $m\/16-c>=m\/32$. Thus for the surviving matrix $B$, $norm(B^top u)_1>=1\/32$ for every unit $u$. The image under $B$ of the coordinate box of radius 32 is compact and convex. Its support in any unit direction is $max_(norm(z)_infinity<=32) chevron.l u,B z chevron.r=32 norm(B^top u)_1>=1$. By separation this image contains the Euclidean unit ball. Take a preimage of $e_j$ and insert zeros at the erased coordinates. $square$
#pagebreak()
= 8. Formal statements and verification

The accompanying Lean 4 development proves the quantitative bounds for deterministic protocols. The lower bound quantifies over all functions of a history of real replies, including protocols with unbounded computation between queries. The upper bound constructs a query tree independent of the input profile and converts it to a history-based protocol.

#block(above:11pt,below:11pt)[
  #set text(size:10.9pt)
  #set par(justify:false)
  #table(columns:(1fr,1.17fr),inset:(x:7pt,y:5.6pt),stroke:(x:none,y:0.45pt+hair),fill:(x,y)=>if y==0 {faint},
    table.header([*Claim*],[*Lean declaration*]),
    [Theorem 1, minimum query budgets],[#raw("CakePrecision.sharp_bounds")],
    [Theorem 1, protocol and density guarantees],[#raw("CakeAudit.general_paper_bounds")],
    [Corollary 2 and the fixed exponent extension],[#raw("CakePrecision.high_precision_theta") \ #raw("CakePrecision.fixed_power")],
    [Endpoint and two-agent exception],[#raw("CakePrecision.cubic_endpoint") \ #raw("CakePrecision.half_free")],
    [Recursive protocol with a finite budget],[#raw("CakePrecision.Zoom.balanced")],
  )
]
The audit restates the bounds using a recursive test that spends one unit per query. At zero remaining budget an allocation must be returned. The test checks validity, existence of cut replies, success on every allowed reply, and the explicit fairness inequalities. For the lower bound one may require leftmost cuts and restrict inputs to strictly positive piecewise-constant densities with no uniform limit on the number of intervals.

*Reproduction.* Run #raw("./verify.sh") at the root of the accompanying repository. It builds the locked dependencies, prints statements and axioms, then replays the proof dependencies in an empty kernel environment. The only permitted axioms are propositional extensionality, classical choice and quotient soundness. The formalization imports the #link(moment)[moment-rounding library] from the cubic envy-free development for sparsification and weighted bisection. The Lean construction uses classical choice and establishes query budgets with free computation. The printed argument uses a shorter symmetrization proof of Lemma 6. Lean proves the same estimates by a finite contraction argument.

== Sources
#block[
  #set text(size:10.7pt)
  #set par(leading:0.5em,spacing:0.72em,justify:false)
  N. Alon and A. Graur. #link(ag)[Efficient Splitting of Necklaces]. ICALP, 2021.

  H. Aziz. #link(az)[A Deterministic Polynomial-Query Protocol for Envy-Free Cake Cutting]. 2026, Lemmas 10–11.

  H. Aziz et al. (contributors). #link(ef)[Tight Deterministic Bounds for Exact Envy-Free Cake Cutting]. Hexagon, version 3, 2026.

  J. Beck and T. Fiala. #link(bf)[“Integer-making” theorems]. Discrete Applied Mathematics, 1981.

  S. Brânzei and N. Nisan. #link(bn)[The Query Complexity of Cake Cutting]. NeurIPS, 2022. We cite the extended version.

  S. Even and A. Paz. #link(ep)[A note on cake cutting]. Discrete Applied Mathematics, 1984.

  A. Mehra and A. Psomas. #link(mp)[On Hierarchies of Fairness Notions in Cake Cutting: From Proportionality to Super Envy-Freeness]. NeurIPS, 2025, Theorems 2 and 6.

  A. D. Procaccia and J. Wang. #link(pw)[A Lower Bound for Equitable Cake Cutting]. EC, 2017, Theorem 3.1.
]
