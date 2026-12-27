# Proof guide

[Endpoint.lean](CakePrecision/Endpoint.lean) gives the refined bound and cubic endpoint. [Results.lean](CakePrecision/Results.lean) gives the uniform high-precision estimate and proves existence of minimizers. The proof separates the valuation argument from a numerical count. The central quantity is the number of dyadic scales at which a bundle's auxiliary mass is far from an integer.

The main theorem holds for every $n\ge 2$. Sections 2–5 give the many-block proof for $n\ge 3000$. Section 6 shows how a single block suffices for $2\le n<3000$. Both proofs use the same score, splitting rule and treatment of arbitrary output endpoints.

## 1. A charge for approximating one third

For $k$ scales, [Digits.lean](CakePrecision/Digits.lean) uses

$$
S_k(x)=\sum_{t=0}^{k-1}\operatorname{dist}(2^t x,\mathbb Z).
$$

This score is subadditive and unchanged by sign. It vanishes on integers, is at most one on a power of two, and equals $k/3$ at $1/3$. Consequently

$$
k/3\le S_k(x)+(2^k-1)|x-1/3|.
$$

A positive number has a relative $1/128$ approximation with score at most eight at every depth. On splitting an interval of mass $p$ into masses $u,p-u$, subadditivity gives a score increase of at most $2 S_k(u)$. This accounts for all future descendants of the two pieces without tracing individual binary digits.

## 2. A matrix that survives protected coordinates

For $n\ge 3000$, write $m=\lfloor n/3\rfloor$, $g=2m$, $b=\lfloor m/1000\rfloor$ and $c=\lfloor m/32\rfloor$. There are $b$ local roles, each uniform on a separate block of length $1/b$, and $g$ global roles. Extra agents can repeat roles.

We need a $b\times g$ matrix $A$ whose row sums vanish. For every set of at most $c$ protected coordinates and any block $j$, there must be a vector $z$ vanishing on that set, with $\|z\|_\infty\le32$ and $Az=e_j$. We also need $\|Aw\|_1\le12\sqrt b\|w\|_\infty$.

The Lean proof uses finite random signs. For a uniform sign vector $s$ and a Euclidean unit vector $u$, the variable $Z=\langle s,u\rangle$ has second moment one and fourth moment at most three. The single test function

$$
f(x)=\min(1,|x|)-|x|/6
\quad\text{satisfies}\quad
f(x)\ge x^2/2-x^4/16-(1+x^2)/12.
$$

Its expectation is at least $7/48$. [Signs.lean](CakePrecision/Signs.lean) checks these estimates. [Sample.lean](CakePrecision/Sample.lean) proves a finite contraction inequality by pairing two independent sign draws and applying the Lipschitz bound for $f$. For any finite family of unit vectors it selects $m$ sign columns so the maximum cumulative shortfall below $7m/48$ is at most $m/32+32b$. Because $1000b\le m$, the resulting empirical mean of $f$ is at least $1/16$.

Why does this suffice for the entire sphere? If every candidate matrix failed, choose one failing unit vector for each candidate. There are only finitely many candidates. Applying the selection lemma to those witnesses gives a contradiction.

For the selected columns $G$, take $A=[G,-G]/m$. The clipped term loses at most $1/32$ under erasure of $c$ columns from the first copy. The linear penalty bounds the unclipped mean absolute projection by six. [Embedding.lean](CakePrecision/Embedding.lean) proves the resulting dual bounds and [Directions.lean](CakePrecision/Directions.lean) uses convex separation to produce $z$. This proves exactly the projection inequality used below. A Euclidean operator-norm estimate is unnecessary.

## 3. What a query can change

Use an internal tolerance $\eta$ and put $D=n\sqrt n\,\eta$, $\theta=D^{1/16}$, $a=nb/3$ and $\lambda=\theta^4/64$. For the precision argument choose $k\ge12$ with $2^k\theta\le1$.

Each block starts with cells of normalized length $p=a|I|$ equal to one, plus at most one shorter cell. Each cell carries global densities $f_i$ and scalar density $r$, initially all one. On a cell in block $j$ the invariant is $Af=\lambda(r-1)e_j$. Its auxiliary mass is $pr$.

Record the queried global agent and each interior endpoint. Upon accumulating $c$ records, split at a median record and discard boundary records. Each child inherits at most $c/2$ records. Use a direction $z$ vanishing on the recorded agents to change the scalar mass of the shorter child by a small amount, compensating on the other. The adjustment preserves every global mass on the parent. It preserves the entire density there for each recorded agent.

[Envelope.lean](CakePrecision/Envelope.lean) controls a path of refinements by a witness $F$ with

$$
1\le F,\quad r\le F,\quad \theta F\le1,\quad F^{64}p\le1,
\quad |f_i-1|\le\theta(F-1)/2.
$$

In particular all global densities stay between $1/2$ and $3/2$. For shorter length $x\ge\theta^{64}$, round the mass $rx$ using Section 1. Each child of length $s$ updates its witness by the factor $1+x/(128s)$. For $x<\theta^{64}$ the transfer already has mass at most $\theta^{63}$ and needs no adjustment. [Split.lean](CakePrecision/Split.lean) and [MatrixStep.lean](CakePrecision/MatrixStep.lean) check the update.

For a cell with $d$ records, charge $c S_k(pr)+16\max(2d-c,0)$. Each endpoint increases the total charge by at most 32. At the median split, the lost record credit pays for the score increase. [Record.lean](CakePrecision/Record.lean) and [Arena.lean](CakePrecision/Arena.lean) also verify that processing the first endpoint preserves the acting agent's values at all possible second endpoints.

## 4. Real inputs and arbitrary output endpoints

[Inputs.lean](CakePrecision/Inputs.lean) realizes the board as normalized nonatomic measures on the unit interval. A compatible measure agrees on the required cumulative readings. [Run.lean](CakePrecision/Run.lean) and [Unique.lean](CakePrecision/Unique.lean) show why the protocol has to return one allocation valid for a whole family of such measures.

For a history-based protocol, mix every input measure with an $\varepsilon$ fraction of uniform measure. All cut answers become unique. Removing that mixture changes any bundle's value by at most $\varepsilon$, so the internal tolerance can be $\eta=2\varepsilon$. This loss affects only constants.

Color each final cell by one output label occupying positive length there. For any fixed label, a mixed cell contains positive length both inside and outside that label. For each global role, move its mass in every mixed cell where it has no record entirely inside the label, or entirely outside. These two inputs agree on the transcript. Their possible values for the label differ by at most $2\eta$. Each mixed cell is missing at least half the global roles, whose original densities were at least $1/2$. Thus the total mixed length per label is at most $8\eta$. See [Geometry.lean](CakePrecision/Geometry.lean).

For the union of cells of one color, the length deviations across blocks sum to at most $9\eta$ and every global value deviates from $1/n$ by at most $13\eta$. Applying $A$ gives total projected error at most $156\sqrt b\,\eta$. The scalar projection identity recovers one auxiliary mass for each block and color. The target is $a/(nb)=1/3$. The bound in [Readout.lean](CakePrecision/Readout.lean) gives total absolute auxiliary error at most $b/2^k$ per color.

## 5. Paying for all the digits

Section 1 now requires at least $bk/4$ score per color. Merging cells never increases the score. The initial total charge is at most $bck/2$ from the remainder cells. Each query increases it by at most 64. [Lower.lean](CakePrecision/Lower.lean) obtains $n^3k\le442368000q$ under the precision condition.

For the baseline bound, [Baseline.lean](CakePrecision/Baseline.lean) starts with one cell per block and at depth zero counts cells in place of digit scores. The local cap bounds the length assigned to one label in one cell by $3/(nb)$ when $n\eta\le2$. Combining this with the mixed-length estimate gives $nb\sum_I |I|^2\le51$. Cauchy–Schwarz forces at least $nb/51$ cells. The median charge then yields the cubic bound even when no useful dyadic scale is available.

## 6. One block and two agents

When $2\le n<3000$, the formula for $b$ above would give zero blocks. [Pair.lean](CakePrecision/Pair.lean) instead sets $b=c=1$, $g=2$ and $a=n/3$. Both agents start uniform, and additional agents can repeat either role. There is no local agent. With $f_0,f_1$ the two densities and $r$ the auxiliary density, maintain

$$
\lambda r=(1+\lambda)f_0-f_1.
$$

This holds initially since all three densities equal one. To change $r$ by $u$ while preserving agent 0's density, change $f_1$ by $-\lambda u$. To preserve agent 1, change $f_0$ by $\lambda u/(1+\lambda)$. A compensating change on the sibling conserves both parent masses. The directions have norm at most one, so the envelope in Section 3 applies. Each interior endpoint triggers a split, leaving no records inside the children.

After coloring the cells as in Section 4, let $v_0,v_1$ be the values of one color. Its auxiliary mass is $m=a((1+\lambda)v_0-v_1)/\lambda$. Both values are within $13\eta$ of $1/n$, so $|m-1/3|\le 39a\eta/\lambda$. At the selected depth, $2^k|m-1/3|\le1$. This recovers the target without measuring the length of the bundle.

For $k\ge24$ each bundle needs score at least $k/3-1\ge7k/24$. The initial remainder contributes at most $k/2$, so even at $n=2$ the net increase is at least $nk/24$. Each query contributes at most 64. Thus $nk\le1536q$, and $n^2<3000^2$ absorbs the remaining factor in the uniform bound.

For moderate precision, [every agent must be queried](CakePrecision/Pair.lean#L155) on the uniform profile whenever $1/n+\varepsilon<1$. An unqueried agent could concentrate almost all value on a positive-length output piece and retain a small uniform component. Every reply stays valid, but the piece now exceeds the allowed value. Thus $q\ge n$. The [combined estimate](CakePrecision/Pair.lean#L212) uses this bound when $\log(1/(n^{3/2}\varepsilon))\le384$ and the score argument otherwise.

## 7. Balanced recursion and the cubic endpoint

The paper uses the following protocol. [Trays.lean](CakePrecision/Trays.lean) represents disjoint interval lists with all their public readings. A weighted median of half-value marks splits a cell's total value $W=\sum_i V_i$ into two weights in $[W/4,3W/4]$. [Grid.lean](CakePrecision/Grid.lean) applies this to every cell above $H=1/(16n)$. Every new cell has weight greater than $H/4$, allowing at most $64n^2$ cells and a budget of $128n^3$ queries for initialization.

[Float rounding](CakePrecision/Floating.lean) starts with a fractional binary choice on each cell of weight at most $h$. For $f$ active cells the agent rows whose active coefficients sum to more than $h$ number fewer than $f$. Sparsify those rows exactly, freeze integral cells, and recurse. On the other rows both the desired and final values on the active cells lie in $[0,h]$. Thus the final error is at most $h$ per row.

[Refine.lean](CakePrecision/Refine.lean) first keeps every row exact, leaving at most $n$ active cells. Bisect those and inherit the fractions. After $J=\lceil 4\log(1/(n\varepsilon))\rceil$ rounds each remaining active cell has weight at most $\varepsilon/16$. Round it with the other active cells using the preceding lemma. One such binary selection costs at most $2Jn^2$ queries.

[Shares.lean](CakePrecision/Shares.lean) uses two selections in sequence. For a group of size $k$ and child sizes $a,b$ put $\beta=n\varepsilon/8$, $p=(a-\beta)/k$ and $q=(b-\beta)/k$. Select fraction $p$ of the parent and then fraction $q/(1-p)$ of the complement. Both bases have error at most $\varepsilon/8$. [Fronts.lean](CakePrecision/Fronts.lean) takes the $a$-th earliest mark on the reserve, spending at most $2n$ queries. [Divide.lean](CakePrecision/Divide.lean) proves that each member of a child of size $s$ values its piece at least $s/n$. For all observers the deviation from $s/n$ is at most $(2/3+5/16)\varepsilon$.

[Balanced.lean](CakePrecision/Balanced.lean) recurses to obtain the joint guarantee with a budget of

$$
128n^3+(n-1)(4Jn^2+2n)<(129+4J)n^3.
$$

[Endpoint.lean](CakePrecision/Endpoint.lean) takes $J=0$ at $\varepsilon=1/n$ and combines the general estimate with the lower proof. It also covers the zero-query perfection exception at $n=2$, $\varepsilon=1/2$.

## 8. Earlier simultaneous rounding protocol

The original high-precision theorem also has an independent upper proof using simultaneous rounding.

[Bases.lean](CakePrecision/Bases.lean) invokes the pinned library's moment-rounding theorem with $n^2$ moments, one per reader and base label. Give each base the rate $1/n-\varepsilon/(2n)$ and put the remaining rate in a reserve. Rounding within $\varepsilon/(2n)$ ensures every agent values every base between $1/n-\varepsilon/n$ and $1/n$. The output records public values of the reserve components.

[Reserve.lean](CakePrecision/Reserve.lean) asks each remaining agent to mark a prefix of the reserve worth its deficit for the next base. The chart-cut subroutine costs at most three queries per mark. The earliest marker wins that base and prefix. For every other remaining agent the removed reserve is worth at most its deficit for this base. Thus the remaining reserve still covers the sum of its remaining deficits. The last agent takes everything left.

[Awards.lean](CakePrecision/Awards.lean) proves completeness, disjointness and proportionality. Each bundle contains a base. Summing the lower bounds for the other bundles gives the desired upper bound for any one bundle. [Upper.lean](CakePrecision/Upper.lean) combines the budgets to get

$$
12n^3\bigl(1+\lceil\log(4n^4/\varepsilon)\rceil\bigr)+3n^2.
$$

Finally [Rates.lean](CakePrecision/Rates.lean) and [Pair.lean](CakePrecision/Pair.lean) choose the number of scales and convert the finite bounds to natural logarithms. For $\varepsilon\le n^{-2}$, the precision term $\log(1/(n^{3/2}\varepsilon))$ is at least one quarter of $\log(1/\varepsilon)$.
