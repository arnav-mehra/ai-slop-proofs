# Cake-cutting theorem audit

[Audit.lean](Audit.lean) checks the [high-precision theorem](CakePrecision/Results.lean) and [refined bounds](CakePrecision/Endpoint.lean) against the allocation, query, and fairness definitions in [Mehra and Psomas, §2](https://arxiv.org/pdf/2506.12950#page=6). It restates the guarantees in terms of individual protocols and an explicit budget for each run. The proofs reuse the numerical estimates from the main development.

## Verdict

For integers $n\ge 2$ and real $0<\varepsilon\le n^{-2}$, the worst-case deterministic Robertson–Webb query complexities satisfy

$$
\frac{n^3\log(1/\varepsilon)}{8\cdot10^{12}}\le Q_{\mathrm{perf}}\le
Q_{\mathrm{prop}}\le180n^3\log(1/\varepsilon).
$$

Here $Q_{\mathrm{prop}}$ requires exact proportionality in addition to additive $\varepsilon$-perfection. The two minima have the same asymptotic order. Exact equality of the minima does not follow. The theorem does not settle exact envy-freeness, HCR-n, randomized protocols, or the cost of computation between queries. At $\varepsilon=1/n$, the joint upper bound is strictly below $129n^3$ and the lower bound is cubic for $n\ge 3$. The bounds still differ by a logarithmic factor at $\varepsilon=n^{-3/2}$.

## Checks

- [The specification](Audit.lean#L14) uses normalized nonatomic Borel measures on the unit interval. Every output covers the whole cake with disjoint bundles. Each admits a finite representation by mutually disjoint intervals. Each agent's value for each bundle lies between $1/n-\varepsilon$ and $1/n+\varepsilon$. The additional proportionality test is exactly $V_i(X_i)\ge1/n$.
- [The recursive query test](Audit.lean#L89) spends one unit for an evaluation or cut. Zero fuel requires immediate successful output. Every query must be valid. Each cut must have a reply, and every allowed reply must succeed. The first Boolean selects leftmost cuts when true. The second adds proportionality when true. Feasible cut targets are required, as the requested point would otherwise be undefined.
- [The direct theorem](Audit.lean#L221) quantifies over every deterministic function of the answer history for the lower bound. For the upper bound it chooses one function before the valuation profile is supplied. This removes both minima from the statement. The original [attainment theorem](CakePrecision/Results.lean#L29) separately proves feasibility at both minima. The upper bound gives classical existence with free computation.
- [The two-agent construction](CakePrecision/Pair.lean) uses only two global roles. The [coverage condition](CakePrecision/Run.lean#L9) allows the proof to ignore an unused local role. The protocol still has to satisfy the same fairness test for every actual agent. In particular, the proof assumes no extra agent who reports lengths.
- [The density test](Audit.lean#L365) proves the lower bound even for strictly positive piecewise-constant densities with no fixed limit on the number of intervals. To reproduce a finite transcript, partition the cake at all relevant boundaries and use the original mass divided by length on each cell. This preserves the queries and can also preserve the value of any one output bundle. Positive densities make all cut answers unique. The upper proof separately constructs a least answer even when a value is constant across a range of cut points.
- [The wider range](Audit.lean#L379) is checked directly for $n\ge 2$, $0<\varepsilon\le 1/n$ and $\varepsilon<1/2$. The explicit upper budget there is $n^3(133+16\log(1/(n\varepsilon)))$. The last condition excludes exactly the two-agent case with $\varepsilon=1/2$, where perfection alone has a zero-query solution.
- [The input existence proof](Audit.lean#L372) supplies a normalized profile of uniform densities for every population size.

## How the refined protocol is checked

[Balanced.lean](CakePrecision/Balanced.lean) constructs one query tree from public parameters. A group carries the two inequalities from the paper for its current piece. The first quantifies over all original agents and the second over the current recipients. Both are maintained until the group is a singleton. [Fronts.lean](CakePrecision/Fronts.lean) proves prefix comparability and cut validity even with flat cumulative values. [Endpoint.lean](CakePrecision/Endpoint.lean) converts the tree budget into the real-valued upper bound and proves the endpoint separately with zero refinement rounds.

The manuscript's notation for the joint guarantee is $Q_{\rm both}$. In the code this minimum is called Qprop and its postcondition is Fair. The audit uses the Boolean value true for the proportionality flag in the upper bound and false in the lower bound.

## Reproduce

Run [the verification script](verify.sh) from the repository root with Elan and Git installed.

```sh
./verify.sh
```

[Check.lean](Check.lean) prints the definitions, theorem statements, and their axioms. [Replay.lean](Replay.lean) checks the main results and all four audit statements together in an initially empty kernel environment. Look for `Verified CakeAudit.paper_bounds`, `Verified CakeAudit.density_lower`, `Verified CakeAudit.general_paper_bounds`, and `Verified CakeAudit.nonempty_inputs` in the output.
