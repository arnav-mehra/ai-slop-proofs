# AI Slop Proofs

## High-precision cake cutting

[**The query complexity of high-precision cake cutting**](paper/high-precision-cake-cutting.pdf) gives the prior bounds, the recursive algorithm and both proofs. Section 8 maps the claims to the Lean declarations. [Typst source](paper/high-precision-cake-cutting.typ)

For every integer $n \ge 2$ and real $0 < \varepsilon \le n^{-2}$, the deterministic Robertson–Webb query complexities of **additive ε-perfection** and **additive ε-perfection with exact proportionality** satisfy

$$
\frac{n^3 \log(1/\varepsilon)}{8\cdot 10^{12}}
\le Q_{\rm perf}(n,\varepsilon)
\le Q_{\rm prop}(n,\varepsilon)
\le 180 n^3 \log(1/\varepsilon).
$$

The paper writes $Q_{\rm both}$ for the quantity called $Q_{\rm prop}$ here. The constants are deliberately loose. [The main Lean theorem](CakePrecision/Results.lean#L50) is `CakePrecision.high_precision_theta`. Its only hypotheses concern $n$ and $\varepsilon$. The logarithm is natural.

This includes **two agents with unrestricted cuts**. Both problems then have query complexity $\Theta(\log(1/\varepsilon))$ for $0<\varepsilon\le 1/4$. The [two-agent construction](CakePrecision/Pair.lean) uses a weighted difference of two valuations to track the mass of a bundle. For one agent the entire cake can be assigned without a query.

### What is being counted?

The cake is $[0,1]$. Each agent has a normalized nonatomic Borel measure. A deterministic protocol sees the chronological list of answers and chooses an interval evaluation, a cut from a specified start at a specified value, or a final allocation. Each query addresses one agent. Computation between queries is free. The output must be a complete partition into finite unions of intervals. The number and locations of its endpoints are unrestricted.

Every agent $i$ must value **every** bundle $X_j$ within $\varepsilon$ of $1/n$. For $Q_{\rm prop}$ the agent must also value $X_i$ at least $1/n$. Both requirements appear in [Inputs.lean](CakePrecision/Inputs.lean). Exact envy-freeness is a separate question.

The upper bound works for every legal cut reply. The lower bound already holds when all cut replies are unique. See [History.lean](CakePrecision/History.lean) for the protocol specification and [Termination.lean](CakePrecision/Termination.lean) for the termination and leftmost-cut checks. The theorem concerns existence and worst-case queries. The upper construction uses classical choice and does not provide an executable algorithm.

### Checking the model

The [specification audit](AUDIT.md) restates both bounds using an explicit query budget and the leftmost-cut rule. It also proves that the lower bound holds even for **strictly positive piecewise-constant densities**, with no fixed limit on the number of density intervals. See [the direct statement](Audit.lean#L221) and [the density theorem](Audit.lean#L365).

### Wider precision range

For $n\ge 2$, $0 < \varepsilon \le 1/n$ and $\varepsilon<1/2$, [the sharp bounds theorem](CakePrecision/Endpoint.lean#L47) proves

$$
\frac{n^3}{2\cdot10^{12}}\left(1+\max\left(0,\log\frac{1}{n^{3/2}\varepsilon}\right)\right)
\le Q_{\rm perf} \le Q_{\rm prop}
\le n^3\left(133+16\log\frac{1}{n\varepsilon}\right).
$$

At $\varepsilon=1/n$ the [cubic endpoint theorem](CakePrecision/Endpoint.lean#L62) gives $n^3/(2\cdot10^{12}) \le Q_{\rm perf}\le Q_{\rm prop}<129n^3$ for $n\ge 3$. For $n=2$, $\varepsilon=1/2$, [perfection alone costs zero queries](CakePrecision/Endpoint.lean#L78).

For every fixed $\alpha>3/2$, [both rates match](CakePrecision/Endpoint.lean#L101) for $0<\varepsilon\le n^{-\alpha}$, with constants depending on $\alpha$. At $\varepsilon=n^{-3/2}$ the unrestricted bounds still run from $\Omega(n^3)$ to $O(n^3\log n)$. The theorem `attained` proves that both minima used in the statement are attained.

### Verify locally

Install [Elan](https://github.com/leanprover/elan) and Git. From this directory run

```sh
./verify.sh
```

The first run fetches Lean 4.36.0, the locked dependencies, and the mathlib binary cache. Allow several gigabytes of disk space. The script builds the library, prints the theorem statements and relevant definitions with [Check.lean](Check.lean), and runs [Replay.lean](Replay.lean). The replay collects the dependency closure of seventeen results from the main development and four audit results, rejects nonstandard axioms and unsafe or partial declarations, and checks their proof terms in an initially empty Lean kernel environment. Its axiom allowlist consists of `propext`, `Classical.choice`, and `Quot.sound`.

The verification establishes the formal statements. It does not establish research priority or substitute for review of the modeling choices. The [proof guide](PROOF.md) describes the main ideas and the changes from the informal argument.

### Dependencies and credit

This AI-assisted formalization imports the [Lean project accompanying *Tight Deterministic Bounds for Exact Envy-Free Cake Cutting*](https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop/tree/480925fa8f2acbafdc7b56118721337415340ef8/cubic_cake_cutting/lean). Its [paper](https://hexagonmath.org/2612.00180v3) credits Haris Aziz, Simina Brânzei, Alireza Farhadi, MohammadTaghi Hajiaghayi, Simon Mackenzie, Ariel D. Procaccia, Alexandros Psomas, Prasanna Ramakrishnan, Nisarg Shah, Mashbat Suzuki and Qilin Ye as contributors.

We use their measure and query definitions, query-tree calculus, moment-rounding theorem and chart-cutting subroutine. The dependency is pinned by commit in [lakefile.toml](lakefile.toml). The replay follows the same kernel-checking approach as that project. The upper bound also draws on [Alon and Graur's measure-splitting work](https://arxiv.org/abs/2006.16613) and [Mehra and Psomas's work on fairness hierarchies](https://arxiv.org/abs/2506.12950).
