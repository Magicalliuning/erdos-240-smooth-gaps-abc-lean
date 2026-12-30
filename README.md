# Erdős Problem 240 (Finite-Prime Smooth-Number Gaps) via the `abc` Conjecture

Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization of the finite-prime smooth-number gap divergence theorem (Pólya 1918): for every finite nonempty set $P$ of primes, letting $a_0 < a_1 < \cdots$ denote the positive integers all of whose prime factors lie in $P$,

$$\lim_{i \to \infty} (a_{i+1} - a_i) = \infty,$$

matching the exact verbatim statement `Erdos240.erdos_240.variants.finite` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/240.lean).

## Upstream Dependency & Conventions

Following the [`~drew/bridges/`](https://math.mit.edu/~drew/bridges/) convention:
- `Erdos240SmoothGaps/Upstream.lean` states the verbatim MIT-verified `Statements.abc` from [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, independently audited PASS at [`https://math.mit.edu/~drew/abc-lean/`](https://math.mit.edu/~drew/abc-lean/)) as an explicit `Prop` hypothesis (`AbcStatement`).
- The repository depends **only on Mathlib**, introduces **zero custom `axiom`s**, and contains zero `sorry`, `admit`, or `native_decide`.

## Main Results

1. **`Erdos240SmoothGaps.smooth_gap_power_lower_bound`**: Quantitative power lower bound — there exists $C > 0$ (depending only on $P$ and the `abc` constant for $\varepsilon = 1/2$) such that $a_P(i) \le C \cdot (a_P(i + 1) - a_P(i))^{3/2}$ for all $i \in \mathbb{N}$.
2. **`Erdos240SmoothGaps.erdos_240_variants_finite`** (re-checked verbatim as **`Audit.erdos_240_variants_finite`**): `Filter.Tendsto (fun i ↦ a P (i + 1) - a P i) Filter.atTop Filter.atTop` for every finite nonempty set $P$ of primes.

## Proof Outline

For each $i$, write $d = \gcd(a_P(i), a_P(i+1))$, $u = a_P(i) / d$, $v = a_P(i+1) / d$, and $g = v - u$. Then $u + g = v$ with $\gcd(u, g) = 1$, and every prime dividing $u v$ lies in $P$, so $\operatorname{rad}(u g v) \le (\prod_{p \in P} p) \cdot g$. Applying `AbcStatement` with $\varepsilon = 1/2$ gives $v \le C \cdot g^{3/2}$, whence $a_P(i) < a_P(i+1) = d v \le C \cdot d^{3/2} g^{3/2} = C \cdot (a_P(i+1) - a_P(i))^{3/2}$. Since $a_P(i) \to \infty$, the consecutive gaps diverge to $\infty$.

## Verification

Run `./replay.sh` (or `lake build Erdos240SmoothGaps Audit && lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Audit.lean`). All exported theorems pass `#guard_msgs in #print axioms` with strictly `[propext, Classical.choice, Quot.sound]`.
