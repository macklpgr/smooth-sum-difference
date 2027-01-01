# How smooth can a sum–difference construction be?

These modules extend the finite Lean supplement through the **continuous constructions in §§5–6**. All names below are in `Smooth`.

## Theorem 1, upper bounds

For any nonempty finite set of rational slopes $T$, both theorems in `RationalConstruction.lean` produce a real function continuous on $[0,1]$ with $F(0)=F(1)=0$.

- `relaxed_rational` gives $A(F)\le d(T)$ and $\omega_F(h)=O(h\log(2/h)L(1/h))$ for every real-valued $L$ nondecreasing on $[1,\infty)$ and tending to infinity. The proof only uses $L$ at sufficiently large arguments.
- `critical_rational` gives $A(F)<d(T)+\epsilon$ and $\omega_F(h)=O(h\log(2/h))$ for every $\epsilon>0$.

`rationalD` takes the infimum over finite sets of real pairs with more than one distinct first coordinate. `rationalUpper` takes the limsup of the maximum over slopes of the Shannon entropy of $\lfloor 2^n(F(x)+tx)\rfloor$ divided by $n\ln 2$. `massAt` uses Lebesgue measure on $[0,1)$, and `shannon` sums over integer bins in nats. `Modulus` quantifies over every sufficiently small positive $h$ and all pairs at distance at most $h$ in $[0,1]$.

For $T$ containing $u<t$, `critical_infimum_bounds` proves
$$
  1/2\le \inf_{\omega_F=O(h\log(2/h))} A(F)\le d(T)
$$
over continuous functions, without imposing endpoint values on the class. `half_le_d` recovers $d(T)\ge 1/2$. For all continuous $F$, `half_le_upper` and `upper_le_one` give $1/2\le A(F)\le1$ under the same two-slope hypothesis.

## Proof map

- **§5.** `Scheme.trap` bounds all descendants by allowing one parent mesh width of extra height per refinement. `Scheme.at_vertex`, `Scheme.on_cell` and `Scheme.uniform_polygon` identify the assigned vertices, the affine pieces and their uniform limit. `Scheme.continuous` and `Scheme.uniform_polygon` assume nondecreasing radices at least three, zero-preserving digits and $B_j\le j$ eventually.
- **§§5–6.** `bin_coding` allows each transcript a list of possible bins. `Scheme.entropy_bound` applies the released decoder to the limiting function. `Scheme.total_bill` uses the rare-slope count. `Scheme.all_scales` takes the first mesh finer than or equal to each dyadic precision.
- **§6.** `schedule` and `assemble` select digit maps and repetitions. `relaxed_construction` and `critical_construction` prove the integer versions. `scale_d` and `divide_entropy` justify clearing rational denominators for these upper bounds.
- **§1.** For continuous $F$ and any two real slopes $u<t$, `pair_lower` bounds the sum of their binned entropies below by $n\ln 2+\ln(t-u)-\ln 2$. For rational sets containing both slopes, `eventual_half` gives every lower bound strictly below $1/2$ at all sufficiently fine scales.

The general lower bound $A(F)\ge d(T)$, the weighted entropy lemma, the variation obstruction, the uniform critical gap and the little-oh row remain outside these proofs. In particular, equality in the relaxed row and critical nonattainment remain open in this formalization.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
