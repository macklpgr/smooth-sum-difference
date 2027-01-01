# How smooth can a sum–difference construction be?

Lean verification of the full digit lemma in §4 and the finite construction and endpoint coding bounds in §§5–6. All declarations are in the `Smooth` namespace.

## Filling every digit

For a nonempty finite set of **integer** slopes $T$, let $D$ count distinct first coordinates of a finite set of real pairs and let $M$ be the maximum number of distinct $y+tx$ over $t\in T$. The definition `d T` takes the infimum of $\log M/\log D$ over all such sets with $D>1$.

**`Digits.lean` · `digits`** proves that for every $\epsilon>0$ and every natural cutoff $L$, there is a radix $B>L$ and a total map $g:\mathrm{Fin}\,B\to\mathrm{Fin}\,B$ with $g(0)=0$ and

$$
\#\{g(i)+ti:0\le i<B\}\le B^{d(T)+\epsilon}
\qquad(t\in T).
$$

The projections are counted in the integers, including for negative slopes. The proof selects one pair per first coordinate and amplifies by Cartesian powers before rounding.

- **`Counting.lean`** replaces the random circle map with finite counting. With $B=8D$, some multiplier modulo a sufficiently large prime leaves at least half the inputs collision-free after reduction modulo $B$. Greedy shifts cover all digits when $15^n B<16^n$.
- **`Transfer.lean` · `fill`** scales and rounds the real configuration, selects the prime, applies the covering argument and resets the height at zero. For $D$ distinct inputs and $m_t$ original projected values the resulting bound is $m_t(2|t|+5)^3 n+1$. The same map works for every integer $t$. In `digits`, a linear number of shifts in the power length suffices.

## Finite construction

Use nondecreasing radices $B_j\ge3$ for $j\ge1$ and zero-preserving digit maps. Refinements start at $j=1$. The unused index zero can have radix 1. At level $j$, the uniform distribution is on the $P_j=\prod_{i=1}^j B_i$ cells.

| Source | Checked statements |
| --- | --- |
| `Slopes.lean` | `grid_bound` and `grid_mass` give $\lvert v_j\rvert\le jB_j^4$ and $\mathbb E\lvert v_j\rvert\le jB_j$. By `rare_linear` and `rare_large`, the linear branch has frequency at most $1/B_j^2$ and $\lvert v_j\rvert >B_j$ has frequency at most $1/B_j+1/B_j^2$. These are finite counts with denominators cleared. |
| `Mesh.lean` | `grid_index` enumerates the mesh exactly once. `preserve`, `boundary` and `grid_nodes` establish consistency of shared vertices and both zero endpoints. `vertex_error` bounds deviation from the preceding linear interpolant at all new vertices by $(1+jB_j^4)/P_j$ after rescaling. |
| `Decoder.lean` | `decode_grid` proves that every cell has a transcript recovering its projected left endpoint in mesh units. Low steps send a projected digit. High steps send the digit and include a slope only at the start of a high run. |
| `Entropy.lean` | `endpoint_entropy` bounds the Shannon entropy of that integer endpoint by the mean path cost. `coding` proves the finite coding inequality directly from the logarithm bound. |

At step $j$ the cost is $\log(2n_j)$, where $n_j$ is the projected digit count when $|v_{j-1}|\le B_j$ and $B_j(2(B_j^2+B_j)+2)$ otherwise. The factor two pays for the flag. The high alphabet allows an optional slope. No independence of messages is assumed. Logs in Lean are natural, so division by $\log 2$ converts the entropy bound to bits.

## Scope and dependencies

The construction estimates accept arbitrary digit maps under the indicated hypotheses. The digit lemma separately proves availability at arbitrarily large scales. There are no assumed paper lemmas. The main declarations print their dependencies with `#print axioms`. Only Lean's standard `propext`, `Classical.choice` and `Quot.sound` occur.

The rational-to-integer slope reduction, the entropy and variation obstruction, continuous limit, modulus estimates beyond the vertex bound, choice of a radix schedule and passage to information dimension remain outside this verification. In particular, the endpoint entropy is for a finite grid, before binning the limiting function.

## Replay

Use Lean **4.37.1** with mathlib **58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf** and its dependencies already built for that toolchain. Supply the absolute path to the parent packages directory containing `mathlib`.

```sh
./replay.sh "$PACKAGES"
```

The script uses the standard elan toolchain location. Set `LEAN_BIN` to an installed Lean executable if needed. It checks the Lean version and relies on the supplied mathlib build for the revision. It runs each module sequentially with `nice -n 10`, `-j1` and `-DwarningAsError=true`, then removes its temporary build directory. It does not invoke Lake or download packages.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
