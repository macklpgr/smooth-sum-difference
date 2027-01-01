# How smooth can a sum–difference construction be?

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/smooth-sum-difference/releases/tag/v1.0.1)

For at least three distinct rational slopes we minimize the largest upper information dimension of the projections of a continuous graph with uniform input. At log-Lipschitz regularity the infimum equals the finite projection exponent, but no function attains it. For a fixed modulus constant the gap is uniform over all such functions, even for the liminf of the largest normalized projection entropy. Any unbounded nondecreasing relaxation allows attainment, while a little-oh improvement gives the larger optimum attained by a piecewise linear function.

## Changes since [v1.0.0](https://github.com/macklpgr/smooth-sum-difference/releases/tag/v1.0.0)

Corrected the conditional entropy statement to use the remaining input bits. Expanded the uniform gap and continuous construction arguments, with further references on weighted inequalities and earlier entropy equivalences.

## Scope and verification

The finite exponent for the three slopes $-1,0,1$ is the reciprocal of the restricted sum–difference exponent. Its exact value remains open.

The distinction between measures and sets matters even for the modulus $h\log(2/h)\log(2+\log(1/h))$ near zero. For these three slopes, a continuous function can attain the finite optimum below $2/3$ for the largest upper information dimension. By the companion [packing dimension paper](https://github.com/macklpgr/packing-thresholds), on every positive-measure input set at least one of the three projected sets has packing dimension at least $2/3$. The two proofs share a digit lemma.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean proves the digit lemma after integer-slope reduction and the finite mesh, slope, decoder and endpoint entropy estimates. The extension below adds the continuous constructions. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

For nonempty finite sets of rational slopes, Lean proves both construction bounds in Theorem 1. At log-Lipschitz regularity it gives $A(F)<d(T)+ε$ for every $ε>0$. Under each unbounded nondecreasing relaxation it gives $A(F)≤d(T)$. For at least two slopes it also proves the lower bound of one half. The general lower bound, variation obstruction and critical nonattainment remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote this preprint under Mack Grenfell’s direction. Gemini Neon reviewed an earlier draft. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/smooth-sum-difference/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0.

The [Lean code](lean/LICENSE) is available under MIT.
