# Quadratic momentum in the second Weyl algebra

[Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

**Samuil Petkov** · [Hexagon 2612.01605v1](https://hexagonmath.org/2612.01605v1) · [Lean sources](DC2Minimal/) · [Arithmetic checks](anc/)

The construction specifies a map on the four Weyl generators. To test it, first check the commutation relations and then ask whether the image contains each generator. The formal witness for non-surjectivity uses a generator that is moved by a symmetry fixing the image.

Inspect the [definition of the algebra](DC2Minimal/CanonicalWeylA2.lean), [the precise problem statements](DC2Minimal/Spec.lean) and the [witness and theorems](Solution.lean) together. The polynomial and Poisson statements have their own carriers and dimensions. Checking an identity after specialization alone would not establish non-surjectivity.

<!-- mathematical-illustration -->
## How can two different inputs give the same output when the Jacobian determinant is always one?

A determinant of one tells us that the map preserves volume to first order near each point. To undo the map everywhere, we also have to tell distant inputs apart. For the paper’s four-variable polynomial map, start at $(1,1,0,0)$. A symmetry sends it to $(-1,3,p_2,z_2)$, where $p_2$ and $z_2$ are the rational coordinates in the [coefficient data](anc/dc2_counterexample_pure_Q.json). All four outputs agree.

The paper credits Daniil Kiselev’s earlier Weyl algebra construction and studies a different one with all four operators quadratic in the momentum variables. Its key symmetry fixes the image while sending $x$ to $-x$ after allowing $x^{-1}$. That rules out recovering $x$ from the image. The collision below is the corresponding phenomenon for the classical polynomial map.

![Two inputs with opposite first coordinates move in opposite momentum directions while their four polynomial outputs coincide throughout.](docs/intuition/motion.gif)

The animation follows $(1,1,t,0)$ and $(-1,3,p_2-t,z_2)$, checking equality exactly on these lines and rounding the displayed values. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## What the proof covers

The Lean construction uses a quotient presentation over a characteristic-zero field. The statement about a skew field takes an extending involution as a hypothesis. The comparison with linear momentum has a particular degree pattern. It does not settle minimality under every degree measure or the two-variable Jacobian problem. Independent assessment of the problem definitions and the map is especially important here.

## Rebuild and inspect the proof

Install Git and [Elan](https://github.com/leanprover/elan). Run the following in a fresh checkout. A short checkout path helps on Windows. The toolchain is Lean 4.36.0 and the [dependency manifest](lake-manifest.json) pins [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

~~~sh
lake exe cache get
lake build Solution
lake env lean DC2Minimal/VerifyAxioms.lean
~~~

[Solution.lean](Solution.lean) imports the proof library. The [audit](DC2Minimal/VerifyAxioms.lean) has 81 probes. Check each report for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The exported statements can have substantive mathematical hypotheses even when the reports contain only standard axioms.

## Reproduce the supporting calculations

Use a fresh Python 3 environment with assertions enabled. Some checks are computationally intensive.

~~~sh
python -I anc/verify_dc2_counterexamples.py
~~~

The integer and rational coefficient checks inspect the explicit polynomials, Weyl commutators and identities of the map.

## Errata and deviations

[The coverage note](docs/ERRATA-AND-DEVIATIONS.md) records one scope comparison and no verified source errata.

## Attribution and reuse

Cite Samuil Petkov, [the preprint and its disclosure](https://hexagonmath.org/2612.01605v1) and the commit used. This public snapshot contains the proof sources and excludes the separate exercise statements with proof holes. The Lean project retains its [Apache 2.0 license](LICENSE). The deposited ancillary material is reproduced under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper reports substantial AI assistance.
