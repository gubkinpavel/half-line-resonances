# Resonance sets and the logarithmic strip on the half-line

This is a Lean 4 formalization of the results of the manuscript [Resonance sets and the logarithmic strip for Schrödinger operators on the half-line](resonances_half_line.pdf) by Yurii Belov and Pavel Gubkin.

**Status.** All 26 statements are proved, without `sorry` and without axioms other than `propext`, `Classical.choice` and `Quot.sound`. The formalization covers every proof of the manuscript, including both proofs of Theorem 1.2.

Let $`q\in L^2(\mathbb R_+)`$ be real with compact support, and let $`\psi(x,z)`$ be the solution of $`-\psi''+q\psi=z^2\psi`$ that equals $`e^{izx}`$ for large $`x`$. The resonances of $`-\frac{d^2}{dx^2}+q`$ are the zeros of the Jost function $`w(z)=\psi(0,z)`$ in the open lower half-plane. For a multiset $`\Lambda`$ put

```math
P_\Lambda(x)=\sum_{\lambda\in\Lambda}\frac{|\operatorname{Im}\lambda|}{|x-\lambda|^2}.
```

The main results, for operators without eigenvalues, are:

- a characterization of the resonance sets in terms of the function $`P_\Gamma`$;
- a multiset $`\Lambda`$ is contained in a resonance set if and only if $`P_\Lambda`$ is bounded and $`\Lambda`$ is disjoint from a logarithmic strip $`-\operatorname{Im}z\lt c\log(e+|z|)`$;
- if $`q`$ is supported on $`[0,1]`$, then $`-\operatorname{Im}z-\frac12\log|z|-\frac14\log\log|z|\to\infty`$ along the resonances, and the divergence can be arbitrarily slow on a subsequence.

The Lean statements are in [`Challenge.lean`](Challenge.lean). The proofs are in [`Solution.lean`](Solution.lean) and the library [`HalfLine/`](HalfLine).

## Statements

| Manuscript | Lean (`Challenge.lean`) |
|---|---|
| Definition of the Jost function, eigenvalues | `jostFunction_spec`, `isEigenvalue_iff`, `noEigenvalues_iff` |
| Theorem A (Korotyaev) | `jost_iff`, `jost_iff_eigen`, `jost_injective`, `jost_type` |
| Lemma 3.1 | `phase_derivative` |
| Theorem 1.1 | `full_iff`, `full_unique` |
| Remark in Section 3.2, Corollary 3.2 | `resonances_infinite`, `full_of_simple` |
| Theorem 1.2 | `incl_iff`, `incl_length` |
| Section 5, second proof of Theorem 1.2 | `interpolation`, `interpolation_inclusion` |
| Theorem 1.3 | `strip_lower`, `strip_sharp` |
| Section 6 | `regular_solution`, `realize`, `single`, `example_power`, `example_log` |
| Theorems A.1 and A.2 | `eigen_iff`, `eigen_unique`, `incl_eigen_iff` |

Theorem A and Hörmander's estimate, which the manuscript quotes, are proved as well. The second proof of Theorem 1.2 does not import the modules of the first one. The places where the Lean proofs differ from the manuscript are listed in [`formalization.yaml`](formalization.yaml). The proof route is described in [`blueprint/`](blueprint), and the working plan in [`PLAN.md`](PLAN.md) (in Russian).

The repository follows the format of the [Palomar registry](https://submit.palomar-registry.org/).

## AI statement

The use of AI in the manuscript is described there. The statements, the plan, all Lean proofs and this README were written by an AI agent, Claude Code (Claude Opus 5.6), from the manuscript and the instructions of a human author. The Lean statements have not yet been checked against the manuscript by a human.

## Human authors

Yurii Belov and Pavel Gubkin.
