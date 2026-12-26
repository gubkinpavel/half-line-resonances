# Proof route

Formulas and theorems are numbered as in the manuscript `resonances_half_line.tex`. This is the plan
written on 25 December 2026, before the proofs; only Stage 3 was rewritten afterwards. The finished
proof differs from the plan as follows.

- **Stage 6.** The logarithm of `I/B` is shown to be linear by the Borel–Carathéodory theorem, not by
  comparing Taylor coefficients.
- **Stage 7.** `U` is constructed on the Fourier side, without introducing the Hilbert transform. In
  Corollary 3.2 Minkowski's inequality is replaced by an estimate of Hardy type.
- **Stage 8.** The bound proved in Section 4.1 is `P_W ≤ 3P_Λ` instead of `P_W ≤ 2P_Λ`; this only
  changes absolute constants. Preimages under `φ` are found by Banach's fixed point theorem.
- **Stage 9.** The replacement for Rouché's theorem (`LocalZero`) uses a quantitative open mapping
  theorem instead of a contraction.
- **Stage 11.** The zeros are moved between the half-planes one at a time.

All differences between the Lean proofs and the manuscript are listed under `fidelity.divergences` in
`formalization.yaml`.

Sections 2–6 and Appendix A are formalized along the text of the manuscript. For them we only record
the places where Mathlib lacks a tool. The results that the manuscript quotes are described in detail.

## What is missing in Mathlib `v4.37.1`

A search did not find: Rouché's theorem, the Paley–Wiener theorem, Blaschke products in a half-plane,
the factorization of inner functions, the Hilbert transform, Hörmander's estimate, scattering theory.

Available and useful: `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` (Poisson summation),
`IsCompactOperator.hasEigenvalue_or_mem_resolventSet` (the Fredholm alternative), Plancherel's theorem
in `Mathlib/Analysis/Fourier/LpSpace.lean`, Fourier inversion in `Fourier/Inversion.lean`,
`Complex/PhragmenLindelof.lean`, `Complex/BorelCaratheodory.lean`, `Complex/RemovableSingularity.lean`.

## What to take from the neighbouring projects

From `../decaying potential/ResonanceSets` (changing the namespace to `HalfLine`):

| Module | Contents |
|---|---|
| `Primitive` | `IsPrim`: antiderivatives of locally integrable functions, the product rule |
| `Volterra`, `JostSeries` | Volterra iterates, `jostA`, analyticity in `k` |
| `HolomorphicIntegral` | holomorphy of an integral with a parameter |
| `ContourShift` | `integral_line_eq_zero`, `cauchy_strip`, `integral_inv_sub_inv` |
| `Removable` | removable singularities, the integral of a quotient by residues |
| `ZeroType`, `CircleLog` | functions of zero type, `polynomial_of_growth` |
| `Parity`, `ParityNec` | signs on the imaginary axis |
| `Norming` | a model for the computation of `w'(iκ)` |

From `../froese conjecture/Froese`: `ZeroCount`, `CosRoots` (a model for locating a simple zero without
Rouché's theorem).

## Stage 1. The direct problem

`ψ(x,z) = e^{izx} a(x,z)`, `a(x) = 1 + ∫_x^∞ κ(t−x) q(t) a(t) dt`, `κ(s) = ∫_0^s e^{2izv}dv`. The
potential is extended by zero to `(−∞,0]` and beyond `R`; it is integrable, so the module `Volterra` of
the neighbouring project applies. Uniqueness: the difference of two Jost solutions vanishes for large
`x`, and then the Cauchy problem on `[0,∞)` has a unique solution.

- `|w(z)| ≤ C e^{2ℓ max(0,−Im z)}` and
  `w(z) = 1 + (1/2iz)∫_0^ℓ q(t)(e^{2izt} − 1)dt + O(|z|^{−2})`, in particular on `ℝ`.
- The Wronskian: `w(z)ψ'(0,−z) − ψ'(0,z)w(−z) = −2iz`. Consequences: `w(x) ≠ 0` for real `x ≠ 0`
  (otherwise `w(−x) = conj w(x) = 0`); the order of the zero at `0` is at most 1.
- A zero `z ∈ ℂ₊`: `ψ(·,z) ∈ L²`, `ψ(0,z) = 0`, and Lagrange's identity with the conjugate function gives
  `z² ∈ ℝ`, so `z = iκ`. Conversely, a solution in `L²` with `E = −κ²` is proportional to `ψ(·,iκ)`; for
  `E ≥ 0` a nonzero solution is not in `L²` outside the support of `q`.
- **Simplicity and the signs (A.1).** From `(ψψ̇' − ψ'ψ̇)' = −2zψ²` and `w(iκ) = 0` we get
  `ẇ(iκ)ψ'(0,iκ) = −2iκ∫_0^∞ψ²`, and the Wronskian gives `ψ'(0,iκ)w(−iκ) = −2κ`. Hence
  `f'(κ) = −w(−iκ)∫ψ²` for `f(t) = w(it)`, and the zero is simple. Since `f → 1` at `+∞` and the zeros
  are simple, `sgn f'(κ_j) = (−1)^{j−1}`, that is, `(−1)^j w(−iκ_j) > 0`. Sturm's theorem is not needed.
- `regular_solution`: the Wronskian `uψ' − u'ψ` at the points `0` and `1`, as in Section 6.1.

## Stage 2. Paley–Wiener

**The criterion (2.2).** Let `G` be entire, `G|_ℝ ∈ L²`, `|G(z)| ≤ C(1+|z|)^N e^{2ℓ max(0,−Im z)}`. The
density `g` is the inverse Fourier transform of `G|_ℝ`. To show that `g = 0` outside `[0,2ℓ]`, multiply
`G` by `(i/(δz+i))^{N+2}` for `t < 0` (the pole is in `ℂ₋`, the contour goes up) and by the conjugate
factor for `t > 2ℓ`, apply `integral_line_eq_zero` and let `δ → 0` in `L²`. Then
`G(z) = ∫_0^{2ℓ} g e^{itz}dt` almost everywhere on `ℝ`, and the identity theorem finishes the proof.

**The direct part of (2.1).** With `b = ½∫q` the function `G(z) = z(w−1) − ib` equals
`−(i/2)∫q(t)e^{2izt}dt + O(1/z)` on `ℝ`, so it is in `L²(ℝ)`; the growth is known from Stage 1.

**(2.3)** as in the manuscript: `z(RF−1) − i(b+c)` is in `L²` at infinity, and the growth is preserved.

## Stage 3. The inverse problem

The original route through the kernels `Ω(y)` and `P(x,s)` was replaced by the contour form of the same
equation.

Given: `F` is entire, `F(−z̄) = conj F(z)`, `z(F−1) − ib = ĝ(z) = ∫_0^L g(t)e^{itz}dt`, `g ∈ L²(0,L)`,
`L = 2ℓ`; the zeros in `ℂ₊` are simple points `iκ_j` with condition (A.1), and there are no zeros on `ℝ`
except possibly a simple one at `0`.

1. **The equation** (`LineData`, `LineBounds`, `MarchenkoOp`). Let `Y ≥ 4‖g‖₁`; then `|F| ≥ 1/2` for
   `Im l ≥ Y`. On the line `Im l = Y` put `φ_x(l) = ĝ(−l)e^{2ilx}/(2πi l F(l))`. The equation

       a(x,k) = 1 + ∫_{Im l = Y} φ_x(l) a(x,l) dl/(l+k),   Im k ≥ Y,

   is considered in the space of continuous functions of `1/k` on a compact set. The operator `T_x` is
   compact, `φ_x ∈ L¹`. For `x = 0` the solution is `F`, for `x ≥ ℓ` the solution is `1`.
2. **Injectivity of `1 − T_x`** for `x ≥ 0` (`LineTransform`, `MarchenkoInj`, `MarchenkoUnit`,
   `EvenQuotient`, `Residues`) by the lemma in `Pairing`: for a solution of the homogeneous equation the
   real part of an integral over `ℝ` is nonnegative, while the sum of the residues at the points `iκ_j`
   is nonpositive by (A.1).
3. **The smooth case** (`MarchenkoSmooth`, `MarchenkoODE`, `MarchenkoVolterra`). If `g ∈ C_c^∞(0,L)`, then
   `φ_x` is twice differentiable in `x` with values in `L¹`, and `a'' + 2ika' = Va`, where
   `V = 2i∂_x ∫φ_x(l)a(x,l)dl`. This gives the Volterra equation for `a`.
4. **The general case** (`MarchenkoApprox`, `MarchenkoPotential`, `WeakLimit`, `MarchenkoLimit`,
   `MarchenkoExist`). Let `g_n → g` in `L²`. The operators `T_x` converge uniformly in `x ≥ 0`, and the
   inverse operators are uniformly bounded on `[0,ℓ]`. The part of `V_n` that is linear in `g` is a
   Fourier transform and the remainder is bounded, so the `V_n` are bounded in `L²(0,ℓ)`. A weak limit `q`
   gives the Volterra equation for `a`; thus `a` is the Jost solution of the potential `q`, and
   `a(0,·) = F`.
5. **`q` is real** (`MarchenkoReal`): for `k = iκ` with large `κ` the function `a` is real and does not
   vanish.

## Stage 4. Theorem A

- **Uniqueness.** Let `w₁ = w₂ = F`. For fixed `x` put `f̂(k) = ψ₁(x,k) − ψ₂(x,k)` and
  `E(k) = F(k)f̂(−k) − F(−k)f̂(k) = −2ik(φ₁ − φ₂)(x,k)`, where `φ` is the regular solution. The estimates
  of the lemma in `Pairing` hold, so `ψ₁ = ψ₂` and `q₁ = q₂` almost everywhere.
- **Type.** `type w ≤ 2ℓ(q)` by (2.1). If the type is smaller, then `G ∈ PW([0,2ℓ'])` with `ℓ' < ℓ(q)` by
  the Phragmén–Lindelöf principle and (2.2); by existence and uniqueness `ℓ(q) ≤ ℓ'`, a contradiction.
- **`b`.** From the limit `G(iy) → 0`, as in the manuscript.

## Stage 5. The lower bound (1.7)

As in the manuscript: the Cauchy–Schwarz inequality, dominated convergence, (2.4). The set is finite
because `w ≢ 0` has finitely many zeros in a bounded domain.

## Stage 6. Lemma 3.1 and necessity

- **Blaschke product.** The product of Section 3.3 is taken over the type `Σ z, Fin (S z)`: locally
  uniform convergence, `|B| < 1` in `ℂ₋`, the orders of the zeros are given by `S`, and `B'/B = −2iP` on
  `ℝ` (3.2).
- **Replacement for the reference to Garnett's book.** `I(z) = e^{−2iℓz}w(z)/w(−z)`. The functions `I` and
  `B` have the same zeros and poles, so `h = I/B` extends to an entire function without zeros, and
  `h(z)·conj h(z̄) = 1`. For the finite partial products `|I/B_n| ≤ 1` in `ℂ₋` (Phragmén–Lindelöf:
  `|B_n| → 1` at infinity), and in the limit `|h| ≤ 1`. Let `h = e^g`, `u = Re g`; then `u(z̄) = −u(z)` and
  `u ≥ 0` in `ℂ₊`. Since `|sin nθ| ≤ n sin θ` on `[0,π]`, the Taylor coefficients of `g` of order `n ≥ 2`
  vanish, and `h(z) = c e^{−iaz}`, `a ≥ 0`. Then `a = 0`, because `type w = 2ℓ`, as in the manuscript.
- Necessity and the case `w(0) = 0` by means of (3.4) are as in the manuscript.

## Stage 7. Reconstruction from the phase

- (3.5): the convolution identity for two Poisson kernels can be obtained from `integral_inv_sub_inv`.
- Define `H` on `L²` as the Fourier multiplier `−i sgn ξ`. The function `U` is constructed from
  `Û = 2i·1_{ξ>0}D̂`; since `D, D' ∈ L²`, we have `Û ∈ L¹`.
- (3.8) on the Fourier side: `d, xd ∈ L²` and `∫d = 0` mean that `d̂ ∈ H¹` and `d̂(0) = 0`, and then
  multiplication by `sgn ξ` stays in `H¹`. This is the identity `xHd − H(xd) = 0` of the manuscript. The
  Fourier transform of `x/(1+x²)` is `−iπ sgn(ξ)e^{−|ξ|}`.
- Gluing along `ℝ`: a lemma like `differentiable_glue` from `Split.lean` of the neighbouring project
  (there two strips overlap; here the function is continuous on the line and Morera's theorem is needed:
  `Complex/HasPrimitives.lean`).
- Uniqueness and Corollary 3.2 (Minkowski's integral inequality) are as in the manuscript.

## Stage 8. The first proof of Theorem 1.2

As in the manuscript, with the following remarks.

- `ε = min(c/20, 1/4)`, `h ≥ 2ε`; all inequalities of Section 4.1 were checked while reading.
- (4.3): `k_x = Im 1/(φ(ζ)−x)`, and `1/(φ(ζ)−x)` is holomorphic in `ℂ₋` and `O(1/|ζ|)`. So Cauchy's formula
  for a half-plane (`cauchy_strip` and a limit) suffices instead of the theory of harmonic functions.
- `φ` maps onto the domain below the graph: we only need that the points of `Λ` are in the image. Use
  either the argument of the manuscript (the image is open and closed) or Banach's theorem for
  `ζ = z + 2iε log(e+iζ)`.
- Represent the measure `ν` by two functions on `ℝ` (one for each curve `γ_±`). The path is moved by
  Cauchy's theorem in the domain between `ℝ` and `γ_±`; a convenient parametrization is `t + iuδh(t)`,
  `u ∈ [0,1]`.
- `∫K_x(z)dx = π` for `z ∈ Ω`: `2iK_x = 1/(x−a−ih) − 1/(x−a+ih)` and `integral_inv_sub_inv`, without
  analytic continuation.
- Keep track of the absolute constant in (1.5) explicitly: `δ` and `C₀` are numbers.

## Stage 9. Sections 6.1 and 6.2

- The density of `z(F−1)` is `−i Σ_j d_j cos(a_j t)` on `[0,2]`; the series converges in `L²`, because the
  `a_j ∈ πℕ` are distinct. This is (6.6) written for the densities.
- **Replacement for Rouché's theorem** (`LocalZero`). If `G` is holomorphic in `|ζ| < 1` and
  `|G(ζ) − (1−e^{2iζ})| ≤ η` with small `η`, then `G` has exactly one zero in `|ζ| ≤ 1/8`, and this zero is
  simple and `O(η)`. Proof: Cauchy's estimate for `G'`, the contraction `ζ ↦ ζ − iG(ζ)/2` (a Newton step
  with `G'(0) ≈ −2i`), and simplicity from `G' ≠ 0`.
- The spectra: `zu(1,z) = (1+S)sin z`, `u'(1,z) = cos z`; `S` is monotone between the poles, as in the
  manuscript.

## Stage 10. Section 6.3

As in the manuscript: the indices are `Σ n, {j // |j| ≤ M_n}`; then `realize`, the Riemann sum for
`1/(−i/2−πt)`, and `LocalZero`. Once the zeros are found for large `n`, shift the numbering.

## Stage 11. Appendix A

As in the manuscript. Existence with eigenvalues comes from `jost_iff_eigen`, and multiplication by
`∏(z+iκ_j)/(z−iκ_j)` from (2.3).

## Stage 12. The second proof of Theorem 1.2

The modules of Stage 8 must not be imported.

- Section 5.1 is as in the manuscript: `V`, `B`, `A = 4D(V)`, `χ`, (5.3).
- **Regularization of the weight.** Instead of mollifying, take
  `Ψ_δ = 2√(1+s²) + 1_{s>0}(log(|B|²+δ) − log(1+δ) + As)`, `0 < δ ≤ 1`. It is continuous and smooth off
  `s = 0`, `log(|B|²+δ)` is subharmonic, and the jump of `∂_s` at `s = 0` is `A − 4P_V/(1+δ) ≥ 0`. As
  `δ ↓ 0`, the function `Ψ_δ + 1_{s>0}log(1+δ)` decreases to `Ψ`, and the correction is at most `log 2`.
- **Hörmander's estimate** for a weight `ψ` that is smooth on both sides of `s = 0`, with a nonnegative
  jump of `∂_sψ` and `Δψ ≥ κ > 0`. For `α ∈ C_c^∞(ℂ)` and `T*α = −∂α + (∂ψ)α`, integration by parts in the
  two half-planes gives

       ∫|T*α|²e^{−ψ} = ∫|∂̄α|²e^{−ψ} + ¼∫Δψ|α|²e^{−ψ} + ¼∫_{s=0}[∂_sψ]|α|²e^{−ψ}dx.

  Hence `|∫v ᾱ e^{−ψ}|² ≤ 4∫|v|²κ^{−1}e^{−ψ}·∫|T*α|²e^{−ψ}`, and the Riesz representation theorem gives `u`
  with `∂̄u = v` in the weak sense and `∫|u|²e^{−ψ} ≤ 4∫|v|²κ^{−1}e^{−ψ}`.
- **Regularity.** Apply it directly to `f = χp_σ − u`: weakly `∂̄f = 0`, and `f ∈ L²_loc`. The convolutions
  `f*ρ_ε` with a radial kernel are entire, and `f*ρ_ε*ρ_δ = f*ρ_ε = f*ρ_δ` by the mean value theorem, so `f`
  coincides almost everywhere with an entire function. The general form of Weyl's lemma is not needed.
- **The limit `δ → 0`.** The entire functions `f_δ` are bounded by `Ce^{τ|s|}` uniformly in `δ`; choose a
  locally uniformly convergent subsequence (Montel's theorem) and apply Fatou's lemma to
  `|u_δ|²e^{−Ψ_δ}`.
- The zeros at `V`, the `o(1)` estimates, the symmetrization and the construction of `F` are as in the
  manuscript.
