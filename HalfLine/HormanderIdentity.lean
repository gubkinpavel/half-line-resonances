module

public import HalfLine.HormanderDivergence

/-!
# The basic inequality in Hörmander's estimate

Let `ψ` be a continuous weight in the plane which is twice continuously differentiable up to the
real line from both sides, and let the jump of `∂ψ/∂y` on the real line be nonnegative. For a
smooth compactly supported complex function `γ = p + iq` we prove

`∫ Δψ |γ|² e^ψ ≤ ∫ |γ_x + i γ_y|² e^ψ`.

This is the dual form of the estimate `∫ Δψ |α|² e^{-ψ} ≤ 4 ∫ |T^*α|² e^{-ψ}`, `α = conj γ e^ψ`. The
difference of the two sides is the integral of a square plus an integral of the jump over the real
line.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace HalfLine

namespace Hormander

/-- `φ` is twice continuously differentiable in the half-plane `{y ∈ T}`, where `T` is a closed
half-line. The derivatives are given explicitly, they exist inside and are continuous up to the
boundary. -/
structure SideWeight (T : Set ℝ) (φ φx φy φxx φyy : ℝ × ℝ → ℝ) : Prop where
  c : ContinuousOn φ {p | p.2 ∈ T}
  cx : ContinuousOn φx {p | p.2 ∈ T}
  cy : ContinuousOn φy {p | p.2 ∈ T}
  cxx : ContinuousOn φxx {p | p.2 ∈ T}
  cyy : ContinuousOn φyy {p | p.2 ∈ T}
  dx : ∀ x, ∀ y ∈ interior T, HasDerivAt (fun t => φ (t, y)) (φx (x, y)) x
  dy : ∀ x, ∀ y ∈ interior T, HasDerivAt (fun t => φ (x, t)) (φy (x, y)) y
  dxx : ∀ x, ∀ y ∈ interior T, HasDerivAt (fun t => φx (t, y)) (φxx (x, y)) x
  dyy : ∀ x, ∀ y ∈ interior T, HasDerivAt (fun t => φy (x, t)) (φyy (x, y)) y

/-- A twice continuously differentiable real function that vanishes outside the box `(-R,R)²`,
with its derivatives. -/
structure BoxC2 (R : ℝ) (p px py pxx pxy pyy : ℝ × ℝ → ℝ) : Prop where
  c : Continuous p
  cx : Continuous px
  cy : Continuous py
  cxx : Continuous pxx
  cxy : Continuous pxy
  cyy : Continuous pyy
  s : BoxSupp R p
  sx : BoxSupp R px
  sy : BoxSupp R py
  dx : ∀ x y, HasDerivAt (fun t => p (t, y)) (px (x, y)) x
  dy : ∀ x y, HasDerivAt (fun t => p (x, t)) (py (x, y)) y
  dxx : ∀ x y, HasDerivAt (fun t => px (t, y)) (pxx (x, y)) x
  dxy : ∀ x y, HasDerivAt (fun t => px (x, t)) (pxy (x, y)) y
  dyx : ∀ x y, HasDerivAt (fun t => py (t, y)) (pxy (x, y)) x
  dyy : ∀ x y, HasDerivAt (fun t => py (x, t)) (pyy (x, y)) y

section

variable (φ φx φy φxx φyy p px py pxx pxy pyy q qx qy qxx qxy qyy : ℝ × ℝ → ℝ)

/-- The first component of the vector field. -/
def fP (z : ℝ × ℝ) : ℝ :=
  Real.exp (φ z) * (-(2 * (p z * qy z - q z * py z)) - φx z * (p z ^ 2 + q z ^ 2))

/-- The second component of the vector field. -/
def fQ (z : ℝ × ℝ) : ℝ :=
  Real.exp (φ z) * (2 * (p z * qx z - q z * px z) - φy z * (p z ^ 2 + q z ^ 2))

/-- The `x`-derivative of `fP`. -/
def fPx (z : ℝ × ℝ) : ℝ :=
  Real.exp (φ z) * φx z * (-(2 * (p z * qy z - q z * py z)) - φx z * (p z ^ 2 + q z ^ 2)) +
    Real.exp (φ z) * (-(2 * (px z * qy z + p z * qxy z - (qx z * py z + q z * pxy z))) -
      (φxx z * (p z ^ 2 + q z ^ 2) + φx z * (2 * p z * px z + 2 * q z * qx z)))

/-- The `y`-derivative of `fQ`. -/
def fQy (z : ℝ × ℝ) : ℝ :=
  Real.exp (φ z) * φy z * (2 * (p z * qx z - q z * px z) - φy z * (p z ^ 2 + q z ^ 2)) +
    Real.exp (φ z) * (2 * (py z * qx z + p z * qxy z - (qy z * px z + q z * pxy z)) -
      (φyy z * (p z ^ 2 + q z ^ 2) + φy z * (2 * p z * py z + 2 * q z * qy z)))

/-- `|γ_x + i γ_y|² e^ψ - Δψ |γ|² e^ψ`. -/
def defect (z : ℝ × ℝ) : ℝ :=
  Real.exp (φ z) * ((px z - qy z) ^ 2 + (qx z + py z) ^ 2) -
    (φxx z + φyy z) * (p z ^ 2 + q z ^ 2) * Real.exp (φ z)

variable {φ φx φy φxx φyy p px py pxx pxy pyy q qx qy qxx qxy qyy}

/-- The pointwise identity behind Hörmander's estimate. -/
theorem div_eq (z : ℝ × ℝ) :
    fPx φ φx φxx p px py pxy q qx qy qxy z + fQy φ φy φyy p px py pxy q qx qy qxy z =
      defect φ φxx φyy p px py q qx qy z - Real.exp (φ z) *
        ((px z + qy z + φx z * p z + φy z * q z) ^ 2 +
          (qx z - py z + φx z * q z - φy z * p z) ^ 2) := by
  unfold fPx fQy defect
  ring

theorem div_le (z : ℝ × ℝ) :
    fPx φ φx φxx p px py pxy q qx qy qxy z + fQy φ φy φyy p px py pxy q qx qy qxy z ≤
      defect φ φxx φyy p px py q qx qy z := by
  rw [div_eq]
  have := Real.exp_pos (φ z)
  have : 0 ≤ Real.exp (φ z) * ((px z + qy z + φx z * p z + φy z * q z) ^ 2 +
      (qx z - py z + φx z * q z - φy z * p z) ^ 2) := by positivity
  linarith

variable {T : Set ℝ} {R : ℝ}

theorem hasDerivAt_fP (hφ : SideWeight T φ φx φy φxx φyy) (hp : BoxC2 R p px py pxx pxy pyy)
    (hq : BoxC2 R q qx qy qxx qxy qyy) (x : ℝ) {y : ℝ} (hy : y ∈ interior T) :
    HasDerivAt (fun t => fP φ φx p py q qy (t, y))
      (fPx φ φx φxx p px py pxy q qx qy qxy (x, y)) x := by
  have h1 := hφ.dx x y hy
  have h2 := hφ.dxx x y hy
  have h := h1.exp.mul (((((hp.dx x y).mul (hq.dyx x y)).sub
    ((hq.dx x y).mul (hp.dyx x y))).const_mul 2).neg.sub
      (h2.mul (((hp.dx x y).pow 2).add ((hq.dx x y).pow 2))))
  refine h.congr_deriv ?_
  simp only [fPx, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
  push_cast
  ring

theorem hasDerivAt_fQ (hφ : SideWeight T φ φx φy φxx φyy) (hp : BoxC2 R p px py pxx pxy pyy)
    (hq : BoxC2 R q qx qy qxx qxy qyy) (x : ℝ) {y : ℝ} (hy : y ∈ interior T) :
    HasDerivAt (fun t => fQ φ φy p px q qx (x, t))
      (fQy φ φy φyy p px py pxy q qx qy qxy (x, y)) y := by
  have h1 := hφ.dy x y hy
  have h2 := hφ.dyy x y hy
  have h := h1.exp.mul (((((hp.dy x y).mul (hq.dxy x y)).sub
    ((hq.dy x y).mul (hp.dxy x y))).const_mul 2).sub
      (h2.mul (((hp.dy x y).pow 2).add ((hq.dy x y).pow 2))))
  refine h.congr_deriv ?_
  simp only [fQy, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  push_cast
  ring

theorem continuousOn_fields (hφ : SideWeight T φ φx φy φxx φyy)
    (hp : BoxC2 R p px py pxx pxy pyy) (hq : BoxC2 R q qx qy qxx qxy qyy) :
    ContinuousOn (fPx φ φx φxx p px py pxy q qx qy qxy) {z | z.2 ∈ T} ∧
      ContinuousOn (fQ φ φy p px q qx) {z | z.2 ∈ T} ∧
      ContinuousOn (fQy φ φy φyy p px py pxy q qx qy qxy) {z | z.2 ∈ T} ∧
      ContinuousOn (defect φ φxx φyy p px py q qx qy) {z | z.2 ∈ T} := by
  obtain ⟨h, hx, hy, hxx, hyy, -, -, -, -⟩ := hφ
  have a1 := hp.c.continuousOn (s := {z | z.2 ∈ T})
  have a2 := hp.cx.continuousOn (s := {z | z.2 ∈ T})
  have a3 := hp.cy.continuousOn (s := {z | z.2 ∈ T})
  have a4 := hp.cxy.continuousOn (s := {z | z.2 ∈ T})
  have b1 := hq.c.continuousOn (s := {z | z.2 ∈ T})
  have b2 := hq.cx.continuousOn (s := {z | z.2 ∈ T})
  have b3 := hq.cy.continuousOn (s := {z | z.2 ∈ T})
  have b4 := hq.cxy.continuousOn (s := {z | z.2 ∈ T})
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fPx; fun_prop
  · unfold fQ; fun_prop
  · unfold fQy; fun_prop
  · unfold defect; fun_prop

theorem boxSupp_fields (φ φx φy φxx φyy : ℝ × ℝ → ℝ) (hp : BoxC2 R p px py pxx pxy pyy)
    (hq : BoxC2 R q qx qy qxx qxy qyy) :
    BoxSupp R (fP φ φx p py q qy) ∧ BoxSupp R (fPx φ φx φxx p px py pxy q qx qy qxy) ∧
      BoxSupp R (fQ φ φy p px q qx) ∧ BoxSupp R (fQy φ φy φyy p px py pxy q qx qy qxy) ∧
      BoxSupp R (defect φ φxx φyy p px py q qx qy) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro z hz <;>
    simp [fP, fPx, fQ, fQy, defect, hp.s z hz, hp.sx z hz, hp.sy z hz, hq.s z hz, hq.sx z hz,
      hq.sy z hz]

end

section Inequality

variable {φ φx φy φxx φyy φ' φx' φy' φxx' φyy' p px py pxx pxy pyy q qx qy qxx qxy qyy :
  ℝ × ℝ → ℝ} {R : ℝ}

theorem neg_integral_le_upper (hφ : SideWeight (Ici 0) φ φx φy φxx φyy)
    (hp : BoxC2 R p px py pxx pxy pyy) (hq : BoxC2 R q qx qy qxx qxy qyy) :
    -∫ x, fQ φ φy p px q qx (x, 0) ≤
      ∫ z in {z : ℝ × ℝ | 0 < z.2}, defect φ φxx φyy p px py q qx qy z := by
  obtain ⟨c1, c2, c3, c4⟩ := continuousOn_fields hφ hp hq
  obtain ⟨s1, s2, s3, s4, s5⟩ := boxSupp_fields φ φx φy φxx φyy hp hq
  rw [← integral_upper c1 c2 c3 s1 s2 s3 s4
    (fun x y hy => hasDerivAt_fP hφ hp hq x (by rwa [interior_Ici]))
    (fun x y hy => hasDerivAt_fQ hφ hp hq x (by rwa [interior_Ici]))]
  exact integral_mono ((integrableOn_upper c1 s2).add (integrableOn_upper c3 s4))
    (integrableOn_upper c4 s5) div_le

theorem integral_le_lower (hφ : SideWeight (Iic 0) φ φx φy φxx φyy)
    (hp : BoxC2 R p px py pxx pxy pyy) (hq : BoxC2 R q qx qy qxx qxy qyy) :
    ∫ x, fQ φ φy p px q qx (x, 0) ≤
      ∫ z in {z : ℝ × ℝ | z.2 < 0}, defect φ φxx φyy p px py q qx qy z := by
  obtain ⟨c1, c2, c3, c4⟩ := continuousOn_fields hφ hp hq
  obtain ⟨s1, s2, s3, s4, s5⟩ := boxSupp_fields φ φx φy φxx φyy hp hq
  rw [← integral_lower c1 c2 c3 s1 s2 s3 s4
    (fun x y hy => hasDerivAt_fP hφ hp hq x (by rwa [interior_Iic]))
    (fun x y hy => hasDerivAt_fQ hφ hp hq x (by rwa [interior_Iic]))]
  exact integral_mono ((integrableOn_lower c1 s2).add (integrableOn_lower c3 s4))
    (integrableOn_lower c4 s5) div_le

/-- The sum of the integrals of `|γ_x + i γ_y|² e^ψ - Δψ |γ|² e^ψ` over the two half-planes is
nonnegative if `ψ` is continuous and the jump of its normal derivative is nonnegative. -/
theorem defect_nonneg (hφ : SideWeight (Ici 0) φ φx φy φxx φyy)
    (hφ' : SideWeight (Iic 0) φ' φx' φy' φxx' φyy') (h0 : ∀ x, φ (x, 0) = φ' (x, 0))
    (hj : ∀ x, φy' (x, 0) ≤ φy (x, 0)) (hp : BoxC2 R p px py pxx pxy pyy)
    (hq : BoxC2 R q qx qy qxx qxy qyy) :
    0 ≤ (∫ z in {z : ℝ × ℝ | 0 < z.2}, defect φ φxx φyy p px py q qx qy z) +
      ∫ z in {z : ℝ × ℝ | z.2 < 0}, defect φ' φxx' φyy' p px py q qx qy z := by
  have h1 := neg_integral_le_upper hφ hp hq
  have h2 := integral_le_lower hφ' hp hq
  suffices h : ∫ x, fQ φ φy p px q qx (x, 0) ≤ ∫ x, fQ φ' φy' p px q qx (x, 0) by linarith
  have key : ∀ {ψ ψx ψy ψxx ψyy : ℝ × ℝ → ℝ} {T : Set ℝ}, SideWeight T ψ ψx ψy ψxx ψyy →
      (0 : ℝ) ∈ T → Integrable fun x => fQ ψ ψy p px q qx (x, 0) := by
    intro ψ ψx ψy ψxx ψyy T hψ hT
    have hc : Continuous fun x : ℝ => fQ ψ ψy p px q qx (x, 0) :=
      (continuousOn_fields hψ hp hq).2.1.comp_continuous (by fun_prop) fun x => hT
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx =>
        (boxSupp_fields ψ ψx ψy ψxx ψyy hp hq).2.2.1 _ (Or.inl ?_))
    by_contra! h
    exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
  refine integral_mono (key hφ (by simp)) (key hφ' (by simp)) fun x => ?_
  simp only [fQ, h0 x]
  gcongr
  exact hj x

end Inequality

end Hormander

end HalfLine
