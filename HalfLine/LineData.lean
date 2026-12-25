module

public import HalfLine.MarchenkoVolterra
public import HalfLine.Pairing
public import HalfLine.Residues
public import HalfLine.PaleyWienerRational

/-!
# The Marchenko multiplier of a Jost function

Let `g ∈ L²(0,L)`, `ĝ(z) = ∫₀ᴸ g(t) e^{itz} dt` and `F(z) = 1 + (ĝ(z) - ĝ(0))/z`. This is the general
form of a function with property (2.1). For large `Y` the function `F` has no zeros in `Im l ≥ Y`, and
the Marchenko equation has the multiplier `ψ(l) = ĝ(-l) / (2πi l F(l))` on the line `Im l = Y`. We prove
that `F` solves this equation at `x = 0` and that the solution is `1` for `x ≥ L/2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped BoundedContinuousFunction

namespace HalfLine

/-- `∫₀ᴸ g(t) e^{itz} dt`. -/
def hat (L : ℝ) (g : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..L, g t * cexp (I * t * z)

/-- The function `1 + (ĝ(z) - ĝ(0))/z`. -/
def Fh (L : ℝ) (g : ℝ → ℂ) (z : ℂ) : ℂ := 1 + dslope (hat L g) 0 z

/-- The multiplier `ĝ(-l) / (2πi l F(l))`. -/
def mpl (L : ℝ) (g : ℝ → ℂ) (l : ℂ) : ℂ := hat L g (-l) / (2 * Real.pi * I * l * Fh L g l)

/-- The norm of `g` in `L¹(0,L)`. -/
def n1 (L : ℝ) (g : ℝ → ℂ) : ℝ := ∫ t in Icc 0 L, ‖g t‖

/-- The assumptions on `L`, `g` and `Y`. -/
structure Dat (Y L : ℝ) (g : ℝ → ℂ) : Prop where
  L0 : 0 ≤ L
  mem : MemLp g 2 (volume.restrict (Icc 0 L))
  big : 4 * n1 L g ≤ Y

theorem n1_nonneg (L : ℝ) (g : ℝ → ℂ) : 0 ≤ n1 L g := integral_nonneg fun _ => norm_nonneg _

section hat

variable {L : ℝ} {g : ℝ → ℂ} (hL : 0 ≤ L) (hg : MemLp g 2 (volume.restrict (Icc 0 L)))
include hL hg

omit hL in
theorem isPaleyWiener_hat : IsPaleyWiener (hat L g) 0 L := ⟨g, hg, fun _ => rfl⟩

theorem differentiable_hat : Differentiable ℂ (hat L g) := (isPaleyWiener_hat hg).differentiable hL

theorem norm_hat_le {z : ℂ} {y : ℝ} (hy : 0 ≤ y) (hz : -y ≤ z.im) :
    ‖hat L g z‖ ≤ n1 L g * Real.exp (L * y) := by
  refine (norm_pw_le hL (integrableOn_pw hg) z).trans ?_
  have : max (-0 * z.im) (-L * z.im) ≤ L * y := max_le (by simp; positivity) (by nlinarith)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) (n1_nonneg L g)

omit hL hg in
theorem Fh_eq {z : ℂ} (hz : z ≠ 0) : Fh L g z = 1 + (hat L g z - hat L g 0) / z := by
  rw [Fh, dslope_of_ne _ hz, slope_def_field, sub_zero]

theorem differentiable_Fh : Differentiable ℂ (Fh L g) := by
  have h : DifferentiableOn ℂ (dslope (hat L g) 0) univ :=
    (Complex.differentiableOn_dslope univ_mem).2 (differentiable_hat hL hg).differentiableOn
  exact (differentiable_const 1).add (differentiableOn_univ.1 h)

theorem norm_Fh_sub_le {z : ℂ} {y : ℝ} (hy : 0 ≤ y) (hz : -y ≤ z.im) (hz0 : z ≠ 0) :
    ‖Fh L g z - 1‖ ≤ 2 * n1 L g * Real.exp (L * y) / ‖z‖ := by
  rw [Fh_eq hz0, add_sub_cancel_left, norm_div]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_hat_le hL hg hy hz
  have h2 := norm_hat_le hL hg (z := 0) hy (by simpa using hy)
  linarith

/-- A function with property (2.1) has the form `Fh`. -/
theorem eq_Fh {F : ℂ → ℂ} (hF : Differentiable ℂ F) {b : ℂ}
    (h : ∀ z, z * (F z - 1) - I * b = hat L g z) : F = Fh L g := by
  refine eq_of_eq_real hF (differentiable_Fh hL hg) fun u hu => ?_
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have h0 := h 0
  rw [Fh_eq hu', ← h u, ← h0]
  field_simp; ring

end hat

/-- The class in `L¹(ℝ)` of an integrable function, and zero otherwise. -/
def mkL (f : ℝ → ℂ) : LO := by
  classical exact if h : Integrable f then h.toL1 f else 0

theorem coeFn_mkL {f : ℝ → ℂ} (h : Integrable f) : mkL f =ᵐ[volume] f := by
  rw [mkL, dite_eq_left h]; exact h.coeFn_toL1

theorem norm_mkL {f : ℝ → ℂ} (h : Integrable f) : ‖mkL f‖ = ∫ u, ‖f u‖ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((coeFn_mkL h).mono fun u hu => by simp only [hu])

variable {Y : ℝ} [hY : Fact (0 < Y)]

theorem pairInt_mkL {κ f : ℝ → ℂ} (h : Integrable f) (G : XY Y) :
    pairInt κ (mkL f) G = ∫ u, κ u * f u * G (pt Y u) :=
  integral_congr_ae ((coeFn_mkL h).mono fun u hu => by simp only [hu])

omit hY in
theorem ker_zero (hz : (0 : ℂ) ∈ KY Y) (u : ℝ) : ker (⟨0, hz⟩ : KY Y) u = 0 := by simp [ker]

omit hY in
/-- The kernel at a point `z = 1/k`. -/
theorem ker_inv {z : KY Y} (hz : (z : ℂ) ≠ 0) :
    Y ≤ ((z : ℂ)⁻¹).im ∧ ∀ u, ker z u = (ln Y u + (z : ℂ)⁻¹)⁻¹ := by
  constructor
  · have h : Y * ‖(z : ℂ)‖ ^ 2 ≤ -(z : ℂ).im := z.2
    have h1 : 0 < ‖(z : ℂ)‖ ^ 2 := by positivity
    rw [inv_im, normSq_eq_norm_sq, le_div_iff₀ h1]
    exact h
  · intro u
    rw [ker, ← mul_inv_cancel₀ hz, ← mul_add, mul_inv, mul_inv_cancel_left₀ hz, add_comm]

omit hY in
/-- `∫ du / |l|² = π / Y` on the line `Im l = Y`, and a uniform bound for the kernels. -/
theorem integral_inv_line_sq {c : ℂ} (hc : 0 < Y + c.im) :
    Integrable (fun u => (‖ln Y u + c‖ ^ 2)⁻¹) ∧
      ∫ u, (‖ln Y u + c‖ ^ 2)⁻¹ = Real.pi / (Y + c.im) := by
  set a := Y + c.im
  have e : (fun u => (‖ln Y u + c‖ ^ 2)⁻¹) = fun u : ℝ =>
      (fun v : ℝ => (a ^ 2)⁻¹ * (1 + (a⁻¹ * v) ^ 2)⁻¹) (u + c.re) := by
    ext u
    have : ‖ln Y u + c‖ ^ 2 = (u + c.re) ^ 2 + a ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp [a]; ring
    rw [this]; simp only; rw [← mul_inv]; congr 1; field_simp; ring
  have h1 : Integrable fun v : ℝ => (a ^ 2)⁻¹ * (1 + (a⁻¹ * v) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')).const_mul _
  rw [e]
  refine ⟨h1.comp_add_right c.re, ?_⟩
  rw [integral_add_right_eq_self (fun v : ℝ => (a ^ 2)⁻¹ * (1 + (a⁻¹ * v) ^ 2)⁻¹),
    integral_const_mul, Measure.integral_comp_mul_left (fun v : ℝ => (1 + v ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hc, smul_eq_mul]
  field_simp

namespace Dat

variable {L : ℝ} {g : ℝ → ℂ} (h : Dat Y L g)
include h

theorem half_le {l : ℂ} (hl : Y ≤ l.im) : 1 / 2 ≤ ‖Fh L g l‖ ∧ ‖Fh L g l - 1‖ ≤ 1 / 2 := by
  have h0 := hY.out
  have h1 : Y ≤ ‖l‖ := hl.trans (im_le_norm l)
  have h2 := norm_Fh_sub_le h.L0 h.mem (y := 0) le_rfl (z := l) (by linarith)
    (by rintro rfl; simp at hl; linarith)
  rw [mul_zero, Real.exp_zero, mul_one] at h2
  have h3 : 2 * n1 L g / ‖l‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith [h.big]
  have h4 := norm_sub_norm_le (1 : ℂ) (Fh L g l)
  rw [norm_one, norm_sub_rev] at h4
  exact ⟨by linarith, by linarith⟩

theorem Fh_ne {l : ℂ} (hl : Y ≤ l.im) : Fh L g l ≠ 0 := fun e => by
  have := (h.half_le hl).1; rw [e, norm_zero] at this; linarith

theorem norm_mpl_le {l : ℂ} (hl : Y ≤ l.im) : ‖mpl L g l‖ ≤ ‖hat L g (-l)‖ * ‖l‖⁻¹ := by
  have h0 := hY.out
  have h1 : 0 < ‖l‖ := by linarith [im_le_norm l]
  have h2 := (h.half_le hl).1
  have e : ‖(2 * Real.pi * I * l * Fh L g l : ℂ)‖ = 2 * Real.pi * ‖l‖ * ‖Fh L g l‖ := by
    simp [abs_of_pos Real.pi_pos]
  rw [mpl, norm_div, e, ← div_eq_mul_inv]
  gcongr
  nlinarith [Real.pi_gt_three, mul_pos Real.pi_pos h1]

theorem differentiableAt_mpl {l : ℂ} (hl : Y ≤ l.im) : DifferentiableAt ℂ (mpl L g) l := by
  have h0 := hY.out
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl; linarith
  refine DifferentiableAt.div ((differentiable_hat h.L0 h.mem).comp differentiable_neg l) ?_ ?_
  · exact (differentiableAt_id.const_mul _).mul (differentiable_Fh h.L0 h.mem l)
  · simp [hl0, h.Fh_ne hl, Real.pi_ne_zero]

/-- The multiplier on the line, times the exponential. -/
theorem continuous_line (x : ℝ) : Continuous fun u => mpl L g (ln Y u) * cexp (2 * I * ln Y u * x) := by
  refine Continuous.mul (continuous_iff_continuousAt.2 fun u => ?_) ?_
  · exact (h.differentiableAt_mpl (by simp)).continuousAt.comp (continuous_ln Y).continuousAt
  · have := continuous_ln Y; fun_prop

/-- For `x ≥ L/2` the Marchenko operator annihilates constants. -/
theorem integral_eq_zero {x : ℝ} (hx : L ≤ 2 * x) {k : ℂ} (hk : -Y < k.im) :
    ∫ u, (ln Y u + k)⁻¹ * (mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)) = 0 := by
  have h0 := hY.out
  obtain ⟨c₁, hc₁, b1⟩ := le_mul_norm_sub_sq (a := 0) (Y := Y) (by simpa using h0)
  obtain ⟨c₂, hc₂, b2⟩ := le_mul_norm_sub_sq (a := -k) (Y := Y) (by simp; linarith)
  have hd : ∀ l : ℂ, Y ≤ l.im → DifferentiableAt ℂ
      (fun l => (l + k)⁻¹ * (mpl L g l * cexp (2 * I * l * x))) l := fun l hl => by
    have h1 : l + k ≠ 0 := fun e => by have := congrArg im e; simp at this; linarith
    have h2 := h.differentiableAt_mpl hl
    fun_prop (disch := assumption)
  refine integral_line_eq_zero (F := fun l => (l + k)⁻¹ * (mpl L g l * cexp (2 * I * l * x)))
    (C := n1 L g * (c₁ + c₂)) (fun l hl => (hd l hl).continuousAt.continuousWithinAt)
    (fun l hl => (hd l (le_of_lt hl)).differentiableWithinAt) fun l hl => ?_
  have h1 := b1 l hl
  have h2 := b2 l hl
  rw [sub_zero] at h1
  rw [sub_neg_eq_add] at h2
  set D := 1 + l.re ^ 2 + (l.im - Y) ^ 2
  have hD : 0 < D := by positivity
  have hl1 : 0 < ‖l‖ := by linarith [im_le_norm l]
  have hl2 : 0 < ‖l + k‖ := by
    rw [norm_pos_iff]; intro e; have := congrArg im e; simp at this; linarith
  have h3 : ‖mpl L g l * cexp (2 * I * l * x)‖ ≤ n1 L g * ‖l‖⁻¹ := by
    have e1 : ‖cexp (2 * I * l * x)‖ = Real.exp (-2 * l.im * x) := by rw [Complex.norm_exp]; simp
    have e2 := norm_hat_le h.L0 h.mem (z := -l) (y := l.im) (by linarith) (by simp)
    have h4 : Real.exp (L * l.im) * Real.exp (-2 * l.im * x) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith
    rw [norm_mul, e1]
    calc _ ≤ n1 L g * Real.exp (L * l.im) * ‖l‖⁻¹ * Real.exp (-2 * l.im * x) := by
          gcongr
          exact (h.norm_mpl_le hl).trans (by gcongr)
      _ = n1 L g * ‖l‖⁻¹ * (Real.exp (L * l.im) * Real.exp (-2 * l.im * x)) := by ring
      _ ≤ n1 L g * ‖l‖⁻¹ * 1 := by
          have := n1_nonneg L g; gcongr
      _ = _ := mul_one _
  -- `D ≤ (c₁ + c₂) |l| |l + k|` by the inequality of the means
  have h5 : D ≤ (c₁ + c₂) * (‖l‖ * ‖l + k‖) := by
    rcases le_total ‖l‖ ‖l + k‖ with h6 | h6
    · nlinarith [mul_le_mul_of_nonneg_left h6 hl1.le, mul_pos hl1 hl2]
    · nlinarith [mul_le_mul_of_nonneg_left h6 hl2.le, mul_pos hl1 hl2]
  rw [norm_mul, norm_inv]
  calc _ ≤ ‖l + k‖⁻¹ * (n1 L g * ‖l‖⁻¹) := by gcongr
    _ = n1 L g * (‖l‖ * ‖l + k‖)⁻¹ := by rw [mul_inv]; ring
    _ ≤ n1 L g * ((c₁ + c₂) / D) := by
        have := n1_nonneg L g
        gcongr
        rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by positivity)]
        linarith
    _ = _ := by ring

/-- The function `F` solves the Marchenko equation at `x = 0`. -/
theorem integral_eq_Fh {k : ℂ} (hk : Y ≤ k.im) :
    ∫ u, (ln Y u + k)⁻¹ * (mpl L g (ln Y u) * Fh L g (ln Y u)) = Fh L g k - 1 := by
  have h0 := hY.out
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hk1 : -Y < k.im := by linarith
  have e : ∀ u, (ln Y u + k)⁻¹ * (mpl L g (ln Y u) * Fh L g (ln Y u)) =
      (2 * Real.pi * I)⁻¹ * ((fun v => (Fh L g (ln (-Y) v) - 1) * (ln (-Y) v - k)⁻¹ +
        hat L g 0 / k * ((ln (-Y) v - k)⁻¹ - (ln (-Y) v - 0)⁻¹)) (-u)) := by
    intro u
    have e1 : ln (-Y) (-u) = -ln Y u := by simp [ln]; ring
    have h1 : ln Y u ≠ 0 := ln_ne_zero u
    have h2 : ln Y u + k ≠ 0 := ln_add_ne hk1 u
    have h3 : Fh L g (ln Y u) ≠ 0 := h.Fh_ne (by simp)
    have h4 : -ln Y u - k ≠ 0 := fun e => h2 (by linear_combination -e)
    simp only [e1]
    rw [Fh_eq (neg_ne_zero.2 h1), mpl]
    generalize Fh L g (ln Y u) = X at *
    generalize ln Y u = l at *
    have e5 : (-l - k)⁻¹ = -(l + k)⁻¹ := by rw [← inv_neg]; congr 1; ring
    rw [e5, sub_zero, inv_neg]
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_neg_eq_self (fun v => (Fh L g (ln (-Y) v) - 1) *
    (ln (-Y) v - k)⁻¹ + hat L g 0 / k * ((ln (-Y) v - k)⁻¹ - (ln (-Y) v - 0)⁻¹))]
  have hd : Differentiable ℂ fun z => Fh L g z - 1 := (differentiable_Fh h.L0 h.mem).sub_const 1
  obtain ⟨i1, i2⟩ := cauchy_upper (f := fun z => Fh L g z - 1) (Y := -Y) one_pos
    (fun z _ => hd z) (R := 1) (C := 2 * n1 L g * Real.exp (L * Y))
    (fun z hz hz1 => norm_Fh_sub_le h.L0 h.mem h0.le (by linarith)
      (by rintro rfl; simp at hz1; linarith)) (p := k) hk1
  have i3 : Integrable fun v => (ln (-Y) v - k)⁻¹ - (ln (-Y) v - 0)⁻¹ :=
    integrable_inv_sub_inv (by linarith : k.im ≠ -Y) (by simpa using h0.ne')
  rw [integral_add i1 (i3.const_mul _), i2, integral_const_mul,
    integral_inv_sub_inv_above hk1 (by simpa using h0), mul_zero, add_zero]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end Dat

end HalfLine
