module

public import HalfLine.LineTransform

/-!
# Injectivity of the Marchenko operator

If `F` has the analytic properties `JData` of a Jost function and `x ≥ 0`, then the homogeneous
Marchenko equation has only the zero solution. This is the pairing argument: for a real solution
`h(k) = e^{ikx} γ(k)` the integral of `|h|² - (F(-k)/F(k)) h²` over the real line has nonnegative real
part, and by the residue theorem it equals a nonpositive sum over the zeros of `F` in the upper
half-plane.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {Y : ℝ} [hY : Fact (0 < Y)] {L : ℝ} {g : ℝ → ℂ} {K : Finset ℝ} {x : ℝ} {G : XY Y}

namespace Dat

variable (h : Dat Y L g) (hF : JData (Fh L g) K)
include h

theorem lt_of_mem (hF : JData (Fh L g) K) : ∀ κ ∈ K, κ < Y := fun κ hκ => by
  by_contra hlt
  exact h.Fh_ne (l := κ * I) (by simpa using hlt) (hF.eig κ hκ).1

/-- The integrand `(F(-k)/F(k)) e^{2ikx} γ(k)²`. -/
theorem mpl_eq {l : ℂ} (hl : Y ≤ l.im) : -(2 * Real.pi * I) * mpl L g l =
    (Fh L g (-l) - (1 + hat L g 0 / l)) / Fh L g l := by
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl; linarith [hY.out]
  have h1 := h.Fh_ne hl
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Fh_eq (neg_ne_zero.2 hl0), mpl]
  field_simp
  ring

include hF

theorem simplePoles (x : ℝ) (G : XY Y) :
    SimplePoles (fun k => Fh L g (-k) * (cexp (2 * I * k * x) * ext Y L g x G k ^ 2) / Fh L g k) K
      (fun κ => Fh L g (-(κ * I)) * (cexp (2 * I * (κ * I) * x) * ext Y L g x G (κ * I) ^ 2) /
        deriv (Fh L g) (κ * I)) := by
  have h0 := hY.out
  have hN : ∀ k : ℂ, -Y < k.im → DifferentiableAt ℂ
      (fun k => Fh L g (-k) * (cexp (2 * I * k * x) * ext Y L g x G k ^ 2)) k := fun k hk => by
    have h1 : DifferentiableAt ℂ (fun k => Fh L g (-k)) k :=
      (hF.diff (-k)).comp k differentiable_neg.differentiableAt
    have h2 : DifferentiableAt ℂ (ext Y L g x G) k := h.differentiableAt_ext hk
    fun_prop
  refine ⟨hF.pos, fun k hk => ?_, fun k hk hkZ => ?_, ?_, fun κ hκ => ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 k, -Y < z.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
        simp only [mem_ofPred_eq]; linarith)
    filter_upwards [nhdsWithin_le_nhds h1, hF.eventually_ne k] with z hz hz'
    exact (hN z hz).div (hF.diff z) hz'
  · exact (hN k (by linarith)).div (hF.diff k) (hF.ne_of_notMem hk hkZ)
  · exact hF.tendsto_zero (hN 0 (by simpa using h0)).continuousAt fun e => by simp [e]
  · exact hF.tendsto_simple (hN (κ * I) (by simpa using by linarith [hF.pos κ hκ])).continuousAt
      (hF.eig κ hκ).1 (hF.deriv_ne hκ)

/-- The bound for the integrand in the strip `0 ≤ Im k ≤ Y`. -/
theorem quotient_bound (hx : 0 ≤ x) (G : XY Y) : ∃ R C : ℝ, ∀ k ∈ strip 0 Y, R ≤ |k.re| →
    ‖Fh L g (-k) * (cexp (2 * I * k * x) * ext Y L g x G k ^ 2) / Fh L g k‖ ≤
      C / (1 + k.re ^ 2) := by
  have h0 := hY.out
  obtain ⟨C, hC0, hC⟩ := h.ext_bound hx G
  obtain ⟨R, hR1, hR⟩ := hF.norm_ge
  set M := 1 + 2 * n1 L g * Real.exp (L * Y)
  have hM : 0 ≤ M := by have := n1_nonneg L g; positivity
  refine ⟨R, 4 * M * C ^ 2, fun k hk hRk => ?_⟩
  have h1 : R ≤ ‖k‖ := hRk.trans (abs_re_le_norm k)
  have h2 : 1 ≤ ‖k‖ := hR1.trans h1
  have h3 := hR k hk.1 h1
  have h4 : ‖Fh L g (-k)‖ ≤ M := by
    have e1 := norm_Fh_sub_le h.L0 h.mem h0.le (z := -k) (by simpa using hk.2)
      (neg_ne_zero.2 (by rintro rfl; simp at h2; linarith))
    rw [norm_neg] at e1
    have e2 : 2 * n1 L g * Real.exp (L * Y) / ‖k‖ ≤ 2 * n1 L g * Real.exp (L * Y) :=
      div_le_self (by have := n1_nonneg L g; positivity) h2
    have e3 := norm_sub_norm_le (Fh L g (-k)) 1
    rw [norm_one] at e3
    simp only [M]; linarith
  have h5 : ‖cexp (2 * I * k * x)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ k.im * x := mul_nonneg hk.1 hx
    simp; linarith
  have h6 : ‖ext Y L g x G k‖ ≤ C / ‖k‖ := by
    rw [le_div_iff₀ (by linarith), mul_comm]; exact hC k hk.1
  have h7 : k.re ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm k) 2
  rw [norm_div, norm_mul, norm_mul, norm_pow]
  calc _ ≤ M * (1 * (C / ‖k‖) ^ 2) / (1 / 2) := by gcongr
    _ = 2 * M * C ^ 2 / ‖k‖ ^ 2 := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : 1 + k.re ^ 2 ≤ 2 * ‖k‖ ^ 2 := by nlinarith
      calc 2 * M * C ^ 2 * (1 + k.re ^ 2) ≤ 2 * M * C ^ 2 * (2 * ‖k‖ ^ 2) := by gcongr
        _ = _ := by ring

omit hF in
/-- The part of the integrand that is holomorphic above the line has zero integral. -/
theorem integral_upper_part (hx : 0 ≤ x) (G : XY Y) :
    ∫ u, (1 + hat L g 0 / ln Y u) / Fh L g (ln Y u) *
      (cexp (2 * I * ln Y u * x) * ext Y L g x G (ln Y u) ^ 2) = 0 := by
  have h0 := hY.out
  obtain ⟨C, hC0, hC⟩ := h.ext_bound hx G
  obtain ⟨c, hc, hcb⟩ := le_mul_norm_sub_sq (a := 0) (Y := Y) (by simpa using h0)
  have hd : ∀ l : ℂ, Y ≤ l.im → DifferentiableAt ℂ (fun l => (1 + hat L g 0 / l) / Fh L g l *
      (cexp (2 * I * l * x) * ext Y L g x G l ^ 2)) l := fun l hl => by
    have h1 : l ≠ 0 := by rintro rfl; simp at hl; linarith
    have h2 := h.Fh_ne hl
    have h3 := differentiable_Fh h.L0 h.mem l
    have h4 : DifferentiableAt ℂ (ext Y L g x G) l := h.differentiableAt_ext (by linarith)
    fun_prop (disch := assumption)
  refine integral_line_eq_zero (F := fun l => (1 + hat L g 0 / l) / Fh L g l *
    (cexp (2 * I * l * x) * ext Y L g x G l ^ 2)) (C := 4 * C ^ 2 * c)
    (fun l hl => (hd l hl).continuousAt.continuousWithinAt)
    (fun l hl => (hd l (le_of_lt hl)).differentiableWithinAt) fun l hl => ?_
  have h1 := hcb l hl
  rw [sub_zero] at h1
  set D := 1 + l.re ^ 2 + (l.im - Y) ^ 2
  have hD : 0 < D := by positivity
  have hYl : Y ≤ ‖l‖ := hl.trans (im_le_norm l)
  have hl1 : 0 < ‖l‖ := by linarith
  have h2 := (h.half_le hl).1
  have h3 : ‖1 + hat L g 0 / l‖ ≤ 2 := by
    have e1 := norm_hat_le h.L0 h.mem (z := 0) (y := 0) le_rfl (by simp)
    rw [mul_zero, Real.exp_zero, mul_one] at e1
    refine (norm_add_le _ _).trans ?_
    have e2 : ‖hat L g 0 / l‖ ≤ 1 := by
      rw [norm_div, div_le_one hl1]; linarith [h.big, n1_nonneg L g]
    rw [norm_one]; linarith
  have h5 : ‖cexp (2 * I * l * x)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ l.im * x := mul_nonneg (by linarith) hx
    simp; linarith
  have h6 : ‖ext Y L g x G l‖ ≤ C / ‖l‖ := by
    rw [le_div_iff₀ hl1, mul_comm]; exact hC l (by linarith)
  rw [norm_mul, norm_div, norm_mul, norm_pow]
  calc _ ≤ 2 / (1 / 2) * (1 * (C / ‖l‖) ^ 2) := by gcongr
    _ = 4 * C ^ 2 / ‖l‖ ^ 2 := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) hD]
      calc 4 * C ^ 2 * D ≤ 4 * C ^ 2 * (c * ‖l‖ ^ 2) := by gcongr
        _ = _ := by ring

/-- The pairing identity. -/
theorem pairing_identity (hx : 0 ≤ x) (hG : Tm (phi0 Y L g x) G = G) :
    Integrable (fun k : ℝ => ext Y L g x G k * ext Y L g x G (-k) -
        Fh L g (-k) * (cexp (2 * I * k * x) * ext Y L g x G k ^ 2) / Fh L g k) ∧
    ∫ k : ℝ, (ext Y L g x G k * ext Y L g x G (-k) -
        Fh L g (-k) * (cexp (2 * I * k * x) * ext Y L g x G k ^ 2) / Fh L g k) =
      -∑ κ ∈ K, 2 * Real.pi * I * (Fh L g (-(κ * I)) *
        (cexp (2 * I * (κ * I) * x) * ext Y L g x G (κ * I) ^ 2) / deriv (Fh L g) (κ * I)) := by
  have h0 := hY.out
  set γ := ext Y L g x G
  have hln : ∀ u, γ (ln Y u) = G (pt Y u) := h.ext_ln hG
  obtain ⟨R, C, hb⟩ := h.quotient_bound hF hx G
  obtain ⟨i1, i2, i3⟩ := (h.simplePoles hF x G).integral_strip h0.le (h.lt_of_mem hF) hb
  have hγ : MemLp (fun k : ℝ => γ k) 2 := h.memLp_ext_real hx
  have i4 : Integrable fun k : ℝ => γ k * γ (-k) := by
    have h1 : MemLp (fun k : ℝ => γ (-k)) 2 := by
      have := memLp_comp_neg hγ
      simpa using this
    exact hγ.integrable_mul h1
  have hd : Integrable fun u => dens Y L g x G u * γ (ln Y u) := by
    have := (h.integrable_dens x G).norm.mul_const ‖G‖
    refine this.mono' ((h.integrable_dens x G).aestronglyMeasurable.mul ?_)
      (Eventually.of_forall fun u => ?_)
    · have : (fun u => γ (ln Y u)) = fun u => G (pt Y u) := funext hln
      rw [this]; exact (G.continuous.comp continuous_pt).aestronglyMeasurable
    · rw [norm_mul]; gcongr; rw [hln]; exact G.norm_coe_le_norm _
  have key : ∫ k : ℝ, γ k * γ (-k) =
      ∫ u, Fh L g (-ln Y u) * (cexp (2 * I * ln Y u * x) * γ (ln Y u) ^ 2) / Fh L g (ln Y u) := by
    have e1 := h.integral_upper_part hx G
    have e2 : ∀ u, (1 + hat L g 0 / ln Y u) / Fh L g (ln Y u) *
        (cexp (2 * I * ln Y u * x) * γ (ln Y u) ^ 2) =
        Fh L g (-ln Y u) * (cexp (2 * I * ln Y u * x) * γ (ln Y u) ^ 2) / Fh L g (ln Y u) +
          2 * Real.pi * I * (dens Y L g x G u * γ (ln Y u)) := fun u => by
      have e3 := h.mpl_eq (l := ln Y u) (by simp)
      have e4 : dens Y L g x G u = mpl L g (ln Y u) * cexp (2 * I * ln Y u * x) * γ (ln Y u) := by
        rw [hln]; rfl
      rw [e4]
      linear_combination (cexp (2 * I * ln Y u * x) * γ (ln Y u) ^ 2) * e3
    change ∫ u, (1 + hat L g 0 / ln Y u) / Fh L g (ln Y u) *
        (cexp (2 * I * ln Y u * x) * γ (ln Y u) ^ 2) = 0 at e1
    simp_rw [e2] at e1
    rw [integral_add i2 (hd.const_mul _), integral_const_mul] at e1
    rw [h.integral_ext_mul_ext hx G]
    linear_combination -e1
  refine ⟨i4.sub i1, ?_⟩
  rw [integral_sub i4 i1, key, ← i3]
  ring

end Dat

end HalfLine
