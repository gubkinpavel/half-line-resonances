module

public import Mathlib

/-!
# The Riemann sum in Section 6.3

The integral of `1/(-i/2 - πt)` over `[-1,1]` equals `i c_*`, `c_* = (2/π) arctan 2π`, and the sums
`∑_{|j| ≤ M} 1/(ξ - πj)` converge to it when `ξ/M → -i/2`, with an explicit error.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The constant `c_*` of (6.14). -/
def cStar : ℝ := 2 / Real.pi * Real.arctan (2 * Real.pi)

theorem cStar_pos : 0 < cStar := by
  have := Real.pi_pos
  exact mul_pos (by positivity) (Real.arctan_pos.2 (by positivity))

theorem cStar_integral :
    ∫ t in (-1 : ℝ)..1, (-(I / 2) - Real.pi * t : ℂ)⁻¹ = I * cStar := by
  have hp := Real.pi_pos
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpos : ∀ t : ℝ, 0 < Real.pi ^ 2 * t ^ 2 + 1 / 4 := fun t => by positivity
  have hinv : ∀ t : ℝ, (-(I / 2) - Real.pi * t : ℂ)⁻¹ =
      ((-(Real.pi * t) / (Real.pi ^ 2 * t ^ 2 + 1 / 4) : ℝ) : ℂ) +
        I * ((1 / 2 / (Real.pi ^ 2 * t ^ 2 + 1 / 4) : ℝ) : ℂ) := by
    intro t
    have h1 : ((Real.pi ^ 2 * t ^ 2 + 1 / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos t).ne'
    refine inv_eq_of_mul_eq_one_right ?_
    rw [ofReal_div, ofReal_div, ← mul_div_assoc, ← add_div, ← mul_div_assoc, div_eq_one_iff_eq h1]
    push_cast
    linear_combination (-1 / 4 : ℂ) * I_sq
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun t : ℝ => ((-(1 / (2 * Real.pi)) * Real.log (Real.pi ^ 2 * t ^ 2 + 1 / 4) : ℝ) : ℂ) +
        I * ((1 / Real.pi * Real.arctan (2 * Real.pi * t) : ℝ) : ℂ))
      ((-(I / 2) - Real.pi * t : ℂ)⁻¹) t := by
    intro t _
    rw [hinv t]
    have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * Real.pi)) *
        Real.log (Real.pi ^ 2 * t ^ 2 + 1 / 4))
        (-(Real.pi * t) / (Real.pi ^ 2 * t ^ 2 + 1 / 4)) t := by
      have h2 : HasDerivAt (fun t : ℝ => Real.pi ^ 2 * t ^ 2 + 1 / 4)
          (Real.pi ^ 2 * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (Real.pi ^ 2)).add_const (1 / 4)
      convert (h2.log (hpos t).ne').const_mul (-(1 / (2 * Real.pi))) using 1
      field_simp
    have h3 : HasDerivAt (fun t : ℝ => 1 / Real.pi * Real.arctan (2 * Real.pi * t))
        (1 / 2 / (Real.pi ^ 2 * t ^ 2 + 1 / 4)) t := by
      have h4 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      convert h4.arctan.const_mul (1 / Real.pi) using 1
      have := (hpos t).ne'
      have h5 : 1 + (2 * Real.pi * t) ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    exact h1.ofReal_comp.add (h3.ofReal_comp.const_mul I)
  have hne : ∀ t : ℝ, (-(I / 2) - Real.pi * t : ℂ) ≠ 0 := fun t h => by
    have := congrArg Complex.im h
    simp at this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Continuous.inv₀ (by fun_prop) hne).intervalIntegrable _ _)]
  rw [cStar, mul_neg, mul_one, Real.arctan_neg, neg_one_sq, one_pow]
  push_cast
  ring

theorem le_norm_sub_pi {η : ℂ} (hη : η.im ≤ -(1 / 4)) (t : ℝ) : 1 / 4 ≤ ‖η - Real.pi * t‖ := by
  have h := abs_im_le_norm (η - Real.pi * t)
  have h1 : (η - Real.pi * t).im = η.im := by simp
  rw [h1, abs_of_nonpos (by linarith)] at h
  linarith

theorem norm_inv_sub_inv_pi_le {η η' : ℂ} (hη : η.im ≤ -(1 / 4)) (hη' : η'.im ≤ -(1 / 4))
    (s t : ℝ) : ‖(η - Real.pi * s)⁻¹ - (η' - Real.pi * t)⁻¹‖ ≤
      16 * (‖η - η'‖ + Real.pi * |s - t|) := by
  have h1 := le_norm_sub_pi hη s
  have h2 := le_norm_sub_pi hη' t
  have h3 : η - Real.pi * s ≠ 0 := norm_pos_iff.1 (by linarith)
  have h4 : η' - Real.pi * t ≠ 0 := norm_pos_iff.1 (by linarith)
  have h5 : (η' - Real.pi * t) - (η - Real.pi * s) = -(η - η') + ((Real.pi * (s - t) : ℝ) : ℂ) := by
    push_cast; ring
  have h6 : ‖(η' - Real.pi * t) - (η - Real.pi * s)‖ ≤ ‖η - η'‖ + Real.pi * |s - t| := by
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
  rw [inv_sub_inv h3 h4, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  have h7 : 1 / 16 ≤ ‖η - Real.pi * s‖ * ‖η' - Real.pi * t‖ := by
    calc (1 / 16 : ℝ) = 1 / 4 * (1 / 4) := by norm_num
      _ ≤ _ := by gcongr
  have h8 : 0 ≤ ‖η - η'‖ + Real.pi * |s - t| := (norm_nonneg _).trans h6
  nlinarith

/-- The Riemann sums: `ξ = M η` with `η` close to `-i/2`. -/
theorem norm_riemann_le {M : ℕ} (hM : 0 < M) {η : ℂ} (hη : η.im ≤ -(1 / 4)) :
    ‖∑ j ∈ Finset.range (2 * M + 1), (M * η - Real.pi * ((j : ℝ) - M : ℝ))⁻¹ - I * cStar‖ ≤
      32 * ‖η + I / 2‖ + 132 / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set p : ℕ → ℝ := fun j => ((j : ℝ) - M) / M with hp
  have hη0 : (-(I / 2) : ℂ).im ≤ -(1 / 4) := by simp; norm_num
  have hscale : ∀ j : ℕ, (M * η - Real.pi * ((j : ℝ) - M : ℝ))⁻¹ =
      (M : ℂ)⁻¹ * (η - Real.pi * p j)⁻¹ := by
    intro j
    rw [← mul_inv]
    congr 1
    simp only [hp]
    push_cast
    field_simp
  have hc : Continuous fun t : ℝ => (-(I / 2) - Real.pi * t : ℂ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => norm_pos_iff.1 (by linarith [le_norm_sub_pi hη0 t])
  have hstep : ∀ j, p (j + 1) - p j = 1 / M := fun j => by
    simp only [hp]; push_cast; field_simp; ring
  have hint : ∑ j ∈ Finset.range (2 * M), ∫ t in p j..p (j + 1),
      (-(I / 2) - Real.pi * t : ℂ)⁻¹ = I * cStar := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun j _ => hc.intervalIntegrable _ _,
      ← cStar_integral]
    congr 1
    · simp only [hp]; push_cast; field_simp; ring
    · simp only [hp]; push_cast; field_simp; ring
  have hterm : ∀ j ∈ Finset.range (2 * M), ‖(M * η - Real.pi * ((j : ℝ) - M : ℝ))⁻¹ -
      ∫ t in p j..p (j + 1), (-(I / 2) - Real.pi * t : ℂ)⁻¹‖ ≤
      16 * (‖η + I / 2‖ + Real.pi * (1 / M)) * (1 / M) := by
    intro j _
    have h1 : (M * η - Real.pi * ((j : ℝ) - M : ℝ))⁻¹ =
        ∫ t in p j..p (j + 1), (η - Real.pi * p j)⁻¹ := by
      rw [hscale, intervalIntegral.integral_const, hstep, Complex.real_smul]
      push_cast
      rw [one_div]
    rw [h1, ← intervalIntegral.integral_sub (by simp) (hc.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 16 * (‖η + I / 2‖ +
      Real.pi * (1 / M))) fun t ht => ?_).trans ?_
    · have hle : p j ≤ p (j + 1) := by
        have := hstep j
        have h2 : (0 : ℝ) < 1 / M := by positivity
        linarith
      rw [uIoc_of_le hle] at ht
      have h3 : |p j - t| ≤ 1 / M := by
        rw [abs_sub_comm, abs_of_pos (by linarith [ht.1])]
        linarith [ht.2, hstep j]
      refine (norm_inv_sub_inv_pi_le hη hη0 _ _).trans ?_
      rw [sub_neg_eq_add]
      gcongr
    · rw [hstep, abs_of_pos (by positivity)]
  rw [Finset.sum_range_succ, ← hint, add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hlast : ‖(M * η - Real.pi * (((2 * M : ℕ) : ℝ) - M : ℝ))⁻¹‖ ≤ 4 / M := by
    rw [hscale, norm_mul, norm_inv, norm_inv, Complex.norm_natCast]
    have := le_norm_sub_pi hη (p (2 * M))
    calc _ ≤ (M : ℝ)⁻¹ * (1 / 4 : ℝ)⁻¹ := by gcongr
      _ = _ := by field_simp
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ hterm) hlast).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have h1 : (2 * (M : ℝ)) * (16 * (‖η + I / 2‖ + Real.pi * (1 / M)) * (1 / M)) =
      32 * ‖η + I / 2‖ + 32 * Real.pi / M := by field_simp; ring
  rw [h1, add_assoc, ← add_div]
  gcongr
  linarith [Real.pi_lt_four]

end HalfLine
