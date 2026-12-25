module

public import HalfLine.JostBounds

/-!
# The regular solution

Existence of the solution with `u(0) = 0`, `u'(0) = 1` for the energy `z² ≠ 0` (a combination of
the Jost solutions `ψ(·,z)` and `ψ(·,-z)`), and an estimate which replaces the continuity of
`u(1,z)` at `z = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℝ}

theorem IsSolution.const_mul {E : ℂ} {f g : ℝ → ℂ} (h : IsSolution q E f g) (c : ℂ) :
    IsSolution q E (fun x => c * f x) (fun x => c * g x) := by
  refine ⟨continuousOn_const.mul h.1, continuousOn_const.mul h.2.1, fun x hx => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [intervalIntegral.integral_const_mul, (h.2.2 x hx).1]; ring
  · beta_reduce
    rw [(h.2.2 x hx).2]
    simp_rw [mul_left_comm _ c]
    rw [intervalIntegral.integral_const_mul]; ring

/-- The regular solution for `z ≠ 0`. -/
def regU (q : ℝ → ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (2 * I * z)⁻¹ * (jostFunction q (-z) * psi q z x - jostFunction q z * psi q (-z) x)

/-- The derivative of the regular solution for `z ≠ 0`. -/
def regU' (q : ℝ → ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (2 * I * z)⁻¹ * (jostFunction q (-z) * psi' q z x - jostFunction q z * psi' q (-z) x)

theorem sol_regU (hq : IsPotential q) (z : ℂ) :
    Sol (cpx (ext0 q)) (z ^ 2) (regU q z) (regU' q z) := by
  have h := sol_psi hq (-z)
  rw [neg_sq] at h
  exact (((sol_psi hq z).const_mul _).sub (h.const_mul _)).const_mul _

theorem regU_zero (hq : IsPotential q) (z : ℂ) : regU q z 0 = 0 := by
  rw [regU, psi_zero hq, psi_zero hq]; ring

theorem regU'_zero (hq : IsPotential q) {z : ℂ} (hz : z ≠ 0) : regU' q z 0 = 1 := by
  have h1 : 2 * I * z ≠ 0 := by simp [hz]
  rw [regU', inv_mul_eq_iff_eq_mul₀ h1]
  linear_combination -jost_wronskian hq z

/-- `|u(x,z)| ≤ C/|z|` for `0 ≤ x ≤ 1` and `0 < |z| ≤ 1`. -/
theorem norm_regU_le (hq : IsPotential q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
    ∀ x ∈ Icc (0 : ℝ) 1, ‖regU q z x‖ ≤ C / ‖z‖ := by
  set G := Real.exp 1 * (growthC (cpx (ext0 q)) 1 * Real.exp ((2 * 1 + 1) * 1)) with hG
  have hG0 : 0 ≤ G := by
    have := growthC_nonneg (cpx (ext0 q)) 1
    positivity
  have hψ : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ x ∈ Icc (0 : ℝ) 1, ‖psi q z x‖ ≤ G := by
    intro z hz x hx
    rw [psi, fP, norm_mul]
    refine mul_le_mul ?_ ((jostA_growth (em_cpx hq) hz x).trans ?_) (norm_nonneg _)
      (Real.exp_pos _).le
    · refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact (mul_le_mul hz hx.2 hx.1 zero_le_one).trans_eq (one_mul 1)
    · have := growthC_nonneg (cpx (ext0 q)) 1
      rw [abs_of_nonneg hx.1]
      gcongr
      exact hx.2
  have hw : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖jostFunction q z‖ ≤ G := fun z hz => by
    rw [← psi_zero hq]; exact hψ z hz 0 (by simp)
  refine ⟨G ^ 2, by positivity, fun z hz hz1 x hx => ?_⟩
  have hz1' : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have h1 : ‖jostFunction q (-z) * psi q z x - jostFunction q z * psi q (-z) x‖ ≤ 2 * G ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h2 := mul_le_mul (hw _ hz1') (hψ z hz1 x hx) (norm_nonneg _) hG0
    have h3 := mul_le_mul (hw _ hz1) (hψ (-z) hz1' x hx) (norm_nonneg _) hG0
    linarith
  rw [regU, norm_mul, norm_inv, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  have h4 : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [inv_mul_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- If the regular solution for `E = 0` vanishes at `1` and has derivative `1` there, then
`u(1,z) = O(|z|)` as `z → 0`. -/
theorem norm_regU_one_le (hq : IsPotential q) {u u' : ℝ → ℂ} (h : IsSolution q 0 u u')
    (h0 : u 0 = 0) (h1 : u 1 = 0) (h1' : u' 1 = 1) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖regU q z 1‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_regU_le hq
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.1.mono Icc_subset_Ici_self)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hs := h.sol hq
  have e : (fun x => if 0 < x then (q x : ℂ) else 0) = cpx (ext0 q) := by
    ext x
    by_cases hx : 0 < x
    · simp [cpx, ext0_of_pos hx, hx]
    · simp [cpx, ext0_of_nonpos (not_lt.1 hx), hx]
  rw [e] at hs
  refine ⟨B * C, fun z hz hz1 => ?_⟩
  have hL := (hs.lagrange (sol_regU hq z)).eq 0 1
  simp only [wr, le_refl, zero_le_one, ite_true, h0, h1, h1', regU_zero hq] at hL
  have h2 : regU q z 1 = z ^ 2 * ∫ x in (0 : ℝ)..1, (if 0 ≤ x then u x else u 0 + u' 0 * x) *
      regU q z x := by
    rw [intervalIntegral.integral_const_mul] at hL
    rw [h0]
    linear_combination -hL
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun x => (if 0 ≤ x then u x else u 0 + u' 0 * x) * regU q z x) (C := B * (C / ‖z‖))
    fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [ite_eq_left hx.1.le, norm_mul]
      exact mul_le_mul (hB x ⟨hx.1.le, hx.2⟩) (hC z hz hz1 x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) hB0
  rw [h2, norm_mul, norm_pow]
  calc ‖z‖ ^ 2 * _ ≤ ‖z‖ ^ 2 * (B * (C / ‖z‖) * |1 - 0|) := by gcongr
    _ = B * C * ‖z‖ := by
      rw [sub_zero, abs_one, mul_one]; field_simp

end HalfLine
