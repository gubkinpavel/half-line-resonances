module

public import Mathlib

/-!
# Regularizing factors and the Phragmén–Lindelöf principle

The factor `i / (δ z + i)`, `δ > 0`, is analytic and bounded by one in the closed upper half-plane,
decays as `1/|z|`, and tends to one as `δ → 0`. With its help the Phragmén–Lindelöf principle in the
upper half-plane is extended to functions of polynomial growth.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set Bornology

namespace HalfLine

/-- The regularizing factor `i / (δ z + i)`. -/
def regFac (δ : ℝ) (z : ℂ) : ℂ := I / (δ * z + I)

variable {δ : ℝ} {z : ℂ}

theorem one_le_norm_reg (hδ : 0 ≤ δ) (hz : 0 ≤ z.im) : 1 ≤ ‖(δ : ℂ) * z + I‖ := by
  refine le_trans ?_ (le_trans (le_abs_self _) (abs_im_le_norm _))
  simp; positivity

theorem le_norm_reg (hδ : 0 ≤ δ) (hz : 0 ≤ z.im) : δ * ‖z‖ ≤ ‖(δ : ℂ) * z + I‖ := by
  have h : ‖(δ : ℂ) * z‖ ≤ ‖(δ : ℂ) * z + I‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    have : 0 ≤ δ * z.im := by positivity
    simp; nlinarith
  rwa [norm_mul, norm_real, Real.norm_of_nonneg hδ] at h

theorem reg_ne_zero (hδ : 0 ≤ δ) (hz : 0 ≤ z.im) : (δ : ℂ) * z + I ≠ 0 := fun h => by
  have := one_le_norm_reg hδ hz
  rw [h, norm_zero] at this
  linarith

theorem norm_regFac_le_one (hδ : 0 ≤ δ) (hz : 0 ≤ z.im) : ‖regFac δ z‖ ≤ 1 := by
  rw [regFac, norm_div, norm_I]
  exact div_le_one_of_le₀ (one_le_norm_reg hδ hz) (norm_nonneg _)

/-- `(1 + |z|) |i/(δz+i)| ≤ 1 + 1/δ`. -/
theorem mul_norm_regFac_le (hδ : 0 < δ) (hz : 0 ≤ z.im) :
    (1 + ‖z‖) * ‖regFac δ z‖ ≤ 1 + 1 / δ := by
  have h1 := one_le_norm_reg hδ.le hz
  have h2 := le_norm_reg hδ.le hz
  rw [regFac, norm_div, norm_I, mul_one_div, div_le_iff₀ (by linarith)]
  have h3 : ‖z‖ ≤ 1 / δ * ‖(δ : ℂ) * z + I‖ := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]; linarith
  linarith

theorem differentiableAt_regFac (hδ : 0 ≤ δ) (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ (regFac δ) z := by
  unfold regFac
  have := reg_ne_zero hδ hz
  fun_prop (disch := assumption)

theorem tendsto_regFac (z : ℂ) : Tendsto (fun δ : ℝ => regFac δ z) (𝓝[>] 0) (𝓝 1) := by
  have : ContinuousAt (fun δ : ℝ => regFac δ z) 0 := by
    unfold regFac
    fun_prop (disch := simp)
  have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [regFac] using h

theorem continuous_regFac_real (hδ : 0 ≤ δ) : Continuous fun x : ℝ => regFac δ x :=
  continuous_iff_continuousAt.2 fun x =>
    (differentiableAt_regFac hδ (by simp : 0 ≤ (x : ℂ).im)).continuousAt.comp
      continuous_ofReal.continuousAt

/-- The Phragmén–Lindelöf principle for bounded functions in the upper half-plane. -/
theorem norm_le_of_upper_half_plane_of_bounded {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f {z | 0 < z.im})
    {B M : ℝ} (hg : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ B) (hr : ∀ x : ℝ, ‖f x‖ ≤ M)
    (hz : 0 ≤ z.im) : ‖f z‖ ≤ M := by
  have him : ∀ w : ℂ, (I * w).im = w.re := fun w => by simp
  have hd' : DiffContOnCl ℂ (fun w => f (I * w)) {w | 0 < w.re} := by
    refine hd.comp (differentiable_id.const_mul I).diffContOnCl fun w hw => ?_
    simpa using hw
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := fun w => f (I * w))
    (C := M) (z := -I * z) hd' ⟨0, by norm_num, 0, ?_⟩ ?_ (fun x => ?_) (by simpa using hz)
  · simpa [← mul_assoc] using h
  · refine Asymptotics.IsBigO.of_bound B ?_
    refine mem_inf_of_right fun w hw => ?_
    simpa using hg (I * w) (by rw [him]; exact le_of_lt hw)
  · refine ⟨B, eventually_map.2 ?_⟩
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact hg _ (by rw [him]; simpa using hx)
  · have : I * (x * I) = ((-x : ℝ) : ℂ) := by
      rw [mul_left_comm, I_mul_I]; push_cast; ring
    simp only [this]; exact hr _

/-- Phragmén–Lindelöf in the upper half-plane for functions of polynomial growth. -/
theorem norm_le_of_upper_half_plane {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f {z | 0 < z.im})
    {C M : ℝ} {N : ℕ} (hg : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C * (1 + ‖z‖) ^ N)
    (hr : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) : ‖f z‖ ≤ M := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0 (by simp))
  have h1 : ∀ δ : ℝ, 0 < δ → ‖regFac δ z ^ N * f z‖ ≤ M := by
    intro δ hδ
    refine norm_le_of_upper_half_plane_of_bounded (f := fun z => regFac δ z ^ N * f z)
      (B := C * (1 + 1 / δ) ^ N) ?_ (fun w hw => ?_) (fun x => ?_) hz
    · have hr : ∀ w ∈ {z : ℂ | 0 ≤ z.im}, DifferentiableAt ℂ (fun z => regFac δ z ^ N) w :=
        fun w hw => (differentiableAt_regFac hδ.le hw).pow N
      have hcl : closure {z : ℂ | 0 < z.im} = {z | 0 ≤ z.im} := closure_setOfPred_lt_im 0
      have h2 : DiffContOnCl ℂ (fun z => regFac δ z ^ N) {z : ℂ | 0 < z.im} := by
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · exact (hr w (le_of_lt (show 0 < w.im from hw))).differentiableWithinAt
        · rw [hcl] at hw; exact (hr w hw).continuousAt.continuousWithinAt
      exact h2.smul hd
    · calc ‖regFac δ w ^ N * f w‖ ≤ ‖regFac δ w‖ ^ N * (C * (1 + ‖w‖) ^ N) := by
            rw [norm_mul, norm_pow]; gcongr; exact hg w hw
        _ = C * ((1 + ‖w‖) * ‖regFac δ w‖) ^ N := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr; exact mul_norm_regFac_le hδ hw
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (norm_regFac_le_one hδ.le (by simp)))).trans (hr x)
  have h2 := (((tendsto_regFac z).pow N).mul_const (f z)).norm
  rw [one_pow, one_mul] at h2
  exact le_of_tendsto h2 (eventually_nhdsWithin_of_forall fun δ hδ => h1 δ hδ)

end HalfLine
