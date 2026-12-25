module

public import HalfLine.LineBounds
public import HalfLine.EvenQuotient

/-!
# Solutions of the homogeneous Marchenko equation

A solution `G` of `G = T φ_x G` extends to a holomorphic function `γ` in `Im k > -Y`, which is
`O(1/|k|)`. The integral of `γ(k) γ(-k)` over the real line is computed through the values of `γ` on
the line `Im l = Y`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The Cauchy transform `∫ f(u) / (l + k) du`, `l = u + iY`. -/
def lineT (Y : ℝ) (f : ℝ → ℂ) (k : ℂ) : ℂ := ∫ u, (ln Y u + k)⁻¹ * f u

variable {Y : ℝ} {f : ℝ → ℂ}

theorem integrable_lineT (hf : Integrable f) {k : ℂ} (hk : -Y < k.im) :
    Integrable fun u => (ln Y u + k)⁻¹ * f u := by
  refine (hf.norm.const_mul (Y + k.im)⁻¹).mono' ?_ (Eventually.of_forall fun u => ?_)
  · exact ((((continuous_ln Y).add continuous_const).inv₀ (ln_add_ne hk)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  · rw [norm_mul]; gcongr; exact norm_inv_ln_add_le (by linarith) le_rfl u

theorem differentiableAt_lineT (hf : Integrable f) {k : ℂ} (hk : -Y < k.im) :
    DifferentiableAt ℂ (lineT Y f) k := by
  have hU : IsOpen {k : ℂ | -Y < k.im} := isOpen_lt continuous_const Complex.continuous_im
  refine (differentiableOn_integral (μ := volume) (F := fun k u => (ln Y u + k)⁻¹ * f u) hU
    (fun k hk => (integrable_lineT hf hk).aestronglyMeasurable) (fun u k hk => ?_) fun k₀ hk₀ => ?_)
    |>.differentiableAt (hU.mem_nhds hk)
  · exact (((differentiableAt_id.const_add _).inv (ln_add_ne hk u)).mul_const _).differentiableWithinAt
  · have h0 : 0 < Y + k₀.im := by have : -Y < k₀.im := hk₀; linarith
    refine ⟨(Y + k₀.im) / 2, by linarith, fun u => ((Y + k₀.im) / 2)⁻¹ * ‖f u‖,
      hf.norm.const_mul _, fun z hz u => ?_⟩
    have h1 : |(z - k₀).im| < (Y + k₀.im) / 2 :=
      (abs_im_le_norm _).trans_lt (by rwa [mem_ball_iff_norm] at hz)
    rw [sub_im] at h1
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact norm_inv_ln_add_le (by linarith) (by linarith [(abs_lt.1 h1).1]) u

theorem norm_mul_lineT_le (hf : Integrable f) {k : ℂ} (hk : -Y < k.im) {C : ℝ}
    (hi : Integrable fun u => ‖(ln Y u + k)⁻¹‖ * (‖ln Y u‖ * ‖f u‖))
    (hC : ∫ u, ‖(ln Y u + k)⁻¹‖ * (‖ln Y u‖ * ‖f u‖) ≤ C) :
    ‖k‖ * ‖lineT Y f k‖ ≤ (∫ u, ‖f u‖) + C := by
  rw [← norm_mul, lineT, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le (hf.norm.add hi) (Eventually.of_forall fun u => ?_)).trans ?_
  · have h0 := ln_add_ne hk u
    have e : k * ((ln Y u + k)⁻¹ * f u) = f u - (ln Y u + k)⁻¹ * (ln Y u * f u) := by
      field_simp; ring
    rw [e]
    refine (norm_sub_le _ _).trans (by simp)
  · simp only [Pi.add_apply]
    rw [integral_add hf.norm hi]
    gcongr

variable [hY : Fact (0 < Y)] {L : ℝ} {g : ℝ → ℂ}

/-- The density of the extension of a solution. -/
def dens (Y L : ℝ) [Fact (0 < Y)] (g : ℝ → ℂ) (x : ℝ) (G : XY Y) (u : ℝ) : ℂ :=
  mpl L g (ln Y u) * cexp (2 * I * ln Y u * x) * G (pt Y u)

/-- The extension of a solution. -/
def ext (Y L : ℝ) [Fact (0 < Y)] (g : ℝ → ℂ) (x : ℝ) (G : XY Y) : ℂ → ℂ := lineT Y (dens Y L g x G)

namespace Dat

variable (h : Dat Y L g) {x : ℝ} (hx : 0 ≤ x) {G : XY Y}
include h

theorem continuous_dens (x : ℝ) (G : XY Y) : Continuous (dens Y L g x G) :=
  (h.continuous_line x).mul (G.continuous.comp continuous_pt)

theorem integrable_dens (x : ℝ) (G : XY Y) : Integrable (dens Y L g x G) := by
  refine ((h.integrable_line x).norm.mul_const ‖G‖).mono'
    (h.continuous_dens x G).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [dens, norm_mul]; gcongr; exact G.norm_coe_le_norm _

theorem differentiableAt_ext {k : ℂ} (hk : -Y < k.im) : DifferentiableAt ℂ (ext Y L g x G) k :=
  differentiableAt_lineT (h.integrable_dens x G) hk

include hx in
theorem ext_bound (G : XY Y) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℂ, 0 ≤ k.im → ‖k‖ * ‖ext Y L g x G k‖ ≤ C := by
  have h0 := hY.out
  set C₁ := √(Real.pi / Y) * (cY Y L * n2 L g) * ‖G‖
  refine ⟨(∫ u, ‖dens Y L g x G u‖) + C₁, ?_, fun k hk => ?_⟩
  · have h1 := cY_nonneg Y L
    have h2 := n2_nonneg L g
    have h3 : 0 ≤ ∫ u, ‖dens Y L g x G u‖ := integral_nonneg fun _ => norm_nonneg _
    positivity
  · obtain ⟨a1, a2⟩ := integral_hat_inv_le h.L0 h.mem (c := k) h0 (by linarith : Y ≤ Y + k.im)
    have hle : ∀ u, ‖(ln Y u + k)⁻¹‖ * (‖ln Y u‖ * ‖dens Y L g x G u‖) ≤
        ‖(ln Y u + k)⁻¹‖ * ‖hat L g (-ln Y u)‖ * ‖G‖ := fun u => by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have e : ‖dens Y L g x G u‖ =
          ‖mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)‖ * ‖G (pt Y u)‖ := norm_mul _ _
      rw [e, ← mul_assoc]
      gcongr
      exacts [h.norm_mul_line_le hx u, G.norm_coe_le_norm _]
    have hi : Integrable fun u => ‖(ln Y u + k)⁻¹‖ * (‖ln Y u‖ * ‖dens Y L g x G u‖) := by
      refine (a1.mul_const ‖G‖).mono' ?_ (Eventually.of_forall fun u => ?_)
      · exact ((((continuous_ln Y).add continuous_const).inv₀
          (ln_add_ne (by linarith))).norm.mul ((continuous_ln Y).norm.mul
            (h.continuous_dens x G).norm)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]; exact hle u
    refine norm_mul_lineT_le (h.integrable_dens x G) (by linarith) hi ?_
    refine (integral_mono hi (a1.mul_const ‖G‖) hle).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right a2 (norm_nonneg _)

theorem ext_eq (hG : Tm (phi0 Y L g x) G = G) {z : KY Y} (hz : (z : ℂ) ≠ 0) :
    ext Y L g x G (z : ℂ)⁻¹ = G z := by
  conv_rhs => rw [← hG]
  rw [h.Tm_phi0, ext, lineT]
  simp only [(ker_inv hz).2, dens, mul_assoc]

theorem ext_ln (hG : Tm (phi0 Y L g x) G = G) (u : ℝ) : ext Y L g x G (ln Y u) = G (pt Y u) := by
  have e : ((pt Y u : KY Y) : ℂ) = (ln Y u)⁻¹ := rfl
  have := h.ext_eq hG (z := pt Y u) (by rw [e]; exact inv_ne_zero (ln_ne_zero u))
  rwa [e, inv_inv] at this

theorem continuous_ext_real : Continuous fun k : ℝ => ext Y L g x G k :=
  continuous_iff_continuousAt.2 fun k => ((h.differentiableAt_ext (k := k)
    (by simpa using hY.out)).continuousAt).comp (f := fun k : ℝ => (k : ℂ))
      continuous_ofReal.continuousAt

include hx in
theorem memLp_ext_real : MemLp (fun k : ℝ => ext Y L g x G k) 2 := by
  obtain ⟨C, -, hC⟩ := h.ext_bound hx G
  refine memLp_of_le_inv (k := fun _ => 0) h.continuous_ext_real MemLp.zero (M := C) (r := 1)
    fun k hk => ?_
  rw [abs_zero, add_zero, le_div_iff₀ (by linarith), mul_comm]
  simpa using hC k (by simp)

include hx in
/-- `∫ γ(k) γ(-k) dk = -2πi ∫ ψ(l) e^{2ilx} γ(l)² du`. -/
theorem integral_ext_mul_ext (G : XY Y) :
    ∫ k : ℝ, ext Y L g x G k * ext Y L g x G (-k) =
      -(2 * Real.pi * I) * ∫ u, dens Y L g x G u * ext Y L g x G (ln Y u) := by
  have h0 := hY.out
  set γ := ext Y L g x G
  set f := dens Y L g x G
  have hγ : MemLp (fun k : ℝ => γ k) 2 := h.memLp_ext_real hx
  have hγ2 : Integrable fun k : ℝ => ‖γ k‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hγ.aestronglyMeasurable).1 hγ
  have hf : Integrable f := h.integrable_dens x G
  -- the kernel as a function of `k`
  obtain ⟨b1, b2⟩ := integral_inv_line_sq (Y := Y) (c := 0) (by simpa using h0)
  simp only [add_zero, zero_im] at b1 b2
  have e0 : ∀ u k : ℝ, ln Y u - k = ln Y (u - k) := fun u k => by simp [ln]; ring
  have c1 : ∀ u : ℝ, Integrable fun k : ℝ => (‖ln Y u - k‖ ^ 2)⁻¹ := fun u => by
    simp_rw [e0]; exact b1.comp_sub_left u
  have c2 : ∀ u : ℝ, ∫ k : ℝ, (‖ln Y u - k‖ ^ 2)⁻¹ = Real.pi / Y := fun u => by
    simp_rw [e0]
    rw [integral_sub_left_eq_self (fun v => (‖ln Y v‖ ^ 2)⁻¹), b2]
  have hne : ∀ u k : ℝ, ln Y u - k ≠ 0 := fun u k => by rw [e0]; exact ln_ne_zero _
  set P : ℝ × ℝ → ℂ := fun p => γ p.1 * ((ln Y p.2 - p.1)⁻¹ * f p.2)
  have hPc : Continuous P := by
    have h1 : Continuous fun p : ℝ × ℝ => ln Y p.2 - (p.1 : ℂ) :=
      ((continuous_ln Y).comp continuous_snd).sub (continuous_ofReal.comp continuous_fst)
    exact (h.continuous_ext_real.comp continuous_fst).mul ((h1.inv₀ fun p => hne _ _).mul
      ((h.continuous_dens x G).comp continuous_snd))
  have hle : ∀ u k : ℝ, ‖P (k, u)‖ ≤ (‖γ k‖ ^ 2 + (‖ln Y u - k‖ ^ 2)⁻¹) * ‖f u‖ := fun u k => by
    simp only [P]
    rw [norm_mul, norm_mul, ← mul_assoc, norm_inv, ← inv_pow]
    gcongr
    nlinarith [sq_nonneg (‖γ k‖ - ‖ln Y u - k‖⁻¹), sq_nonneg ‖γ k‖, sq_nonneg ‖ln Y u - k‖⁻¹]
  have hPu : ∀ u, Integrable fun k => P (k, u) := fun u =>
    ((hγ2.add (c1 u)).mul_const ‖f u‖).mono'
      (hPc.comp (by fun_prop : Continuous fun k : ℝ => (k, u))).aestronglyMeasurable
      (Eventually.of_forall (hle u))
  have hP : Integrable P (volume.prod volume) := by
    refine (integrable_prod_iff' hPc.aestronglyMeasurable).2 ⟨Eventually.of_forall hPu, ?_⟩
    refine (hf.norm.const_mul ((∫ k : ℝ, ‖γ k‖ ^ 2) + Real.pi / Y)).mono' ?_
      (Eventually.of_forall fun u => ?_)
    · exact hPc.norm.aestronglyMeasurable.prod_swap.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine (integral_mono (hPu u).norm ((hγ2.add (c1 u)).mul_const ‖f u‖) (hle u)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_mul_const, integral_add hγ2 (c1 u), c2 u]
  have s1 : ∀ k : ℝ, γ k * γ (-k) = ∫ u, P (k, u) := fun k => by
    simp only [P]
    rw [integral_const_mul]
    congr 1
  have s2 : ∀ u, ∫ k : ℝ, P (k, u) = -(2 * Real.pi * I) * (f u * γ (ln Y u)) := fun u => by
    obtain ⟨C, -, hC⟩ := h.ext_bound hx G
    have := (cauchy_upper (f := γ) (Y := 0) h0 (fun k hk => h.differentiableAt_ext (by linarith))
      (R := 1) (C := C) (fun k hk hk1 => by
        rw [le_div_iff₀ (by linarith), mul_comm]; exact hC k hk) (p := ln Y u) (by simpa using h0)).2
    simp only [ln_zero] at this
    have e : ∀ k : ℝ, P (k, u) = -f u * (γ k * ((k : ℂ) - ln Y u)⁻¹) := fun k => by
      simp only [P]; rw [← neg_sub, inv_neg]; ring
    simp_rw [e]
    rw [integral_const_mul, this]; ring
  simp_rw [s1]
  rw [integral_integral_swap (f := fun k u => P (k, u)) hP]
  simp_rw [s2]
  rw [integral_const_mul]

end Dat

end HalfLine
