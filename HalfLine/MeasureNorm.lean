module

public import HalfLine.MeasureKernel

/-!
# The function `Q` (conclusion of Section 4.3)

From the representation of Lemma 4.1 we obtain `Q ∈ L¹ ∩ L²`, `∫ Q = 0` and `x² Q - β ∈ L²`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {ε ℓ σ : ℝ} {S : ℂ → ℕ}

theorem cKr_le_pker (hε : 0 < ε) (x t : ℝ) :
    cKr ε x t ^ 2 ≤ 1 / (2 * ε) * pker (cphi ε t) x ∧
      (‖(x : ℂ) - cphi ε t‖ ^ 2)⁻¹ ≤ 1 / (2 * ε) * pker (cphi ε t) x := by
  have h1 := le_ch hε t
  have h2 := norm_sub_ofReal_ge_ch hε x t
  have h3 := norm_sub_cphi_pos hε x t
  have h4 := ch_pos hε t
  rw [← cKr_eq_pker, cKr_eq]
  set r := ‖(x : ℂ) - cphi ε t‖
  constructor
  · rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : ch ε t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h4.le h2 2
    calc ch ε t ^ 2 * (2 * ε * r ^ 2) ≤ r ^ 2 * (ch ε t * r ^ 2) := by gcongr
      _ = _ := by ring
  · rw [div_mul_div_comm, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos h3 2]

theorem cphi_im_neg_cOmega (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {z : ℂ} (hz : z ∈ cOmega ε) :
    (cphi ε z).im < 0 ∧ 0 < (cpsi ε z).im := by
  have h1 := (abs_le.1 ((abs_im_le_norm _).trans (norm_cphi_vert hε hε' hz))).2
  have h2 := (abs_le.1 ((abs_im_le_norm _).trans (norm_cpsi_vert hε hε' hz))).1
  have h3 := ch_pos hε z.re
  have h4 : (cphi ε z.re).im = -ch ε z.re := by rw [cphi_ofReal]; simp
  have h5 : (cpsi ε z.re).im = ch ε z.re := by rw [cpsi_eq_conj, conj_im, h4, neg_neg]
  rw [sub_im, h4] at h1
  rw [sub_im, h5] at h2
  constructor <;> linarith

/-- `∫ K_x(z) dx = π` for all `z ∈ Ω`, from the elementary integral of a difference of simple
fractions. -/
theorem integral_cK_dx (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {z : ℂ} (hz : z ∈ cOmega ε) :
    ∫ x : ℝ, cK ε x z = Real.pi := by
  obtain ⟨h1, h2⟩ := cphi_im_neg_cOmega hε hε' hz
  have h3 := integral_inv_sub_inv (Y := 0) h1 h2
  simp_rw [ln_zero] at h3
  have h4 : ∀ x : ℝ, cK ε x z = -(2 * I)⁻¹ * ((x - cphi ε z : ℂ)⁻¹ - (x - cpsi ε z : ℂ)⁻¹) :=
    fun x => by
      have := sub_cphi_ne hε hε' hz x
      have := sub_cpsi_ne hε hε' hz x
      rw [cK_eq, cHz_eq]
      field_simp
      ring
  simp_rw [h4]
  rw [integral_const_mul, h3]
  field_simp

/-- The kernel `x² K_x(z) - h(z)`. -/
theorem sq_mul_cK_sub (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {z : ℂ} (hz : z ∈ cOmega ε) (x : ℝ) :
    x ^ 2 * cK ε x z - cHz ε z =
      2 * cAz ε z * ((x - cAz ε z) * cK ε x z) + (cAz ε z ^ 2 - cHz ε z ^ 2) * cK ε x z := by
  have h1 := mul_ne_zero (sub_cphi_ne hε hε' hz x) (sub_cpsi_ne hε hε' hz x)
  have h2 : cK ε x z * (((x : ℂ) - cphi ε z) * (x - cpsi ε z)) = cHz ε z := by
    rw [cK_eq, div_mul_cancel₀ _ h1]
  rw [cphi_eq, cpsi_eq] at h2
  linear_combination h2 + cK ε x z * cHz ε z ^ 2 * I_sq

theorem norm_sub_mul_cK_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {z : ℂ} (hz : z ∈ cOmega ε) (x : ℝ) :
    ‖((x : ℂ) - cAz ε z) * cK ε x z‖ ≤ 2 * ch ε z.re / ‖(x : ℂ) - cphi ε z.re‖ := by
  have n1 := sub_cphi_ne hε hε' hz x
  have n2 := sub_cpsi_ne hε hε' hz x
  have h1 : ((x : ℂ) - cAz ε z) * cK ε x z =
      cHz ε z / 2 * ((x - cphi ε z : ℂ)⁻¹ + (x - cpsi ε z : ℂ)⁻¹) := by
    rw [cK_eq, cAz_eq]; field_simp; ring
  have h2 := norm_cHz_le hε hε' hz
  have h3 := norm_sub_cphi_pos hε x z.re
  have h4 := norm_sub_cphi_ge hε hε' hz x
  have h5 := norm_sub_cpsi_ge hε hε' hz x
  have h6 := ch_pos hε z.re
  set r := ‖(x : ℂ) - cphi ε z.re‖
  have h7 : ‖((x : ℂ) - cphi ε z)⁻¹‖ ≤ (3 / 4 * r)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by positivity) h4
  have h8 : ‖((x : ℂ) - cpsi ε z)⁻¹‖ ≤ (3 / 4 * r)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by positivity) h5
  rw [h1, norm_mul, norm_div, norm_ofNat]
  calc _ ≤ 5 / 4 * ch ε z.re / 2 * ((3 / 4 * r)⁻¹ + (3 / 4 * r)⁻¹) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add h7 h8)
    _ = 5 / 3 * ch ε z.re / r := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

/-- The estimate of the kernel `x² K_x(z) - h(z)`. -/
theorem norm_sq_mul_cK_sub_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {z : ℂ} (hz : z ∈ cOmega ε) (x : ℝ) :
    ‖(x : ℂ) ^ 2 * cK ε x z - cHz ε z‖ ≤ 110 * (1 + z.re ^ 2) / ‖(x : ℂ) - cphi ε z.re‖ := by
  have h1 := norm_sub_mul_cK_le hε hε' hz x
  have h2 := norm_cK_le hε hε' hz x
  have h3 := norm_cAz_le hε hε' hz
  have h4 := norm_cHz_le hε hε' hz
  have h5 := ch_le_linear hε hε' z.re
  have h6 := norm_sub_cphi_pos hε x z.re
  have h7 := norm_sub_ofReal_ge_ch hε x z.re
  have h8 := ch_pos hε z.re
  rw [cKr_eq] at h2
  rw [sq_mul_cK_sub hε hε' hz]
  set r := ‖(x : ℂ) - cphi ε z.re‖
  set s := 1 + |z.re| with hs
  have hs0 : 0 < s := by positivity
  have h9 : ch ε z.re ≤ 2 * s := by linarith [abs_nonneg z.re]
  have h10 : ‖cK ε x z‖ ≤ 3 / r := by
    refine h2.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) h6]
    nlinarith
  have h11 : ‖cAz ε z ^ 2 - cHz ε z ^ 2‖ ≤ (2 * s) ^ 2 + (3 * s) ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    gcongr
    linarith
  have h12 : s ^ 2 ≤ 2 * (1 + z.re ^ 2) := by
    rw [hs, ← sq_abs z.re]; nlinarith [sq_nonneg (|z.re| - 1)]
  calc _ ≤ 2 * (2 * s) * (2 * (2 * s) / r) + ((2 * s) ^ 2 + (3 * s) ^ 2) * (3 / r) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, norm_ofNat]
          have : 2 * ch ε z.re / r ≤ 2 * (2 * s) / r := by gcongr
          exact mul_le_mul (by linarith) (h1.trans this) (norm_nonneg _) (by positivity)
        · rw [norm_mul]; gcongr
    _ = 55 * s ^ 2 / r := by field_simp; ring
    _ ≤ _ := by rw [div_le_div_iff_of_pos_right h6]; linarith

/-! ### Continuity along the curves -/

namespace MassData

theorem continuous_kernel (h : MassData ε ℓ S) (hσ : |σ| = 1) :
    Continuous (Function.uncurry fun x t : ℝ => cK ε x (cgam ε σ t)) := by
  have h1 : Continuous fun t => cHz ε (cgam ε σ t) :=
    continuous_comp_vcurve h.pos hσ (differentiableOn_cHz h.pos h.le) one_mem_Icc
  have h2 : Continuous fun t => cphi ε (cgam ε σ t) :=
    continuous_comp_vcurve h.pos hσ (differentiableOn_cphi_cOmega h.pos h.le) one_mem_Icc
  have h3 : Continuous fun t => cpsi ε (cgam ε σ t) :=
    continuous_comp_vcurve h.pos hσ (differentiableOn_cpsi_cOmega h.pos h.le) one_mem_Icc
  have h4 : (Function.uncurry fun x t : ℝ => cK ε x (cgam ε σ t)) = fun p : ℝ × ℝ =>
      cHz ε (cgam ε σ p.2) / ((p.1 - cphi ε (cgam ε σ p.2)) * (p.1 - cpsi ε (cgam ε σ p.2))) := by
    ext p; exact cK_eq ε p.1 _
  rw [h4]
  have hx : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) := continuous_ofReal.comp continuous_fst
  exact (h1.comp continuous_snd).div ((hx.sub (h2.comp continuous_snd)).mul
    (hx.sub (h3.comp continuous_snd))) fun p => mul_ne_zero
      (sub_cphi_ne h.pos h.le (cgam_mem h.pos hσ p.2) p.1)
      (sub_cpsi_ne h.pos h.le (cgam_mem h.pos hσ p.2) p.1)

theorem continuous_cHz_gam (h : MassData ε ℓ S) (hσ : |σ| = 1) :
    Continuous fun t => cHz ε (cgam ε σ t) :=
  continuous_comp_vcurve h.pos hσ (differentiableOn_cHz h.pos h.le) one_mem_Icc

theorem integrable_moment (h : MassData ε ℓ S) (hσ : |σ| = 1) (c : ℝ) :
    Integrable fun t => c * (1 + t ^ 2) ^ 2 * ‖nuD ε ℓ S σ t‖ := by
  simp_rw [mul_assoc]
  exact ((measure_lemma h).2.2 σ hσ).const_mul c

/-- `∫ K_x dν ∈ L¹` with integral `π ∫ dν = 0` on each curve. -/
theorem kernel_L1 (h : MassData ε ℓ S) (hσ : |σ| = 1) :
    Integrable (fun x => ∫ t, cK ε x (cgam ε σ t) * nuD ε ℓ S σ t) ∧
      ∫ x, ∫ t, cK ε x (cgam ε σ t) * nuD ε ℓ S σ t = 0 := by
  obtain ⟨h1, h2⟩ := integrable_kernel (C := 3) h.pos (h.continuous_kernel hσ)
    (h.continuous_nuD hσ) (h.integrable_nuD hσ) (fun x t => by
      have := norm_cK_le h.pos h.le (cgam_mem h.pos hσ t) x
      rwa [cgam_re, cKr_eq_pker] at this)
    fun t => integral_cK_dx h.pos h.le (cgam_mem h.pos hσ t)
  exact ⟨h1, by rw [h2, h.integral_nuD hσ, mul_zero]⟩

theorem kernel_L2 (h : MassData ε ℓ S) (hσ : |σ| = 1) :
    MemLp (fun x => ∫ t, cK ε x (cgam ε σ t) * nuD ε ℓ S σ t) 2 := by
  have hε := h.pos
  refine memLp_kernel (B := fun _ => 9 / (2 * ε)) hε (h.continuous_kernel hσ) (h.continuous_nuD hσ)
    (h.integrable_nuD hσ) (fun _ => by positivity) ((h.integrable_nuD hσ).norm.const_mul _)
    fun x t => ?_
  have h1 := norm_cK_le h.pos h.le (cgam_mem h.pos hσ t) x
  rw [cgam_re] at h1
  have h2 := (cKr_le_pker hε x t).1
  calc _ ≤ (3 * cKr ε x t) ^ 2 := by gcongr
    _ = 9 * cKr ε x t ^ 2 := by ring
    _ ≤ 9 * (1 / (2 * ε) * pker (cphi ε t) x) := by gcongr
    _ = _ := by ring

theorem kernel_sq_L2 (h : MassData ε ℓ S) (hσ : |σ| = 1) :
    MemLp (fun x : ℝ => ∫ t, ((x : ℂ) ^ 2 * cK ε x (cgam ε σ t) - cHz ε (cgam ε σ t)) *
      nuD ε ℓ S σ t) 2 := by
  have hε := h.pos
  have hG : Continuous (Function.uncurry fun x t : ℝ =>
      (x : ℂ) ^ 2 * cK ε x (cgam ε σ t) - cHz ε (cgam ε σ t)) :=
    (((continuous_ofReal.comp continuous_fst).pow 2).mul (h.continuous_kernel hσ)).sub
      ((h.continuous_cHz_gam hσ).comp continuous_snd)
  refine memLp_kernel (B := fun t => 110 ^ 2 / (2 * ε) * (1 + t ^ 2) ^ 2) hε hG
    (h.continuous_nuD hσ) (h.integrable_nuD hσ) (fun _ => by positivity)
    (h.integrable_moment hσ _) fun x t => ?_
  have h1 := norm_sq_mul_cK_sub_le h.pos h.le (cgam_mem h.pos hσ t) x
  rw [cgam_re] at h1
  have h2 := (cKr_le_pker hε x t).2
  calc _ ≤ (110 * (1 + t ^ 2) / ‖(x : ℂ) - cphi ε t‖) ^ 2 := by gcongr
    _ = 110 ^ 2 * (1 + t ^ 2) ^ 2 * (‖(x : ℂ) - cphi ε t‖ ^ 2)⁻¹ := by
        rw [div_pow, mul_pow, div_eq_mul_inv]
    _ ≤ 110 ^ 2 * (1 + t ^ 2) ^ 2 * (1 / (2 * ε) * pker (cphi ε t) x) := by gcongr
    _ = _ := by ring

theorem kernel_sq_eq (h : MassData ε ℓ S) (hσ : |σ| = 1) (x : ℝ) :
    ∫ t, ((x : ℂ) ^ 2 * cK ε x (cgam ε σ t) - cHz ε (cgam ε σ t)) * nuD ε ℓ S σ t =
      (x : ℂ) ^ 2 * (∫ t, cK ε x (cgam ε σ t) * nuD ε ℓ S σ t) -
        ∫ t, cHz ε (cgam ε σ t) * nuD ε ℓ S σ t := by
  obtain ⟨C, hC0, hC⟩ := exists_cK_le h.pos h.le x
  have h1 : Integrable fun t => cK ε x (cgam ε σ t) * nuD ε ℓ S σ t :=
    (h.integrable_nuD hσ).bdd_mul (h.continuous_cK_gam hσ x).aestronglyMeasurable
      (Eventually.of_forall fun t => (hC _ (cgam_mem h.pos hσ t)).trans
        (mul_le_of_le_one_right hC0.le (cdec_le_one _)))
  have h2 : Integrable fun t => cHz ε (cgam ε σ t) * nuD ε ℓ S σ t := by
    refine (h.integrable_moment hσ 5).mono'
      ((h.continuous_cHz_gam hσ).mul (h.continuous_nuD hσ)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h3 := norm_cHz_le h.pos h.le (cgam_mem h.pos hσ t)
    have h4 := ch_le_linear h.pos h.le t
    rw [cgam_re] at h3
    have h5 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  rw [← integral_const_mul, ← integral_sub (h1.const_mul _) h2]
  congr 1 with t
  ring

/-- The function `Q = P_Γ - ℓ`, where `Γ` consists of `Λ` and of the points `φ(t_n)`. -/
def massQ (h : MassData ε ℓ S) (x : ℝ) : ℝ :=
  ∑' n : ℤ, cKr ε x (h.node n) + (poisson S x).toReal - ℓ

theorem massQ_eq (h : MassData ε ℓ S) (x : ℝ) :
    h.massQ x = ((∫ t, cK ε x (cgam ε 1 t) * nuD ε ℓ S 1 t) +
      ∫ t, cK ε x (cgam ε (-1) t) * nuD ε ℓ S (-1) t).re := by
  rw [← (measure_lemma h).1 x, ofReal_re, massQ]

/-- The conditions (3.7) of Corollary 3.2 for the function `Q`. -/
theorem massQ_spec (h : MassData ε ℓ S) :
    Integrable h.massQ ∧ MemLp h.massQ 2 ∧ ∫ x, h.massQ x = 0 ∧
      ∃ β : ℝ, MemLp (fun x : ℝ => x ^ 2 * h.massQ x - β) 2 := by
  have p1 : |(1 : ℝ)| = 1 := abs_one
  have p2 : |(-1 : ℝ)| = 1 := by simp
  have e : h.massQ = fun x => ((∫ t, cK ε x (cgam ε 1 t) * nuD ε ℓ S 1 t) +
      ∫ t, cK ε x (cgam ε (-1) t) * nuD ε ℓ S (-1) t).re := funext h.massQ_eq
  obtain ⟨a1, a2⟩ := h.kernel_L1 p1
  obtain ⟨b1, b2⟩ := h.kernel_L1 p2
  refine ⟨?_, ?_, ?_, ((∫ t, cHz ε (cgam ε 1 t) * nuD ε ℓ S 1 t) +
      ∫ t, cHz ε (cgam ε (-1) t) * nuD ε ℓ S (-1) t).re, ?_⟩
  · rw [e]; exact (a1.add b1).re
  · rw [e]; exact ((h.kernel_L2 p1).add (h.kernel_L2 p2)).re
  · have h1 := integral_re (a1.add b1)
    simp only [Pi.add_apply, RCLike.re_to_complex] at h1
    rw [e, h1, integral_add a1 b1, a2, b2]; simp
  · have h1 := ((h.kernel_sq_L2 p1).add (h.kernel_sq_L2 p2)).re
    refine h1.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, RCLike.re_to_complex]
    rw [h.kernel_sq_eq p1, h.kernel_sq_eq p2, h.massQ_eq, ← re_ofReal_mul, ← sub_re]
    congr 1
    push_cast; ring

end MassData

end HalfLine
