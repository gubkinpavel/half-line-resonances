module

public import HalfLine.Defs

/-!
# The change of variable of Section 4.1

The map `φ(ζ) = ζ - 2iε log(e + iζ)`, its boundary values `φ(t) = a(t) - i h(t)`, formula (4.1), and
the two-sided estimate `½|ζ₁ - ζ₂| ≤ |φ(ζ₁) - φ(ζ₂)| ≤ (3/2)|ζ₁ - ζ₂|` in the closed lower
half-plane.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace HalfLine

/-- The constant `e`, kept opaque for the simplifier. -/
def eC : ℝ := Real.exp 1

local notation "𝕖" => eC

/-- The map `φ(ζ) = ζ - 2iε log(e + iζ)` of Section 4.1. -/
def cphi (ε : ℝ) (z : ℂ) : ℂ := z - 2 * I * ε * log ((𝕖 : ℂ) + I * z)

/-- The function `a + i h`, the reflection of `φ = a - i h`. -/
def cpsi (ε : ℝ) (z : ℂ) : ℂ := z + 2 * I * ε * log ((𝕖 : ℂ) - I * z)

/-- The depth of the curve, `h(t) = ε log(e² + t²)`. -/
def ch (ε t : ℝ) : ℝ := ε * Real.log (𝕖 ^ 2 + t ^ 2)

/-- The abscissa `a(t) = t + 2ε arctan(t/e)`. -/
def ca (ε t : ℝ) : ℝ := t + 2 * ε * Real.arctan (t / 𝕖)

theorem e_gt : (2.7 : ℝ) < 𝕖 := lt_trans (by norm_num) Real.exp_one_gt_d9
theorem e_lt : 𝕖 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
theorem e_pos : 0 < 𝕖 := Real.exp_pos 1

section Real

variable {ε t b : ℝ}

theorem ch_neg (ε t : ℝ) : ch ε (-t) = ch ε t := by simp [ch]

theorem esq_pos (t : ℝ) : 0 < 𝕖 ^ 2 + t ^ 2 := by have := e_pos; positivity

theorem two_le_log (t : ℝ) : 2 ≤ Real.log (𝕖 ^ 2 + t ^ 2) := by
  rw [Real.le_log_iff_exp_le (esq_pos t), show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num,
    Real.exp_natCast_mul, ← eC]
  nlinarith [sq_nonneg t]

theorem le_ch (hε : 0 < ε) (t : ℝ) : 2 * ε ≤ ch ε t := by
  unfold ch; nlinarith [two_le_log t]

theorem ch_pos (hε : 0 < ε) (t : ℝ) : 0 < ch ε t := by linarith [le_ch hε t]

theorem continuous_ch (ε : ℝ) : Continuous (ch ε) := by
  unfold ch
  exact continuous_const.mul (Continuous.log (by fun_prop) fun t => (esq_pos t).ne')

theorem hasDerivAt_ch (ε t : ℝ) : HasDerivAt (ch ε) (ε * (2 * t / (𝕖 ^ 2 + t ^ 2))) t := by
  unfold ch
  have h := ((hasDerivAt_pow 2 t).const_add (𝕖 ^ 2)).log (esq_pos t).ne'
  simpa using h.const_mul ε

theorem abs_deriv_ch_le (hε : 0 < ε) (t : ℝ) : |ε * (2 * t / (𝕖 ^ 2 + t ^ 2))| ≤ ε := by
  rw [abs_mul, abs_of_pos hε, abs_div, abs_of_pos (esq_pos t)]
  have : |2 * t| / (𝕖 ^ 2 + t ^ 2) ≤ 1 := by
    rw [div_le_one (esq_pos t), abs_mul, abs_two]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t, e_gt]
  nlinarith

theorem abs_ch_sub_le (hε : 0 < ε) (t b : ℝ) : |ch ε t - ch ε b| ≤ ε * |t - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := ch ε) (C := ε)
    (s := univ) (x := b) (y := t) (fun x _ => (hasDerivAt_ch ε x).hasDerivWithinAt)
    (fun x _ => abs_deriv_ch_le hε x) convex_univ (mem_univ _) (mem_univ _)
  simpa using this

/-- `h(t) ≤ ½ (e² + t²)^{1/2}`. -/
theorem ch_le_sqrt (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (t : ℝ) :
    ch ε t ≤ 1 / 2 * √(𝕖 ^ 2 + t ^ 2) := by
  have h0 : 0 < √(𝕖 ^ 2 + t ^ 2) := Real.sqrt_pos.2 (esq_pos t)
  have h := Real.log_le_sub_one_of_pos h0
  rw [Real.log_sqrt (esq_pos t).le] at h
  have h1 := two_le_log t
  unfold ch
  nlinarith

theorem ch_le_linear (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (t : ℝ) : ch ε t ≤ 2 + |t| := by
  refine (ch_le_sqrt hε hε' t).trans ?_
  have : √(𝕖 ^ 2 + t ^ 2) ≤ 𝕖 + |t| := by
    rw [Real.sqrt_le_left (by have := e_pos; positivity)]
    nlinarith [abs_nonneg t, sq_abs t, e_gt]
  linarith [abs_nonneg t, e_lt]

theorem abs_ca_sub_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (t : ℝ) : |ca ε t - t| ≤ 1 := by
  have h1 := Real.arctan_lt_pi_div_two (t / 𝕖)
  have h2 := Real.neg_pi_div_two_lt_arctan (t / 𝕖)
  have h3 := Real.pi_lt_d2
  have : |Real.arctan (t / 𝕖)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  simp only [ca, add_sub_cancel_left, abs_mul, abs_two, abs_of_pos hε]
  nlinarith [abs_nonneg (Real.arctan (t / 𝕖))]

end Real

/-! ### Boundary values -/

variable {ε : ℝ}

theorem cpsi_eq_conj (ε t : ℝ) : cpsi ε t = conj (cphi ε t) := by
  have h : ((𝕖 : ℂ) + I * t).arg ≠ Real.pi := by
    rw [Ne, arg_eq_pi_iff]; simp [e_pos.le]
  simp only [cphi, cpsi, map_sub, map_mul, conj_I, conj_ofReal, map_ofNat]
  rw [← log_conj _ h]
  simp only [map_add, map_mul, conj_I, conj_ofReal]
  rw [show (𝕖 : ℂ) + -I * t = 𝕖 - I * t by ring]
  ring

/-- Formula (4.1): `φ(t) = a(t) - i h(t)` on the real line. -/
theorem cphi_ofReal (ε t : ℝ) : cphi ε t = ca ε t - I * ch ε t := by
  have hre : ((𝕖 : ℂ) + I * t).re = 𝕖 := by simp
  have him : ((𝕖 : ℂ) + I * t).im = t := by simp
  have hn : Real.log ‖(𝕖 : ℂ) + I * t‖ = 1 / 2 * Real.log (𝕖 ^ 2 + t ^ 2) := by
    rw [norm_eq_sqrt_sq_add_sq, hre, him, Real.log_sqrt (esq_pos t).le]; ring
  have ha : ((𝕖 : ℂ) + I * t).arg = Real.arctan (t / 𝕖) := by
    have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact e_pos)))
    rw [← Real.arctan_tan h.1 h.2, tan_arg, hre, him]
  apply Complex.ext
  · simp only [cphi, ca, sub_re, mul_re, mul_im, log_re, log_im, hn, ha]
    simp only [ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]; ring
  · simp only [cphi, ch, sub_im, mul_re, mul_im, log_re, log_im, hn, ha]
    simp only [ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]; ring

theorem norm_sub_ofReal_ge_ch (hε : 0 < ε) (x t : ℝ) : ch ε t ≤ ‖(x : ℂ) - cphi ε t‖ := by
  have h := abs_im_le_norm ((x : ℂ) - cphi ε t)
  have e : ((x : ℂ) - cphi ε t).im = ch ε t := by rw [cphi_ofReal]; simp
  rwa [e, abs_of_pos (ch_pos hε t)] at h

theorem norm_sub_cphi_sq (ε x t : ℝ) :
    ‖(x : ℂ) - cphi ε t‖ ^ 2 = (x - ca ε t) ^ 2 + ch ε t ^ 2 := by
  rw [cphi_ofReal, ← normSq_eq_norm_sq, normSq_apply]; simp; ring

theorem norm_sub_cpsi (ε x t : ℝ) : ‖(x : ℂ) - cpsi ε t‖ = ‖(x : ℂ) - cphi ε t‖ := by
  rw [cpsi_eq_conj, ← norm_conj, map_sub, conj_conj, conj_ofReal]

/-! ### The closed lower half-plane -/

theorem e_add_re (z : ℂ) : ((𝕖 : ℂ) + I * z).re = 𝕖 - z.im := by simp; ring
theorem e_sub_re (z : ℂ) : ((𝕖 : ℂ) - I * z).re = 𝕖 + z.im := by simp
theorem e_add_im (z : ℂ) : ((𝕖 : ℂ) + I * z).im = z.re := by simp
theorem e_sub_im (z : ℂ) : ((𝕖 : ℂ) - I * z).im = -z.re := by simp

theorem hasDerivAt_cphi (ε : ℝ) {z : ℂ} (hz : (𝕖 : ℂ) + I * z ∈ slitPlane) :
    HasDerivAt (cphi ε) (1 + 2 * ε / ((𝕖 : ℂ) + I * z)) z := by
  have h1 : HasDerivAt (fun z : ℂ => (𝕖 : ℂ) + I * z) (I * 1) z :=
    ((hasDerivAt_id z).const_mul I).const_add _
  have h := (hasDerivAt_id z).sub ((h1.clog hz).const_mul (2 * I * ε))
  convert! h using 1
  linear_combination (2 * ε / ((𝕖 : ℂ) + I * z)) * I_sq

theorem hasDerivAt_cpsi (ε : ℝ) {z : ℂ} (hz : (𝕖 : ℂ) - I * z ∈ slitPlane) :
    HasDerivAt (cpsi ε) (1 + 2 * ε / ((𝕖 : ℂ) - I * z)) z := by
  have h1 : HasDerivAt (fun z : ℂ => (𝕖 : ℂ) - I * z) (-(I * 1)) z :=
    ((hasDerivAt_id z).const_mul I).const_sub _
  have h := (hasDerivAt_id z).add ((h1.clog hz).const_mul (2 * I * ε))
  convert! h using 1
  linear_combination (2 * ε / ((𝕖 : ℂ) - I * z)) * I_sq

theorem slit_of_im_nonpos {z : ℂ} (hz : z.im ≤ 0) : (𝕖 : ℂ) + I * z ∈ slitPlane := by
  left; rw [e_add_re]; linarith [e_pos]

theorem differentiableAt_cphi (ε : ℝ) {z : ℂ} (hz : z.im ≤ 0) : DifferentiableAt ℂ (cphi ε) z :=
  (hasDerivAt_cphi ε (slit_of_im_nonpos hz)).differentiableAt

theorem one_le_norm_e_add {z : ℂ} (hz : z.im ≤ 0) : 𝕖 ≤ ‖(𝕖 : ℂ) + I * z‖ := by
  refine le_trans ?_ (re_le_norm _); rw [e_add_re]; linarith

theorem norm_deriv_aux (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖2 * (ε : ℂ) / w‖ ≤ 1 / 2 := by
  rw [norm_div, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hε.le,
    div_le_iff₀ (by linarith)]
  nlinarith

/-- `|(φ(ζ₁) - φ(ζ₂)) - (ζ₁ - ζ₂)| ≤ ½ |ζ₁ - ζ₂|` in the closed lower half-plane. -/
theorem norm_cphi_sub_sub_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {z w : ℂ} (hz : z.im ≤ 0)
    (hw : w.im ≤ 0) : ‖(cphi ε z - cphi ε w) - (z - w)‖ ≤ 1 / 2 * ‖z - w‖ := by
  have hc : Convex ℝ {z : ℂ | z.im ≤ 0} := convex_halfSpace_im_le 0
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
    (f := fun z => cphi ε z - z) (f' := fun z => (1 + 2 * ε / ((𝕖 : ℂ) + I * z)) - 1)
    (C := 1 / 2) (x := w) (y := z)
    (fun x hx => ((hasDerivAt_cphi ε (slit_of_im_nonpos hx)).sub
      (hasDerivAt_id x)).hasDerivWithinAt)
    (fun x hx => by
      rw [add_sub_cancel_left]
      exact norm_deriv_aux hε hε' (by linarith [one_le_norm_e_add hx, e_gt])) hw hz
  convert h using 2
  ring

theorem half_le_norm_cphi_sub (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {z w : ℂ} (hz : z.im ≤ 0)
    (hw : w.im ≤ 0) : 1 / 2 * ‖z - w‖ ≤ ‖cphi ε z - cphi ε w‖ := by
  have h1 := norm_cphi_sub_sub_le hε hε' hz hw
  have h2 := norm_sub_norm_le (z - w) (cphi ε z - cphi ε w)
  rw [norm_sub_rev (z - w)] at h2
  linarith

/-- `φ` is injective in the closed lower half-plane. -/
theorem cphi_injOn (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : InjOn (cphi ε) {z | z.im ≤ 0} := by
  intro z hz w hw h
  have := half_le_norm_cphi_sub hε hε' hz hw
  rw [h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

theorem cphi_im (ε : ℝ) (z : ℂ) :
    (cphi ε z).im = z.im - 2 * ε * Real.log ‖(𝕖 : ℂ) + I * z‖ := by
  simp only [cphi, sub_im, mul_im, mul_re, log_re, log_im, ofReal_re, ofReal_im, I_re, I_im,
    re_ofNat, im_ofNat]
  ring

/-- `-Im φ(ζ) ≥ 2ε` in the closed lower half-plane. -/
theorem cphi_im_le (hε : 0 < ε) {z : ℂ} (hz : z.im ≤ 0) : (cphi ε z).im ≤ -(2 * ε) := by
  have h1 : 1 ≤ Real.log ‖(𝕖 : ℂ) + I * z‖ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (one_le_norm_e_add hz)
  rw [cphi_im]; nlinarith

theorem cphi_neg_conj (ε : ℝ) {z : ℂ} (hz : z.im ≤ 0) : cphi ε (-conj z) = -conj (cphi ε z) := by
  have h : ((𝕖 : ℂ) + I * z).arg ≠ Real.pi := by
    rw [Ne, arg_eq_pi_iff, e_add_re]
    rintro ⟨h, -⟩; linarith [e_pos]
  simp only [cphi, map_sub, map_mul, conj_I, conj_ofReal, map_ofNat]
  rw [← log_conj _ h]
  simp only [map_add, map_mul, conj_I, conj_ofReal]
  rw [show (𝕖 : ℂ) + -I * conj z = 𝕖 + I * -conj z by ring]
  ring

end HalfLine
