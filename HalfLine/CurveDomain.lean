module

public import HalfLine.CurvePreimage

/-!
# The domain `Ω` and the kernel `K_x` (Section 4.2)

`Ω = {t + iu : |u| < h(t)/6}`; the functions `a`, `h` and `K_x = h / ((x-a)² + h²)` extend
analytically to `Ω`, and `|K_x(t + iu)| ≤ 3 K_x(t)`, which is (4.6).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace HalfLine

local notation "𝕖" => eC

/-- The domain `Ω` of Section 4.2. -/
def cOmega (ε : ℝ) : Set ℂ := {z | |z.im| < ch ε z.re / 6}

/-- The analytic continuation of `a`. -/
def cAz (ε : ℝ) (z : ℂ) : ℂ := z - I * ε * (log ((𝕖 : ℂ) + I * z) - log ((𝕖 : ℂ) - I * z))

/-- The analytic continuation of `h`. -/
def cHz (ε : ℝ) (z : ℂ) : ℂ := ε * (log ((𝕖 : ℂ) + I * z) + log ((𝕖 : ℂ) - I * z))

/-- The kernel `K_x(z) = h(z) / ((x - a(z))² + h(z)²)`. -/
def cK (ε x : ℝ) (z : ℂ) : ℂ := cHz ε z / ((x - cAz ε z) ^ 2 + cHz ε z ^ 2)

/-- The kernel `K_x` on the real line. -/
def cKr (ε x t : ℝ) : ℝ := ch ε t / ((x - ca ε t) ^ 2 + ch ε t ^ 2)

variable {ε : ℝ}

theorem cphi_eq (ε : ℝ) (z : ℂ) : cphi ε z = cAz ε z - I * cHz ε z := by
  rw [cphi, cAz, cHz]; ring

theorem cpsi_eq (ε : ℝ) (z : ℂ) : cpsi ε z = cAz ε z + I * cHz ε z := by
  rw [cpsi, cAz, cHz]; ring

theorem cHz_eq (ε : ℝ) (z : ℂ) : cHz ε z = (cpsi ε z - cphi ε z) / (2 * I) := by
  rw [cphi_eq, cpsi_eq]; field_simp; ring

theorem cAz_eq (ε : ℝ) (z : ℂ) : cAz ε z = (cpsi ε z + cphi ε z) / 2 := by
  rw [cphi_eq, cpsi_eq]; ring

theorem cHz_ofReal (ε t : ℝ) : cHz ε t = ch ε t := by
  rw [cHz_eq, cpsi_eq_conj, cphi_ofReal]; simp; field_simp; ring

theorem cAz_ofReal (ε t : ℝ) : cAz ε t = ca ε t := by
  rw [cAz_eq, cpsi_eq_conj, cphi_ofReal]; simp

theorem cK_eq (ε x : ℝ) (z : ℂ) :
    cK ε x z = cHz ε z / ((x - cphi ε z) * (x - cpsi ε z)) := by
  rw [cK, cphi_eq, cpsi_eq]; congr 1; linear_combination cHz ε z ^ 2 * I_sq

theorem cK_ofReal (ε x t : ℝ) : cK ε x t = cKr ε x t := by
  rw [cK, cKr, cHz_ofReal, cAz_ofReal]; push_cast; rfl

theorem cKr_eq (ε x t : ℝ) : cKr ε x t = ch ε t / ‖(x : ℂ) - cphi ε t‖ ^ 2 := by
  rw [norm_sub_cphi_sq, cKr]

theorem cKr_pos (hε : 0 < ε) (x t : ℝ) : 0 < cKr ε x t := by
  have := ch_pos hε t
  unfold cKr; positivity

/-! ### Geometry of `Ω` -/

theorem ofReal_mem_cOmega (hε : 0 < ε) (t : ℝ) : (t : ℂ) ∈ cOmega ε := by
  simp [cOmega, ch_pos hε t]

theorem isOpen_cOmega (ε : ℝ) : IsOpen (cOmega ε) :=
  isOpen_lt (by fun_prop) (((continuous_ch ε).comp continuous_re).div_const 6)

theorem mul_ch_le (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (t : ℝ) :
    s * ch ε t ≤ ch ε (s * t) := by
  have key : s * Real.log (𝕖 ^ 2 + t ^ 2) ≤ Real.log (𝕖 ^ 2 + (s * t) ^ 2) := by
    set L := Real.log (𝕖 ^ 2 + t ^ 2) with hL
    by_cases h : s * L ≤ 2
    · exact h.trans (two_le_log _)
    · push Not at h
      have hL2 : 2 ≤ L := two_le_log t
      have hs0 : 0 < s := by
        rcases hs.eq_or_lt with h0 | h0
        · rw [← h0] at h; norm_num at h
        · exact h0
      have h1 : Real.log (s ^ 2 * (𝕖 ^ 2 + t ^ 2)) ≤ Real.log (𝕖 ^ 2 + (s * t) ^ 2) := by
        refine Real.log_le_log (mul_pos (by positivity) (esq_pos t)) ?_
        have : s ^ 2 ≤ 1 := by nlinarith
        nlinarith [e_pos, sq_nonneg 𝕖]
      rw [Real.log_mul (by positivity) (esq_pos t).ne', Real.log_pow, ← hL] at h1
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hs0)
      rw [Real.log_inv] at h2
      have h3 : s⁻¹ - 1 = (1 - s) * s⁻¹ := by field_simp
      have h4 : 2 * s⁻¹ ≤ L := by
        rw [← div_eq_mul_inv, div_le_iff₀ hs0]; linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hs')
      push_cast at h1
      linarith
  unfold ch; nlinarith

/-- `Ω` is star-shaped with respect to the origin. -/
theorem mul_mem_cOmega (hε : 0 < ε) {z : ℂ} (hz : z ∈ cOmega ε) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (s : ℂ) * z ∈ cOmega ε := by
  simp only [cOmega, mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_nonneg hs] at hz ⊢
  rcases hs.eq_or_lt with rfl | h0
  · simp [ch_pos hε]
  · have := mul_ch_le hε hs hs' z.re
    nlinarith

section Est

variable {z : ℂ}

theorem norm_e_pm_ge (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) :
    1 ≤ ‖(𝕖 : ℂ) + I * z‖ ∧ 1 ≤ ‖(𝕖 : ℂ) - I * z‖ := by
  have h1 := ch_le_sqrt hε hε' z.re
  have h2 : 𝕖 ≤ √(𝕖 ^ 2 + z.re ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg z.re])
  have hz' : |z.im| < ch ε z.re / 6 := hz
  have h3 : ‖(𝕖 : ℂ) + I * z.re‖ = √(𝕖 ^ 2 + z.re ^ 2) := by
    rw [norm_eq_sqrt_sq_add_sq, e_add_re, e_add_im]; simp
  have h4 : ‖(𝕖 : ℂ) - I * z.re‖ = √(𝕖 ^ 2 + z.re ^ 2) := by
    rw [norm_eq_sqrt_sq_add_sq, e_sub_re, e_sub_im]; simp
  have e : z = z.re + z.im * I := (re_add_im z).symm
  have hi : ‖(z.im : ℂ)‖ = |z.im| := norm_real _
  constructor
  · have h5 := norm_sub_le_norm_add ((𝕖 : ℂ) + I * z.re) (-(z.im : ℂ))
    have h6 : ((𝕖 : ℂ) + I * z.re) + -(z.im : ℂ) = 𝕖 + I * z := by
      conv_rhs => rw [e]
      linear_combination (-(z.im : ℂ)) * I_sq
    rw [h6, h3, norm_neg, hi] at h5
    linarith [e_gt]
  · have h5 := norm_sub_le_norm_add ((𝕖 : ℂ) - I * z.re) (z.im : ℂ)
    have h6 : ((𝕖 : ℂ) - I * z.re) + (z.im : ℂ) = 𝕖 - I * z := by
      conv_rhs => rw [e]
      linear_combination (z.im : ℂ) * I_sq
    rw [h6, h4, hi] at h5
    linarith [e_gt]

theorem slit_pm (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) :
    (𝕖 : ℂ) + I * z ∈ slitPlane ∧ (𝕖 : ℂ) - I * z ∈ slitPlane := by
  by_cases h0 : z.re = 0
  · have hz' : |z.im| < ch ε z.re / 6 := hz
    have h1 := ch_le_linear hε hε' z.re
    rw [h0, abs_zero, ← h0] at h1
    have h2 := abs_lt.1 (lt_of_lt_of_le hz' (by linarith : _ ≤ (1 : ℝ)))
    constructor
    · left; rw [e_add_re]; linarith [e_gt]
    · left; rw [e_sub_re]; linarith [e_gt]
  · exact ⟨Or.inr (by rw [e_add_im]; exact h0), Or.inr (by rw [e_sub_im]; exact neg_ne_zero.2 h0)⟩

theorem ofReal_re_mem (hz : z ∈ cOmega ε) {v : ℝ} (hv : |v| ≤ |z.im|) :
    (z.re : ℂ) + v * I ∈ cOmega ε := by
  have hz' : |z.im| < ch ε z.re / 6 := hz
  simp only [cOmega, mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one,
    mul_zero, add_zero, zero_add, add_re, mul_re, sub_self]
  exact hv.trans_lt hz'

/-- A function with derivative at most `3/2` in `Ω` on a vertical segment. -/
theorem vertical_le (hz : z ∈ cOmega ε) {f f' : ℂ → ℂ}
    (hd : ∀ w ∈ cOmega ε, HasDerivAt f (f' w) w) (hb : ∀ w ∈ cOmega ε, ‖f' w‖ ≤ 3 / 2) :
    ‖f z - f z.re‖ ≤ ch ε z.re / 4 := by
  have hz' : |z.im| < ch ε z.re / 6 := hz
  set V : Set ℂ := {z.re} ×ℂ Ioo (-(ch ε z.re / 6)) (ch ε z.re / 6)
  have hV : Convex ℝ V := ((convex_singleton _).linear_preimage reLm).inter
    ((convex_Ioo _ _).linear_preimage imLm)
  have hsub : V ⊆ cOmega ε := fun w hw => by
    rw [mem_reProdIm] at hw
    have h1 : w.re = z.re := hw.1
    change |w.im| < ch ε w.re / 6
    rw [h1]; exact abs_lt.2 hw.2
  have h1 := hV.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := f) (f' := f')
    (C := 3 / 2) (x := (z.re : ℂ)) (y := z) (fun x hx => (hd x (hsub hx)).hasDerivWithinAt)
    (fun x hx => hb x (hsub hx)) (by
      rw [mem_reProdIm]
      have := (abs_nonneg _).trans_lt hz'
      exact ⟨rfl, by simp only [ofReal_im]; constructor <;> linarith⟩)
      (by rw [mem_reProdIm]; exact ⟨rfl, abs_lt.1 hz'⟩)
  have h2 : ‖z - z.re‖ = |z.im| := by
    have : z - z.re = z.im * I := by linear_combination -(re_add_im z)
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  rw [h2] at h1
  linarith

theorem norm_one_add_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖1 + 2 * (ε : ℂ) / w‖ ≤ 3 / 2 := by
  refine (norm_add_le _ _).trans ?_
  have := norm_deriv_aux hε hε' hw
  rw [norm_one]; linarith

theorem norm_cphi_vert (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) :
    ‖cphi ε z - cphi ε z.re‖ ≤ ch ε z.re / 4 :=
  vertical_le hz (fun _ hw => hasDerivAt_cphi ε (slit_pm hε hε' hw).1)
    fun _ hw => norm_one_add_le hε hε' (norm_e_pm_ge hε hε' hw).1

theorem norm_cpsi_vert (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) :
    ‖cpsi ε z - cpsi ε z.re‖ ≤ ch ε z.re / 4 :=
  vertical_le hz (fun _ hw => hasDerivAt_cpsi ε (slit_pm hε hε' hw).2)
    fun _ hw => norm_one_add_le hε hε' (norm_e_pm_ge hε hε' hw).2

theorem norm_cHz_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) :
    ‖cHz ε z‖ ≤ 5 / 4 * ch ε z.re := by
  have h1 := norm_cphi_vert hε hε' hz
  have h2 := norm_cpsi_vert hε hε' hz
  have h3 : cHz ε z = ch ε z.re +
      ((cpsi ε z - cpsi ε z.re) - (cphi ε z - cphi ε z.re)) / (2 * I) := by
    rw [← cHz_ofReal, cHz_eq, cHz_eq]; ring
  have h4 : ‖((cpsi ε z - cpsi ε z.re) - (cphi ε z - cphi ε z.re)) / (2 * I)‖ ≤ ch ε z.re / 4 := by
    rw [norm_div, norm_mul, norm_I, norm_ofNat, mul_one, div_le_iff₀ (by norm_num)]
    linarith [norm_sub_le (cpsi ε z - cpsi ε z.re) (cphi ε z - cphi ε z.re)]
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, Real.norm_of_nonneg (ch_pos hε _).le]
  linarith

theorem norm_cAz_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) :
    ‖cAz ε z‖ ≤ 2 * (1 + |z.re|) := by
  have h1 := norm_cphi_vert hε hε' hz
  have h2 := norm_cpsi_vert hε hε' hz
  have h3 : cAz ε z = ca ε z.re +
      ((cpsi ε z - cpsi ε z.re) + (cphi ε z - cphi ε z.re)) / 2 := by
    rw [← cAz_ofReal, cAz_eq, cAz_eq]; ring
  have h4 : ‖((cpsi ε z - cpsi ε z.re) + (cphi ε z - cphi ε z.re)) / 2‖ ≤ ch ε z.re / 4 := by
    rw [norm_div, norm_ofNat, div_le_iff₀ (by norm_num)]
    linarith [norm_add_le (cpsi ε z - cpsi ε z.re) (cphi ε z - cphi ε z.re)]
  have h5 := ch_le_linear hε hε' z.re
  have h6 := abs_ca_sub_le hε hε' z.re
  have h7 := abs_sub_abs_le_abs_sub (ca ε z.re) z.re
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, Real.norm_eq_abs]
  linarith [abs_nonneg z.re]

theorem norm_sub_cphi_ge (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) (x : ℝ) :
    3 / 4 * ‖(x : ℂ) - cphi ε z.re‖ ≤ ‖(x : ℂ) - cphi ε z‖ := by
  have h1 := norm_cphi_vert hε hε' hz
  have h2 := norm_sub_ofReal_ge_ch hε x z.re
  have h3 := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) (cphi ε z) (cphi ε z.re)
  linarith

theorem norm_sub_cpsi_ge (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) (x : ℝ) :
    3 / 4 * ‖(x : ℂ) - cphi ε z.re‖ ≤ ‖(x : ℂ) - cpsi ε z‖ := by
  have h1 := norm_cpsi_vert hε hε' hz
  have h2 := norm_sub_ofReal_ge_ch hε x z.re
  have h3 := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) (cpsi ε z) (cpsi ε z.re)
  rw [norm_sub_cpsi] at h3
  linarith

theorem norm_sub_cphi_pos (hε : 0 < ε) (x t : ℝ) : 0 < ‖(x : ℂ) - cphi ε t‖ :=
  (ch_pos hε t).trans_le (norm_sub_ofReal_ge_ch hε x t)

theorem sub_cphi_ne (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) (x : ℝ) :
    (x : ℂ) - cphi ε z ≠ 0 :=
  norm_pos_iff.1 (by linarith [norm_sub_cphi_ge hε hε' hz x, norm_sub_cphi_pos hε x z.re])

theorem sub_cpsi_ne (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) (x : ℝ) :
    (x : ℂ) - cpsi ε z ≠ 0 :=
  norm_pos_iff.1 (by linarith [norm_sub_cpsi_ge hε hε' hz x, norm_sub_cphi_pos hε x z.re])

/-- The estimate (4.6), `|K_x(t + iu)| ≤ 3 K_x(t)`. -/
theorem norm_cK_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hz : z ∈ cOmega ε) (x : ℝ) :
    ‖cK ε x z‖ ≤ 3 * cKr ε x z.re := by
  have h1 := norm_sub_cphi_ge hε hε' hz x
  have h2 := norm_sub_cpsi_ge hε hε' hz x
  have h3 := norm_cHz_le hε hε' hz
  have h4 := norm_sub_cphi_pos hε x z.re
  have h5 := ch_pos hε z.re
  rw [cK_eq, norm_div, norm_mul, cKr_eq, ← mul_div_assoc]
  set r := ‖(x : ℂ) - cphi ε z.re‖
  have h6 : (3 / 4 * r) * (3 / 4 * r) ≤ ‖(x : ℂ) - cphi ε z‖ * ‖(x : ℂ) - cpsi ε z‖ :=
    mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h6) (by positivity)]
  calc ‖cHz ε z‖ * r ^ 2 ≤ (5 / 4 * ch ε z.re) * r ^ 2 := by gcongr
    _ ≤ 3 * ch ε z.re * ((3 / 4 * r) * (3 / 4 * r)) := by nlinarith [mul_pos h5 (pow_pos h4 2)]
    _ ≤ _ := by gcongr

theorem differentiableOn_cphi_cOmega (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    DifferentiableOn ℂ (cphi ε) (cOmega ε) := fun _ hz =>
  (hasDerivAt_cphi ε (slit_pm hε hε' hz).1).differentiableAt.differentiableWithinAt

theorem differentiableOn_cpsi_cOmega (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    DifferentiableOn ℂ (cpsi ε) (cOmega ε) := fun _ hz =>
  (hasDerivAt_cpsi ε (slit_pm hε hε' hz).2).differentiableAt.differentiableWithinAt

theorem differentiableOn_cHz (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    DifferentiableOn ℂ (cHz ε) (cOmega ε) := by
  rw [show cHz ε = fun z => (cpsi ε z - cphi ε z) / (2 * I) from funext (cHz_eq ε)]
  exact ((differentiableOn_cpsi_cOmega hε hε').sub (differentiableOn_cphi_cOmega hε hε')).div_const
    _

theorem differentiableOn_cAz (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    DifferentiableOn ℂ (cAz ε) (cOmega ε) := by
  rw [show cAz ε = fun z => (cpsi ε z + cphi ε z) / 2 from funext (cAz_eq ε)]
  exact ((differentiableOn_cpsi_cOmega hε hε').add (differentiableOn_cphi_cOmega hε hε')).div_const
    _

theorem differentiableOn_cK (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (x : ℝ) :
    DifferentiableOn ℂ (cK ε x) (cOmega ε) := by
  rw [show cK ε x = fun z => cHz ε z / ((x - cphi ε z) * (x - cpsi ε z)) from funext (cK_eq ε x)]
  exact (differentiableOn_cHz hε hε').div
    (((differentiableOn_const _).sub (differentiableOn_cphi_cOmega hε hε')).mul
      ((differentiableOn_const _).sub (differentiableOn_cpsi_cOmega hε hε')))
    fun z hz => mul_ne_zero (sub_cphi_ne hε hε' hz x) (sub_cpsi_ne hε hε' hz x)

end Est

end HalfLine
