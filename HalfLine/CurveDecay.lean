module

public import HalfLine.CurveDomain

/-!
# Decay of the kernel `K_x`

For fixed `x` the kernel is `O((1+t²)^{-3/4})` on the real line, and therefore on `Ω`. This replaces
the estimate `K_x(t) = O(h(t)/(1+t²))` of the manuscript.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

local notation "𝕖" => eC

/-- The majorant `(1+t²)^{-3/4}`. -/
def cdec (t : ℝ) : ℝ := (1 + t ^ 2) ^ (-(3 / 4 : ℝ))

theorem cdec_pos (t : ℝ) : 0 < cdec t := Real.rpow_pos_of_pos (by positivity) _

theorem cdec_le_one (t : ℝ) : cdec t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num)

theorem continuous_cdec : Continuous cdec :=
  Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)

theorem integrable_cdec : Integrable cdec := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [cdec, Real.norm_eq_abs, sq_abs]
  norm_num

variable {ε : ℝ}

theorem ch_le_rpow (hε' : ε ≤ 1 / 4) (t : ℝ) :
    ch ε t ≤ (𝕖 ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_rpow_div (esq_pos t).le (by norm_num : (0 : ℝ) < 1 / 4)
  have h1 := two_le_log t
  unfold ch
  rw [le_div_iff₀ (by norm_num)] at h
  nlinarith

theorem esq_le_mul (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (x t : ℝ) :
    𝕖 ^ 2 + t ^ 2 ≤ (2 + (𝕖 ^ 2 + 2 * (|x| + 1) ^ 2) / (4 * ε ^ 2)) *
      ((x - ca ε t) ^ 2 + ch ε t ^ 2) := by
  have h1 := abs_ca_sub_le hε hε' t
  have h2 := le_ch hε t
  have h3 : |t| ≤ |x - ca ε t| + (|x| + 1) := by
    have e : t = -(x - ca ε t) + x - (ca ε t - t) := by ring
    calc |t| = |-(x - ca ε t) + x - (ca ε t - t)| := by rw [← e]
      _ ≤ |-(x - ca ε t)| + |x| + |ca ε t - t| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by rw [abs_neg]; linarith
  have h4 : t ^ 2 ≤ 2 * (x - ca ε t) ^ 2 + 2 * (|x| + 1) ^ 2 := by
    rw [← sq_abs t, ← sq_abs (x - ca ε t)]
    nlinarith [abs_nonneg t, abs_nonneg x, abs_nonneg (x - ca ε t),
      sq_nonneg (|x - ca ε t| - (|x| + 1))]
  have h5 : 4 * ε ^ 2 ≤ (x - ca ε t) ^ 2 + ch ε t ^ 2 := by nlinarith [sq_nonneg (x - ca ε t)]
  have h6 : 𝕖 ^ 2 + 2 * (|x| + 1) ^ 2 ≤ (𝕖 ^ 2 + 2 * (|x| + 1) ^ 2) / (4 * ε ^ 2) *
      ((x - ca ε t) ^ 2 + ch ε t ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  nlinarith [sq_nonneg (ch ε t)]

theorem exists_cKr_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, cKr ε x t ≤ C * cdec t := by
  refine ⟨2 + (𝕖 ^ 2 + 2 * (|x| + 1) ^ 2) / (4 * ε ^ 2), by positivity, fun t => ?_⟩
  set c := 2 + (𝕖 ^ 2 + 2 * (|x| + 1) ^ 2) / (4 * ε ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have h1 := esq_le_mul hε hε' x t
  have h2 := ch_le_rpow hε' t
  have h3 := esq_pos t
  have h4 := ch_pos hε t
  have h5 : 0 < (x - ca ε t) ^ 2 + ch ε t ^ 2 := by positivity
  have h6 : (𝕖 ^ 2 + t ^ 2) ^ (-(3 / 4) : ℝ) ≤ cdec t :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [e_gt]) (by norm_num)
  have h7 : (𝕖 ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) = (𝕖 ^ 2 + t ^ 2) ^ (-(3 / 4) : ℝ) * (𝕖 ^ 2 + t ^ 2) := by
    rw [← Real.rpow_add_one h3.ne']; norm_num
  have h8 : 0 < (𝕖 ^ 2 + t ^ 2) ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos h3 _
  rw [cKr, div_le_iff₀ h5]
  calc ch ε t ≤ (𝕖 ^ 2 + t ^ 2) ^ (-(3 / 4) : ℝ) * (𝕖 ^ 2 + t ^ 2) := by rw [← h7]; exact h2
    _ ≤ cdec t * (c * ((x - ca ε t) ^ 2 + ch ε t ^ 2)) := by
        exact mul_le_mul h6 h1 h3.le (cdec_pos t).le
    _ = _ := by ring

theorem continuous_ca (ε : ℝ) : Continuous (ca ε) := by
  unfold ca
  exact continuous_id.add (continuous_const.mul (Real.continuous_arctan.comp (by fun_prop)))

theorem continuous_cKr (hε : 0 < ε) (x : ℝ) : Continuous (cKr ε x) := by
  unfold cKr
  refine (continuous_ch ε).div (((continuous_const.sub (continuous_ca ε)).pow 2).add
    ((continuous_ch ε).pow 2)) fun t => ?_
  have := ch_pos hε t
  positivity

theorem integrable_cKr (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (x : ℝ) : Integrable (cKr ε x) := by
  obtain ⟨C, -, hC⟩ := exists_cKr_le hε hε' x
  refine (integrable_cdec.const_mul C).mono' (continuous_cKr hε x).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (cKr_pos hε x t).le]; exact hC t

/-- (4.6) together with the decay on the real line. -/
theorem exists_cK_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ cOmega ε, ‖cK ε x z‖ ≤ C * cdec z.re := by
  obtain ⟨C, h0, hC⟩ := exists_cKr_le hε hε' x
  exact ⟨3 * C, by positivity, fun z hz => (norm_cK_le hε hε' hz x).trans
    (by nlinarith [hC z.re])⟩

theorem ch_mul_cdec_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (t : ℝ) :
    ch ε t * cdec t ≤ 8 * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h1 : (𝕖 ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) ≤ 8 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    calc (𝕖 ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) ≤ (8 * (1 + t ^ 2)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (esq_pos t).le (by nlinarith [e_lt, e_pos, sq_nonneg t]) (by norm_num)
      _ = 8 ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) h0.le
      _ ≤ 8 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
          gcongr
          calc (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 8 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 8 := Real.rpow_one 8
  calc ch ε t * cdec t ≤ (8 * (1 + t ^ 2) ^ (1 / 4 : ℝ)) * cdec t :=
        mul_le_mul_of_nonneg_right ((ch_le_rpow hε' t).trans h1) (cdec_pos t).le
    _ = _ := by rw [cdec, mul_assoc, ← Real.rpow_add h0]; norm_num

theorem tendsto_cdec_aux {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => t ^ 2) l atTop) :
    Tendsto (fun t : ℝ => 8 * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) l (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_atTop_add_const_left l 1 hl)
  simpa using h.const_mul 8

theorem tendsto_ch_mul_cdec (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => t ^ 2) l atTop) :
    Tendsto (fun t : ℝ => ch ε t * cdec t) l (𝓝 0) :=
  squeeze_zero (fun t => mul_nonneg (ch_pos hε t).le (cdec_pos t).le) (ch_mul_cdec_le hε hε')
    (tendsto_cdec_aux hl)

theorem tendsto_sq_atBot : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
  have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using this

theorem tendsto_sq_atTop : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
  tendsto_pow_atTop two_ne_zero

end HalfLine
