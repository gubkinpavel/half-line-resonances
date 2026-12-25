module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Entire functions with nonnegative real part in the upper half-plane

An entire function `g` with `Re g ≥ 0` in the upper half-plane and `Re g ≤ 0` in the lower one is
`g(z) = it - iaz` with real `t` and `a ≥ 0`. This is the elementary replacement for the part of the
canonical factorization of inner functions which is used in Lemma 3.1 of the manuscript: an inner
function without zeros which extends to an entire function is `c e^{-iaz}`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Metric
open scoped ComplexConjugate

namespace HalfLine

/-- Borel-Caratheodory estimate in the upper half-plane. -/
theorem norm_mul_im_le_of_re_nonneg {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hu : ∀ z : ℂ, 0 < z.im → 0 ≤ (g z).re) {z : ℂ} (hz : 0 < z.im) :
    ‖g z‖ * z.im ≤ (1 + ‖g I‖) * (1 + ‖z‖) ^ 2 := by
  set c : ℂ → ℂ := fun s => I * (1 + s) / (1 - s)
  have hne : ∀ s ∈ ball (0 : ℂ) 1, 1 - s ≠ 0 := fun s hs h => by
    rw [← sub_eq_zero.1 h] at hs; simp at hs
  have him : ∀ s ∈ ball (0 : ℂ) 1, 0 < (c s).im := fun s hs => by
    have h1 : s.re * s.re + s.im * s.im < 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq]
      have : ‖s‖ < 1 := by simpa using hs
      nlinarith [norm_nonneg s]
    have h2 : 0 < normSq (1 - s) := normSq_pos.2 (hne s hs)
    have h3 : (c s).im = (1 - (s.re * s.re + s.im * s.im)) / normSq (1 - s) := by
      simp only [c, div_im, mul_im, mul_re, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re,
        one_im]
      field_simp
      ring
    rw [h3]; exact div_pos (by linarith) h2
  have h1 : z + I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  set s := (z - I) / (z + I)
  have h2 : ‖s‖ ^ 2 = 1 - 4 * z.im / ‖z + I‖ ^ 2 := by
    have h3 : 0 < ‖z + I‖ := norm_pos_iff.2 h1
    rw [norm_div, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]; ring
  have h3 : 0 < ‖z + I‖ := norm_pos_iff.2 h1
  have h4 : 0 < 4 * z.im / ‖z + I‖ ^ 2 := by positivity
  have h5 : ‖s‖ < 1 := by nlinarith [norm_nonneg s]
  have hs : s ∈ ball (0 : ℂ) 1 := by simpa using h5
  have h6 : c s = z := by
    have h7 : 1 - s ≠ 0 := hne s hs
    simp only [c]; rw [div_eq_iff h7]; simp only [s]; field_simp; ring
  have h7 := borelCaratheodory (f := fun s => -g (c s)) (R := 1) (M := 1) one_pos
    (fun s hs => ((hg _).comp s (by
      have := hne s hs
      simp only [c]; fun_prop (disch := assumption))).neg.differentiableWithinAt)
    (fun s hs => by have := hu _ (him s hs); simp only [Set.mem_ofPred_eq, neg_re]; linarith)
    one_pos hs
  have h8 : c 0 = I := by simp [c]
  simp only [h6, h8, norm_neg] at h7
  have h9 : ‖g z‖ * (1 - ‖s‖) ≤ 2 * (1 + ‖g I‖) := by
    rw [← add_div, le_div_iff₀ (by linarith)] at h7
    refine h7.trans ?_
    nlinarith [norm_nonneg s, norm_nonneg (g I)]
  have h10 : ‖z + I‖ ≤ 1 + ‖z‖ := (norm_add_le _ _).trans (by rw [norm_I, add_comm])
  have h11 : 2 * z.im ≤ (1 - ‖s‖) * ‖z + I‖ ^ 2 := by
    have : 4 * z.im = (1 - ‖s‖ ^ 2) * ‖z + I‖ ^ 2 := by rw [h2]; field_simp; ring
    have h12 : (1 - ‖s‖ ^ 2) ≤ 2 * (1 - ‖s‖) := by nlinarith [norm_nonneg s]
    have := mul_le_mul_of_nonneg_right h12 (sq_nonneg ‖z + I‖)
    linarith
  have h12 : ‖z + I‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by gcongr
  have h13 := mul_le_mul_of_nonneg_left h11 (norm_nonneg (g z))
  have h14 := mul_le_mul_of_nonneg_right h9 (sq_nonneg ‖z + I‖)
  have h15 := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 1 + ‖g I‖)
  nlinarith

/-- Removing the factor `|Im z|` from an estimate of an entire function. -/
theorem norm_le_of_norm_mul_im_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, ‖g z‖ * |z.im| ≤ C * (1 + ‖z‖) ^ 2) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖g z‖ ≤ 22 * C * ‖z‖ := by
  set r := 2 * ‖z‖
  have hr : 2 ≤ r := by simp only [r]; linarith
  have h1 : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖g w * (w ^ 2 - r ^ 2)‖ ≤ 8 * C * r ^ 3 := by
    intro w hw
    rw [frontier_ball _ (by linarith), mem_sphere_zero_iff_norm] at hw
    have h2 : (w ^ 2 - r ^ 2 : ℂ) = w * (2 * I * w.im) := by
      have h3 : (r : ℂ) ^ 2 = w * conj w := by rw [mul_conj', hw]
      have h4 : w - conj w = 2 * I * w.im := by rw [sub_conj]; push_cast; ring
      rw [h3, ← h4]; ring
    rw [h2, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, hw, Real.norm_eq_abs,
      Complex.norm_ofNat, mul_one]
    have h3 := h w
    rw [hw] at h3
    have h4 : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 hC
    nlinarith
  have h2 := norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r)
    (f := fun w => g w * (w ^ 2 - r ^ 2)) isBounded_ball
    (by fun_prop : Differentiable ℂ fun w => g w * (w ^ 2 - r ^ 2)).diffContOnCl h1
    (z := z) (subset_closure (by rw [mem_ball_zero_iff]; simp only [r]; linarith))
  have h3 : 3 / 4 * r ^ 2 ≤ ‖z ^ 2 - (r : ℂ) ^ 2‖ := by
    have := norm_sub_norm_le ((r : ℂ) ^ 2) (z ^ 2)
    rw [norm_sub_rev, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg (by linarith)] at this
    have e : ‖z‖ = r / 2 := by simp only [r]; ring
    rw [e] at this; linarith
  rw [norm_mul] at h2
  have h4 := (mul_le_mul_of_nonneg_left h3 (norm_nonneg (g z))).trans h2
  have h5 : ‖g z‖ * r ^ 2 ≤ (22 * C * ‖z‖) * r ^ 2 := by
    have e : (22 * C * ‖z‖) * r ^ 2 = 11 * C * r ^ 3 := by simp only [r]; ring
    rw [e]
    have : 0 ≤ C * r ^ 3 := by positivity
    linarith
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- An entire function of linear growth is affine. -/
theorem affine_of_linear_growth {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C : ℝ}
    (h : ∀ z, 1 ≤ ‖z‖ → ‖g z‖ ≤ C * ‖z‖) : ∃ c : ℂ, ∀ z, g z = g 0 + c * z := by
  have hd : Differentiable ℂ (dslope g 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]; exact hg.differentiableOn
  have e : ∀ z, g z = g 0 + dslope g 0 z * z := fun z => by
    have := sub_smul_dslope g 0 z
    rw [sub_zero, smul_eq_mul] at this
    rw [mul_comm, this]; ring
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hb : ∀ z, ‖dslope g 0 z‖ ≤ max M (C + ‖g 0‖) := fun z => by
    rcases le_total ‖z‖ 1 with hz | hz
    · exact (hM z (by simpa using hz)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h0 : 0 < ‖z‖ := by linarith
      refine le_of_mul_le_mul_right ?_ h0
      rw [← norm_mul, show dslope g 0 z * z = g z - g 0 by rw [e z]; ring]
      have h1 := norm_sub_le (g z) (g 0)
      have h2 := h z hz
      nlinarith [norm_nonneg (g 0)]
  refine ⟨dslope g 0 0, fun z => ?_⟩
  rw [hd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
    ⟨_, by rintro _ ⟨k, rfl⟩; exact hb k⟩) 0 z]
  exact e z

/-- An entire function with nonnegative real part in the upper half-plane and nonpositive real part
in the lower half-plane. -/
theorem linear_of_half_planes {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hu : ∀ z : ℂ, 0 < z.im → 0 ≤ (g z).re) (hl : ∀ z : ℂ, z.im < 0 → (g z).re ≤ 0) :
    ∃ a t : ℝ, 0 ≤ a ∧ ∀ z, g z = I * t - I * a * z := by
  set C := (1 + ‖g I‖) + (1 + ‖g (-I)‖)
  have h1 : ∀ z, ‖g z‖ * |z.im| ≤ C * (1 + ‖z‖) ^ 2 := fun z => by
    have h0 := sq_nonneg (1 + ‖z‖)
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · have h2 := norm_mul_im_le_of_re_nonneg (g := fun z => -g (-z)) (by fun_prop)
        (fun w hw => by rw [neg_re]; have := hl (-w) (by simpa using hw); linarith)
        (z := -z) (by simpa using hz)
      simp only [neg_neg, norm_neg, neg_im] at h2
      rw [abs_of_neg hz]
      nlinarith [norm_nonneg (g I)]
    · rw [hz, abs_zero, mul_zero]; positivity
    · rw [abs_of_pos hz]
      have h2 := norm_mul_im_le_of_re_nonneg hg hu hz
      nlinarith [norm_nonneg (g (-I))]
  obtain ⟨c, hc⟩ := affine_of_linear_growth hg fun z hz =>
    norm_le_of_norm_mul_im_le hg (by positivity) h1 hz
  have hcont : ∀ x : ℝ, Tendsto (fun e : ℝ => (g (x + e * I)).re) (𝓝 0) (𝓝 (g x).re) := fun x => by
    have : Continuous fun e : ℝ => (g (x + e * I)).re := by
      have := hg.continuous; fun_prop
    simpa using this.tendsto 0
  have hr : ∀ x : ℝ, (g x).re = 0 := fun x => by
    refine le_antisymm ?_ ?_
    · refine le_of_tendsto ((hcont x).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      exact hl _ (by simpa using he)
    · refine ge_of_tendsto ((hcont x).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      exact hu _ (by simpa using he)
  have h2 : (g 0).re = 0 := by simpa using hr 0
  have h3 : c.re = 0 := by
    have := hr 1
    rw [hc] at this; simpa [h2] using this
  have h4 : c.im ≤ 0 := by
    have := hu I (by simp)
    rw [hc] at this; simpa [h2] using this
  refine ⟨-c.im, (g 0).im, by linarith, fun z => ?_⟩
  have h5 : g 0 = I * (g 0).im := by apply Complex.ext <;> simp [h2]
  have h6 : c = I * c.im := by apply Complex.ext <;> simp [h3]
  rw [hc, ofReal_neg]
  linear_combination h5 + z * h6

end HalfLine
