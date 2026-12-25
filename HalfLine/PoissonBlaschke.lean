module

public import HalfLine.Blaschke
public import HalfLine.ContourShift

/-!
# The Blaschke condition from the phase condition

Formula (3.5): the integral of the Poisson density `P_S` against `1/(1+x²)` is computed by the
semigroup property of the Poisson kernels, for which we use a contour integral. If `P_S - ℓ` is
integrable, then the integral is finite, and `S` satisfies the Blaschke condition and is finite in
every bounded set.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal ComplexConjugate

namespace HalfLine

variable {S : ℂ → ℕ}

theorem sub_ne_zero_of_im {z w : ℂ} (h : z.im ≠ w.im) : z - w ≠ 0 := fun e =>
  h (congrArg im (sub_eq_zero.1 e))

/-- Two poles in the lower half-plane. -/
theorem integral_inv_mul_inv_eq_zero {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0) :
    ∫ x : ℝ, ((x : ℂ) - a)⁻¹ * ((x : ℂ) - b)⁻¹ = 0 := by
  obtain ⟨c, hc, h1⟩ := le_mul_norm_sub_sq (a := a) (Y := 0) ha
  obtain ⟨d, hd, h2⟩ := le_mul_norm_sub_sq (a := b) (Y := 0) hb
  have hne : ∀ {w : ℂ}, w.im < 0 → ∀ k : ℂ, 0 ≤ k.im → k - w ≠ 0 := fun hw k hk =>
    sub_ne_zero_of_im (by linarith)
  have h := integral_line_eq_zero (F := fun k => (k - a)⁻¹ * (k - b)⁻¹) (Y := 0) (C := c + d)
    (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
  · simpa only [ln_zero] using h
  · exact (((continuousAt_id.sub continuousAt_const).inv₀ (hne ha k hk)).mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (hne hb k hk))).continuousWithinAt
  · have hk' : 0 ≤ k.im := le_of_lt hk
    exact (((differentiableAt_id.sub_const a).inv (hne ha k hk')).mul
      ((differentiableAt_id.sub_const b).inv (hne hb k hk'))).differentiableWithinAt
  · have p1 : 0 < ‖k - a‖ := norm_pos_iff.2 (hne ha k hk)
    have p2 : 0 < ‖k - b‖ := norm_pos_iff.2 (hne hb k hk)
    rw [norm_mul, norm_inv, norm_inv, ← mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    set M := 1 + k.re ^ 2 + (k.im - 0) ^ 2
    have h3 := h1 k hk
    have h4 := h2 k hk
    have h5 : 0 < M := by positivity
    rcases le_total ‖k - a‖ ‖k - b‖ with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h p1.le, mul_pos p1 p2]
    · nlinarith [mul_le_mul_of_nonneg_left h p2.le, mul_pos p1 p2]

/-- One pole in each half-plane. -/
theorem integral_inv_mul_inv {a b : ℂ} (ha : a.im < 0) (hb : 0 < b.im) :
    ∫ x : ℝ, ((x : ℂ) - a)⁻¹ * ((x : ℂ) - b)⁻¹ = 2 * Real.pi * I / (b - a) := by
  have h := integral_inv_sub_inv (Y := 0) ha hb
  simp only [ln_zero] at h
  have hab : b - a ≠ 0 := sub_ne_zero_of_im (by linarith)
  have e : ∀ x : ℝ, ((x : ℂ) - a)⁻¹ * ((x : ℂ) - b)⁻¹ =
      -(b - a)⁻¹ * (((x : ℂ) - a)⁻¹ - ((x : ℂ) - b)⁻¹) := fun x => by
    have h1 : (x : ℂ) - a ≠ 0 := sub_ne_zero_of_im (by rw [ofReal_im]; linarith)
    have h2 : (x : ℂ) - b ≠ 0 := sub_ne_zero_of_im (by rw [ofReal_im]; linarith)
    field_simp; ring
  simp only [e]
  rw [integral_const_mul, h]; ring

/-- The product of two simple fractions is integrable on the real line. -/
theorem integrable_inv_mul_inv {a b : ℂ} (ha : a.im ≠ 0) (hb : b.im ≠ 0) :
    Integrable fun x : ℝ => ((x : ℂ) - a)⁻¹ * ((x : ℂ) - b)⁻¹ := by
  have key : ∀ {w : ℂ}, w.im ≠ 0 → MemLp (fun x : ℝ => ((x : ℂ) - w)⁻¹) 2 := by
    intro w hw
    have hc : Continuous fun x : ℝ => ((x : ℂ) - w)⁻¹ := (by fun_prop :
      Continuous fun x : ℝ => (x : ℂ) - w).inv₀ fun x =>
        sub_ne_zero_of_im (by rw [ofReal_im]; exact hw.symm)
    refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
    have h1 := integrable_inv_sub_inv (Y := 0) (a := w) (b := conj w) hw (by simpa using hw)
    simp only [ln_zero] at h1
    refine (h1.norm.const_mul (1 / (2 * |w.im|))).congr (Eventually.of_forall fun x => ?_)
    have h2 : (x : ℂ) - w ≠ 0 := sub_ne_zero_of_im (by rw [ofReal_im]; exact hw.symm)
    have h3 : (x : ℂ) - conj w ≠ 0 :=
      sub_ne_zero_of_im (by rw [ofReal_im, conj_im]; exact (neg_ne_zero.2 hw).symm)
    have h4 : ((x : ℂ) - w)⁻¹ - ((x : ℂ) - conj w)⁻¹ =
        (w - conj w) * (((x : ℂ) - w)⁻¹ * ((x : ℂ) - conj w)⁻¹) := by field_simp; ring
    have h5 : ‖(x : ℂ) - conj w‖ = ‖(x : ℂ) - w‖ := by
      rw [← norm_conj ((x : ℂ) - w)]; simp
    have h6 : ‖w - conj w‖ = 2 * |w.im| := by rw [sub_conj]; simp
    have h7 : |w.im| ≠ 0 := abs_ne_zero.2 hw
    have h8 : ‖(x : ℂ) - w‖ ≠ 0 := norm_ne_zero_iff.2 h2
    simp only [h4, norm_mul, norm_inv, h5, h6]
    field_simp
  exact (key ha).integrable_mul (key hb)

/-- The semigroup property of the Poisson kernels. -/
theorem integral_poisson_mul {z : ℂ} (hz : z.im < 0) :
    Integrable (fun x : ℝ => |z.im| / ‖(x : ℂ) - z‖ ^ 2 * (1 + x ^ 2)⁻¹) ∧
    ∫ x : ℝ, |z.im| / ‖(x : ℂ) - z‖ ^ 2 * (1 + x ^ 2)⁻¹ =
      Real.pi * ((1 + |z.im|) / (z.re ^ 2 + (1 + |z.im|) ^ 2)) := by
  set F : ℝ → ℂ := fun x => 1 / 2 * (((x : ℂ) - z)⁻¹ * ((x : ℂ) - I)⁻¹ -
    ((x : ℂ) - z)⁻¹ * ((x : ℂ) - -I)⁻¹) with hF
  have i1 := integrable_inv_mul_inv (a := z) (b := I) hz.ne (by simp)
  have i2 := integrable_inv_mul_inv (a := z) (b := -I) hz.ne (by simp)
  have hFi : Integrable F := (i1.sub i2).const_mul _
  have hre : ∀ x : ℝ, (F x).re = |z.im| / ‖(x : ℂ) - z‖ ^ 2 * (1 + x ^ 2)⁻¹ := by
    intro x
    have h1 : (x : ℂ) - I ≠ 0 := sub_ne_zero_of_im (by simp)
    have h2 : (x : ℂ) - -I ≠ 0 := sub_ne_zero_of_im (by simp)
    have h3 : (1 : ℂ) + x ^ 2 = ((x : ℂ) - I) * ((x : ℂ) - -I) := by linear_combination I_sq
    have h4 : F x = I * ((x : ℂ) - z)⁻¹ * (((1 + x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [h3, hF]; field_simp; ring
    have h5 : (I * ((x : ℂ) - z)⁻¹).re = |z.im| / ‖(x : ℂ) - z‖ ^ 2 := by
      rw [abs_of_neg hz, I_mul_re, inv_im, normSq_eq_norm_sq]; simp [neg_div]
    rw [h4, re_mul_ofReal, h5]
  refine ⟨hFi.re.congr (Eventually.of_forall fun x => hre x), ?_⟩
  have h1 : ∫ x, F x = 1 / 2 * (2 * Real.pi * I / (I - z)) := by
    rw [hF, integral_const_mul, integral_sub i1 i2, integral_inv_mul_inv hz (by simp),
      integral_inv_mul_inv_eq_zero hz (by simp), sub_zero]
  have h2 : ∫ x, (F x).re = (∫ x, F x).re := integral_re hFi
  simp only [hre] at h2
  rw [h2, h1, abs_of_neg hz]
  have h3 : (1 / 2 * (2 * Real.pi * I / (I - z)) : ℂ) = (Real.pi : ℝ) * (I * (I - z)⁻¹) := by
    ring
  rw [h3, re_ofReal_mul, I_mul_re, inv_im, normSq_apply]
  congr 1
  simp only [sub_im, I_im, sub_re, I_re]
  rw [neg_div, neg_neg]
  congr 1; ring

/-- (3.5). The points of `S` form a countable set, because `P_S` is finite somewhere. -/
theorem lintegral_poisson (hS : InLowerHalfPlane S) {x₀ : ℝ} (h0 : poisson S x₀ < ⊤) :
    ∫⁻ x, poisson S x * ENNReal.ofReal (1 + x ^ 2)⁻¹ =
      ∑' z : ℂ, (S z : ℝ≥0∞) *
        ENNReal.ofReal (Real.pi * ((1 + |z.im|) / (z.re ^ 2 + (1 + |z.im|) ^ 2))) := by
  set T : Set ℂ := {z | S z ≠ 0} with hT
  have hcount : T.Countable := by
    have h1 := Summable.countable_support_ennreal h0.ne
    refine h1.mono fun z hz => ?_
    have h2 := hS z hz
    have h3 : (x₀ : ℂ) - z ≠ 0 := sub_ne_zero_of_im (by rw [ofReal_im]; linarith)
    simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
    refine ⟨hz, ?_⟩
    rw [ENNReal.ofReal_eq_zero, not_le]
    have : 0 < |z.im| := abs_pos.2 h2.ne
    have : 0 < ‖(x₀ : ℂ) - z‖ := norm_pos_iff.2 h3
    positivity
  have := hcount.to_subtype
  have h1 : ∀ x, poisson S x * ENNReal.ofReal (1 + x ^ 2)⁻¹ = ∑' z : T, (S z : ℝ≥0∞) *
      ENNReal.ofReal (|(z : ℂ).im| / ‖(x : ℂ) - z‖ ^ 2 * (1 + x ^ 2)⁻¹) := by
    intro x
    have h2 : poisson S x = ∑' z : T, (S z : ℝ≥0∞) *
        ENNReal.ofReal (|(z : ℂ).im| / ‖(x : ℂ) - z‖ ^ 2) := by
      rw [tsum_subtype_eq_of_support_subset (f := fun z : ℂ => (S z : ℝ≥0∞) *
        ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2))]
      · rfl
      · intro z hz h; exact hz (by simp [h])
    rw [h2, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun z => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp only [h1]
  have hm : ∀ z : ℂ, Measurable fun x : ℝ => (S z : ℝ≥0∞) *
      ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2 * (1 + x ^ 2)⁻¹) := fun z => by fun_prop
  rw [lintegral_tsum fun z : T => (hm z).aemeasurable,
    ← tsum_subtype_eq_of_support_subset (s := T) (fun z hz h => hz (by simp [h]))]
  refine tsum_congr fun z => ?_
  have h2 := integral_poisson_mul (hS z z.2)
  rw [lintegral_const_mul _ (by fun_prop), ← h2.2, ofReal_integral_eq_lintegral_ofReal h2.1
    (Eventually.of_forall fun x => by positivity)]

/-- The Blaschke condition and the absence of finite accumulation points. -/
theorem blaschkeSet_of_integrable (hS : InLowerHalfPlane S) (hfin : ∀ᵐ x : ℝ, poisson S x < ⊤)
    {ℓ : ℝ} (h : Integrable (phaseQ S 0 ℓ)) : BlaschkeSet S := by
  obtain ⟨x₀, hx₀⟩ := hfin.exists
  set c : ℂ → ℝ := fun z => (1 + |z.im|) / (z.re ^ 2 + (1 + |z.im|) ^ 2) with hc
  have hc0 : ∀ z, 0 ≤ c z := fun z => by positivity
  have hP : ∀ x, (poisson S x).toReal = phaseQ S 0 ℓ x + ℓ := fun x => by simp [phaseQ]
  have h1 : Integrable fun x : ℝ => (poisson S x).toReal * (1 + x ^ 2)⁻¹ := by
    simp only [hP, add_mul]
    refine Integrable.add ?_ (integrable_inv_one_add_sq.const_mul ℓ)
    refine h.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have h2 : ∫⁻ x, poisson S x * ENNReal.ofReal (1 + x ^ 2)⁻¹ < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) h1.lintegral_lt_top
    filter_upwards [hfin] with x hx
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  rw [lintegral_poisson hS hx₀] at h2
  have h3 : Summable fun z : ℂ => (S z : ℝ) * (Real.pi * c z) := by
    have h4 := ENNReal.summable_toReal h2.ne
    refine h4.congr fun z => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  have h4 : Summable fun z : ℂ => (S z : ℝ) * c z := by
    refine (h3.mul_left (Real.pi)⁻¹).congr fun z => ?_
    have := Real.pi_ne_zero
    field_simp
  have hcle : ∀ z : ℂ, (1 + |z.im|) / (2 * (1 + ‖z‖ ^ 2)) ≤ c z := fun z => by
    have h5 : ‖z‖ ^ 2 = z.re ^ 2 + |z.im| ^ 2 := by
      rw [sq_abs, ← normSq_eq_norm_sq, normSq_apply]; ring
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith [sq_nonneg (|z.im| - 1), sq_nonneg z.re]
  refine ⟨hS, ?_, fun R => ?_⟩
  · refine (h4.mul_left 2).of_nonneg_of_le (fun z => by positivity) fun z => ?_
    have h5 : |z.im| / (1 + ‖z‖ ^ 2) ≤ 2 * ((1 + |z.im|) / (2 * (1 + ‖z‖ ^ 2))) := by
      rw [show 2 * ((1 + |z.im|) / (2 * (1 + ‖z‖ ^ 2))) = (1 + |z.im|) / (1 + ‖z‖ ^ 2) by
        field_simp]
      gcongr; linarith
    calc _ ≤ (S z : ℝ) * (2 * c z) := by
          gcongr; exact h5.trans (by gcongr; exact hcle z)
      _ = _ := by ring
  · have h5 := h4.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (show 0 < 1 / (2 * (1 + R ^ 2)) by positivity))
    refine (eventually_cofinite.1 h5).subset fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hz
    simp only [mem_ofPred_eq, not_lt]
    have h6 : (1 : ℝ) ≤ S z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz1
    have h7 : 1 / (2 * (1 + R ^ 2)) ≤ c z := by
      refine le_trans ?_ (hcle z)
      have : ‖z‖ ^ 2 ≤ R ^ 2 := by gcongr
      gcongr
      linarith [abs_nonneg z.im]
    nlinarith [hc0 z]

end HalfLine
