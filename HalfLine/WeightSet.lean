module

public import HalfLine.Blaschke

/-!
# The shifted multiset of Section 5

`V = (Λ - i) ⊔ {-i}`. If `Λ` satisfies the conditions of Theorem 1.2, then `D(V) < ∞`, so that `V`
satisfies the Blaschke condition. We also prove the lower bound for a Blaschke product at the
points `x - is` that are far from the zeros, which gives (5.3).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal

namespace HalfLine

namespace Hormander

/-- The multiset `V = (S - i) ⊔ {-i}`. -/
def shiftSet (S : ℂ → ℕ) (z : ℂ) : ℕ := S (z + I) + if z = -I then 1 else 0

variable {S : ℂ → ℕ} {c : ℝ}

theorem le_neg_im_of_strip (hc : 0 < c) (h : OutsideLogStrip S c) {z : ℂ} (hz : S z ≠ 0) :
    c ≤ -z.im := by
  have h1 : 1 ≤ Real.log (Real.exp 1 + ‖z‖) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [norm_nonneg z]
  have h2 := h z hz
  nlinarith

theorem shiftSet_cases (hc : 0 < c) (h : OutsideLogStrip S c) {z : ℂ} (hz : shiftSet S z ≠ 0) :
    z = -I ∨ (S (z + I) ≠ 0 ∧ c + 1 ≤ -z.im) := by
  by_cases h1 : z = -I
  · exact Or.inl h1
  · have h2 : S (z + I) ≠ 0 := by simpa [shiftSet, h1] using hz
    have h3 := le_neg_im_of_strip hc h h2
    simp only [add_im, I_im] at h3
    exact Or.inr ⟨h2, by linarith⟩

theorem shiftSet_im_le (hc : 0 < c) (h : OutsideLogStrip S c) {z : ℂ} (hz : shiftSet S z ≠ 0) :
    z.im ≤ -1 := by
  rcases shiftSet_cases hc h hz with rfl | h1
  · simp
  · linarith [h1.2]

theorem norm_real_sub_sq (x : ℝ) (z : ℂ) : ‖(x : ℂ) - z‖ ^ 2 = (x - z.re) ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring

/-- The Poisson kernel of the shifted point is at most `1 + 1/c` times the original one. -/
theorem kernel_shift_le (hc : 0 < c) {w : ℂ} (hw : c ≤ -w.im) (x : ℝ) :
    |(w - I).im| / ‖(x : ℂ) - (w - I)‖ ^ 2 ≤ (1 + 1 / c) * (|w.im| / ‖(x : ℂ) - w‖ ^ 2) := by
  rw [norm_real_sub_sq, norm_real_sub_sq]
  simp only [sub_re, I_re, sub_zero, sub_im, I_im]
  have h1 : w.im < 0 := by linarith
  rw [abs_of_neg h1, abs_of_neg (by linarith : w.im - 1 < 0), ← mul_div_assoc]
  have h2 : 0 < w.im ^ 2 := by have := h1.ne; positivity
  apply div_le_div₀ (by have := h1.le; have : 0 ≤ -w.im := by linarith
                        positivity) _ (by positivity) (by nlinarith)
  have h3 : 1 ≤ 1 / c * -w.im := by
    rw [one_div, ← div_eq_inv_mul, one_le_div hc]; exact hw
  linarith

theorem poisson_shiftSet_le (hc : 0 < c) (h : OutsideLogStrip S c) (x : ℝ) :
    poisson (shiftSet S) x ≤ ENNReal.ofReal (1 + 1 / c) * poissonSup S + 1 := by
  have h1 : poisson (shiftSet S) x = (∑' z : ℂ, (S (z + I) : ℝ≥0∞) *
      ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2)) + ∑' z : ℂ, (if z = -I then
        ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) else 0) := by
    rw [poisson, ← tsum_add]
    refine tsum_congr fun z => ?_
    by_cases hz : z = -I <;> simp [shiftSet, hz, add_mul]
  rw [h1]
  refine add_le_add ?_ ?_
  · calc _ = ∑' w : ℂ, (S w : ℝ≥0∞) *
          ENNReal.ofReal (|(w - I).im| / ‖(x : ℂ) - (w - I)‖ ^ 2) := by
          rw [← (Equiv.addRight I).tsum_eq fun w : ℂ => (S w : ℝ≥0∞) *
            ENNReal.ofReal (|(w - I).im| / ‖(x : ℂ) - (w - I)‖ ^ 2)]
          simp
      _ ≤ ∑' w : ℂ, ENNReal.ofReal (1 + 1 / c) * ((S w : ℝ≥0∞) *
          ENNReal.ofReal (|w.im| / ‖(x : ℂ) - w‖ ^ 2)) := by
          refine tsum_le_tsum fun w => ?_
          by_cases hw : S w = 0
          · simp [hw]
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact kernel_shift_le hc (le_neg_im_of_strip hc h hw) x
      _ = ENNReal.ofReal (1 + 1 / c) * poisson S x := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact le_iSup (poisson S) x
  · rw [tsum_eq_single (-I) fun z hz => by simp [hz]]
    rw [ite_eq_left rfl, norm_real_sub_sq, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_one] <;> simp <;> positivity

theorem poissonSup_shiftSet_lt_top (hD : poissonSup S < ⊤) (hc : 0 < c)
    (h : OutsideLogStrip S c) : poissonSup (shiftSet S) < ⊤ :=
  (iSup_le (poisson_shiftSet_le hc h)).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD, ENNReal.one_lt_top⟩)

/-- A multiset below the line `Im z = -1` with a bounded Poisson density satisfies the Blaschke
condition. -/
theorem blaschkeSet_of_poissonSup {V : ℂ → ℕ} (h1 : ∀ z, V z ≠ 0 → z.im ≤ -1)
    (hD : poissonSup V < ⊤) : BlaschkeSet V := by
  have h0 : poisson V 0 ≠ ⊤ := ((le_iSup (poisson V) 0).trans_lt hD).ne
  refine ⟨fun z hz => by linarith [h1 z hz], ?_, fun R => ?_⟩
  · have hs := ENNReal.summable_toReal h0
    refine hs.of_nonneg_of_le (fun z => by positivity) fun z => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    by_cases hz : V z = 0
    · simp [hz]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by have := h1 z hz; simp [h] at this; linarith
    simp only [ofReal_zero, zero_sub, norm_neg]
    gcongr
    linarith
  · by_cases hR : R ≤ 0
    · refine Set.finite_empty.subset fun z hz => ?_
      have h2 := h1 z hz.1
      have h3 := (abs_im_le_norm z).trans (hz.2.trans hR)
      linarith [abs_nonneg z.im, neg_abs_le z.im]
    · push Not at hR
      have hfin := ENNReal.finite_const_le_of_tsum_ne_top h0
        (ε := ENNReal.ofReal (1 / R ^ 2)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
      refine hfin.subset fun z hz => ?_
      have h2 := h1 z hz.1
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by simp [h] at h2; linarith
      change ENNReal.ofReal (1 / R ^ 2) ≤ (V z : ℝ≥0∞) * _
      have h3 : (1 : ℝ≥0∞) ≤ V z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz.1
      refine le_trans ?_ (le_mul_of_one_le_left zero_le h3)
      apply ENNReal.ofReal_le_ofReal
      simp only [ofReal_zero, zero_sub, norm_neg]
      have h4 : 1 ≤ |z.im| := by rw [abs_of_neg (by linarith)]; linarith
      have h5 := hz.2
      gcongr

/-! ### The lower bound for the Blaschke product -/

/-- The factor of the Blaschke product at the point `x - is`. -/
theorem norm_blFactor_sq {l : ℂ} (hl : l.im < 0) (x s : ℝ) :
    ‖blFactor l (x - s * I)‖ ^ 2 =
      ((x - l.re) ^ 2 + (s + l.im) ^ 2) / ((x - l.re) ^ 2 + (s - l.im) ^ 2) := by
  have h0 : l ≠ 0 := fun h => by simp [h] at hl
  have h1 : ‖(starRingEnd ℂ) l / l‖ = 1 := by
    rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 h0)]
  rw [blFactor, norm_mul, h1, one_mul, norm_div, div_pow, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp
  congr 1 <;> ring

/-- One factor in (5.3). -/
theorem exp_le_norm_blFactor {l : ℂ} (hl : l.im < 0) {x s K : ℝ} (hs : 0 ≤ s)
    (hK : (x - l.re) ^ 2 + l.im ^ 2 ≤ K * ((x - l.re) ^ 2 + (s + l.im) ^ 2)) :
    Real.exp (-(2 * K * s * (|l.im| / ‖(x : ℂ) - l‖ ^ 2))) ≤ ‖blFactor l (x - s * I)‖ := by
  have hpos : 0 < (x - l.re) ^ 2 + l.im ^ 2 := by have := hl.ne; positivity
  have hd : 0 < (x - l.re) ^ 2 + (s - l.im) ^ 2 := by
    have : 0 < s - l.im := by linarith
    positivity
  have hn0 : 0 ≤ (x - l.re) ^ 2 + (s + l.im) ^ 2 := by positivity
  have hn : 0 < (x - l.re) ^ 2 + (s + l.im) ^ 2 := by
    refine lt_of_le_of_ne hn0 fun h => ?_
    rw [← h, mul_zero] at hK; linarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_blFactor_sq hl x s, ← Real.exp_natCast_mul, norm_real_sub_sq, abs_of_neg hl,
    le_div_iff₀ hd]
  set P := -l.im / ((x - l.re) ^ 2 + l.im ^ 2)
  have hP : P * ((x - l.re) ^ 2 + l.im ^ 2) = -l.im := div_mul_cancel₀ _ hpos.ne'
  have hP0 : 0 ≤ P := div_nonneg (by linarith) hpos.le
  have h1 : (x - l.re) ^ 2 + (s - l.im) ^ 2 ≤
      ((x - l.re) ^ 2 + (s + l.im) ^ 2) * (1 + 4 * K * s * P) := by
    have h2 : s * P * ((x - l.re) ^ 2 + l.im ^ 2) ≤
        s * P * (K * ((x - l.re) ^ 2 + (s + l.im) ^ 2)) := by gcongr
    nlinarith
  have h3 : 1 + 4 * K * s * P ≤ Real.exp (4 * K * s * P) := by
    linarith [Real.add_one_le_exp (4 * K * s * P)]
  calc _ ≤ Real.exp ((2 : ℕ) * -(2 * K * s * P)) *
        (((x - l.re) ^ 2 + (s + l.im) ^ 2) * Real.exp (4 * K * s * P)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = (Real.exp ((2 : ℕ) * -(2 * K * s * P)) * Real.exp (4 * K * s * P)) *
        ((x - l.re) ^ 2 + (s + l.im) ^ 2) := by ring
    _ = _ := by
      rw [← Real.exp_add, show ((2 : ℕ) * -(2 * K * s * P) + 4 * K * s * P : ℝ) = 0 by
        push_cast; ring, Real.exp_zero, one_mul]

/-- The bound (5.3) for a Blaschke product, under a separation condition with the constant `K`. -/
theorem exp_le_norm_blaschke {V : ℂ → ℕ} (hV : BlaschkeSet V) {x s K : ℝ} (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : ∀ l, V l ≠ 0 →
      (x - l.re) ^ 2 + l.im ^ 2 ≤ K * ((x - l.re) ^ 2 + (s + l.im) ^ 2)) :
    Real.exp (-(2 * K * s * (poisson V x).toReal)) ≤ ‖blaschke V (x - s * I)‖ := by
  have hne : ∀ l, V l ≠ 0 → (x - s * I : ℂ) ≠ (starRingEnd ℂ) l := fun l hl h => by
    have h1 := congrArg im h
    simp at h1
    linarith [hV.low l hl]
  have h1 := (hasProd_blaschke hV hne).norm
  refine ge_of_tendsto' h1 fun F => ?_
  have h2 : ∑ l ∈ F, (V l : ℝ) * (|l.im| / ‖(x : ℂ) - l‖ ^ 2) ≤ (poisson V x).toReal := by
    have h3 := ENNReal.toReal_mono (poisson_lt_top hV x).ne
      (sum_le_tsum (f := fun z : ℂ => (V z : ℝ≥0∞) *
        ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2)) F)
    rw [ENNReal.toReal_sum fun l _ => ENNReal.mul_ne_top (by simp) (by simp)] at h3
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  calc _ ≤ Real.exp (-(2 * K * s * ∑ l ∈ F, (V l : ℝ) * (|l.im| / ‖(x : ℂ) - l‖ ^ 2))) := by
        gcongr
    _ = ∏ l ∈ F, Real.exp (-(2 * K * s * (|l.im| / ‖(x : ℂ) - l‖ ^ 2))) ^ V l := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ ∏ l ∈ F, ‖blFactor l (x - s * I) ^ V l‖ := by
        refine Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ => ?_
        rw [norm_pow]
        by_cases hl : V l = 0
        · simp [hl]
        gcongr
        exact exp_le_norm_blFactor (hV.low l hl) hs (hK l hl)

end Hormander

end HalfLine
