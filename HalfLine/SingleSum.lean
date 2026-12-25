module

public import HalfLine.SingleLocal
public import HalfLine.PerturbSum

/-!
# The sum `S` near an isolated pole

Estimate (6.10) in the proof of Proposition 6.2: near `b_n = a_n - π/4 - iY_n` the sum `S` is
`i d_n / (a_n Y_n)` with a small relative error.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

theorem norm_sq_sub_sq_ge (z : ℂ) (b : ℝ) : |z.re - b| * |z.re + b| ≤ ‖z ^ 2 - (b : ℂ) ^ 2‖ := by
  rw [sq_sub_sq, norm_mul, mul_comm]
  have h1 := abs_re_le_norm (z - b)
  have h2 := abs_re_le_norm (z + b)
  rw [sub_re, ofReal_re] at h1
  rw [add_re, ofReal_re] at h2
  exact mul_le_mul h2 h1 (abs_nonneg _) (norm_nonneg _)

/-- The term of `S` with the pole `a = π m`. -/
theorem norm_main_term_le {m : ℕ} {Y d : ℝ} (hY : 2 ≤ Y) (hYa : 2 * Y ≤ Real.pi * m) (hd : 0 < d)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖2 * (d : ℂ) / ((pertB m Y + ζ) ^ 2 - (Real.pi * m : ℂ) ^ 2) -
      I * (d / (Real.pi * m * Y) : ℝ)‖ ≤
      (8 / Y + 8 * Y / (Real.pi * m)) * (d / (Real.pi * m * Y)) := by
  set a : ℝ := Real.pi * m with ha
  have ha0 : 0 < a := by linarith
  have hY0 : 0 < Y := by linarith
  have hac : (Real.pi * m : ℂ) = (a : ℂ) := by rw [ha]; push_cast; rfl
  set s : ℂ := ζ - Real.pi / 4 with hs
  have hs2 : ‖s‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have : ‖(Real.pi / 4 : ℂ)‖ = Real.pi / 4 := by
      rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]; linarith [Real.pi_lt_four]
  set w : ℂ := -(I * Y) + s with hw
  have hz : pertB m Y + ζ = a + w := by rw [pertB, hac, hw, hs]; ring
  have hIY : ‖I * (Y : ℂ)‖ = Y := by simp [abs_of_pos hY0]
  have hw1 : ‖w‖ ≤ 2 * Y := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, hIY]; linarith
  have hw2 : Y / 2 ≤ ‖w‖ := by
    have h1 := abs_im_le_norm ζ
    have h2 := neg_abs_le w.im
    have h3 := abs_im_le_norm w
    have h4 : w.im = -Y + ζ.im := by
      rw [hw, hs, show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl]
      simp
    have h5 := le_abs_self ζ.im
    rw [abs_of_nonpos (by linarith : w.im ≤ 0)] at h3
    linarith
  have hw3 : a ≤ ‖2 * a + w‖ := by
    have h1 := norm_sub_norm_le (2 * a : ℂ) (-w)
    rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg ha0.le] at h1
    linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hw0' : 2 * a + w ≠ 0 := norm_pos_iff.1 (by linarith)
  have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hY0' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
  have key : 2 * (d : ℂ) / ((pertB m Y + ζ) ^ 2 - (Real.pi * m : ℂ) ^ 2) -
      I * (d / (a * Y) : ℝ) =
      ((d / (a * Y) : ℝ) : ℂ) * ((-(2 * a * I * s) - I * w ^ 2) / (w * (2 * a + w))) := by
    rw [hz, hac, show ((a : ℂ) + w) ^ 2 - a ^ 2 = w * (2 * a + w) by ring]
    push_cast
    field_simp
    rw [hw]
    linear_combination 2 * a * Y * I_sq
  rw [key, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [norm_div, norm_mul]
  have h1 : ‖-(2 * a * I * s) - I * w ^ 2‖ ≤ 4 * a + 4 * Y ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg ha0.le, norm_pow]
    nlinarith [norm_nonneg w]
  calc _ ≤ (4 * a + 4 * Y ^ 2) / (Y / 2 * a) := by gcongr
    _ = _ := by field_simp; ring

variable {k : ℕ → ℕ} {d : ℕ → ℝ}

theorem lac_mul_le (hk : ∀ n, 2 * k n ≤ k (n + 1)) (n i : ℕ) : 2 ^ i * k n ≤ k (n + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc 2 ^ (i + 1) * k n = 2 * (2 ^ i * k n) := by ring
      _ ≤ 2 * k (n + i) := by gcongr
      _ ≤ _ := hk _

/-- The terms with the poles `a_j ≤ a_n / 2`. -/
theorem norm_term_below {a b d : ℝ} (ha : 8 ≤ a) (hb0 : 0 ≤ b) (hb : 2 * b ≤ a) (hd : 0 < d)
    (hd1 : d ≤ 1) {z : ℂ} (hz : |z.re - a| ≤ 2) :
    ‖2 * (d : ℂ) / (z ^ 2 - (b : ℂ) ^ 2)‖ ≤ 16 / a ^ 2 := by
  have h1 := norm_sq_sub_sq_ge z b
  obtain ⟨h2, h3⟩ := abs_le.1 hz
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
  have h4 : a ^ 2 / 8 ≤ ‖z ^ 2 - (b : ℂ) ^ 2‖ := by
    refine le_trans ?_ h1
    have h5 : a / 4 ≤ z.re - b := by linarith
    have h6 : a / 2 ≤ z.re + b := by linarith
    calc a ^ 2 / 8 = a / 4 * (a / 2) := by ring
      _ ≤ _ := mul_le_mul h5 h6 (by linarith) (by linarith)
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hd.le]
  calc _ ≤ 2 * 1 / (a ^ 2 / 8) := by gcongr
    _ = _ := by field_simp; ring

/-- The terms with the poles `a_j ≥ 2 a_n`. -/
theorem norm_term_above {a b d : ℝ} (ha : 8 ≤ a) (hb : 2 * a ≤ b) (hd : 0 < d)
    (hd1 : d ≤ 1) {z : ℂ} (hz : |z.re - a| ≤ 2) :
    ‖2 * (d : ℂ) / (z ^ 2 - (b : ℂ) ^ 2)‖ ≤ 8 / b ^ 2 := by
  have h1 := norm_sq_sub_sq_ge z b
  obtain ⟨h2, h3⟩ := abs_le.1 hz
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at h1
  have h4 : b ^ 2 / 4 ≤ ‖z ^ 2 - (b : ℂ) ^ 2‖ := by
    refine le_trans ?_ h1
    calc b ^ 2 / 4 = b / 4 * b := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hb0 : 0 < b := by linarith
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hd.le]
  calc _ ≤ 2 * 1 / (b ^ 2 / 4) := by gcongr
    _ = _ := by field_simp; ring

theorem pertB_re_near (m : ℕ) (Y : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    |(pertB m Y + ζ).re - Real.pi * m| ≤ 2 := by
  rw [pertB_re]
  have h1 := abs_le.1 ((abs_re_le_norm ζ).trans hζ)
  rw [abs_le]
  constructor <;> linarith [Real.pi_pos, Real.pi_lt_four]

/-- The sum of the terms with `j ≠ n`. -/
theorem norm_pertS_sub_term_le (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1))
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1) (n : ℕ) (Y : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖pertS k d (pertB (k n) Y + ζ) -
      2 * (d n : ℂ) / ((pertB (k n) Y + ζ) ^ 2 - (Real.pi * k n : ℂ) ^ 2)‖ ≤
      16 * (n + 1) / (Real.pi * k n) ^ 2 := by
  have hk4 : ∀ j, 4 ≤ k j := fun j => by
    have h1 := lac_mul_le hk 0 j
    have h2 := Nat.one_le_two_pow (n := j)
    rw [zero_add] at h1
    nlinarith
  have hcast : ∀ i j, k i ≤ k (i + j) := fun i j => by
    have h1 := lac_mul_le hk i j
    have h2 := Nat.one_le_two_pow (n := j)
    nlinarith
  have hp := Real.pi_gt_three
  have ha8 : ∀ j, 8 ≤ Real.pi * k j := fun j => by
    have : (4 : ℝ) ≤ k j := by exact_mod_cast hk4 j
    nlinarith
  set z := pertB (k n) Y + ζ with hz
  have hzr : |z.re - Real.pi * k n| ≤ 2 := pertB_re_near _ _ hζ
  set f : ℕ → ℂ := fun j => 2 * (d j : ℂ) / (z ^ 2 - (Real.pi * k j : ℂ) ^ 2) with hf
  set a := Real.pi * k n with ha
  have ha0 : 0 < a := by linarith [ha8 n]
  have hcst : ∀ j, (Real.pi * k j : ℂ) = ((Real.pi * k j : ℝ) : ℂ) := fun j => by push_cast; rfl
  have htail : ∀ i, ‖f (i + (n + 1))‖ ≤ 2 / a ^ 2 * (1 / 2) ^ i := by
    intro i
    have h1 := lac_mul_le hk n (i + 1)
    have h2 : (2 : ℝ) ^ (i + 1) * k n ≤ k (i + (n + 1)) := by
      rw [show n + (i + 1) = i + (n + 1) by ring] at h1
      exact_mod_cast h1
    have h3 : 2 ^ (i + 1) * a ≤ Real.pi * k (i + (n + 1)) := by
      rw [ha]; nlinarith
    have h4 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have h5 : 2 * a ≤ Real.pi * k (i + (n + 1)) := by
      refine le_trans ?_ h3
      rw [pow_succ]; nlinarith
    rw [hf]
    simp only
    rw [hcst]
    refine (norm_term_above (ha8 n) h5 (hd _).1 (hd _).2 hzr).trans ?_
    calc 8 / (Real.pi * k (i + (n + 1))) ^ 2 ≤ 8 / (2 ^ (i + 1) * a) ^ 2 := by gcongr
      _ = 2 / a ^ 2 * (1 / 2 ^ i) ^ 2 := by rw [pow_succ]; field_simp; ring
      _ ≤ 2 / a ^ 2 * (1 / 2 ^ i) := by
        gcongr
        exact pow_le_of_le_one (by positivity) (div_le_one_of_le₀ h4 (by positivity)) two_ne_zero
      _ = _ := by rw [one_div_pow]
  have hgeo : HasSum (fun i : ℕ => 2 / a ^ 2 * (1 / 2 : ℝ) ^ i) (2 / a ^ 2 * 2) :=
    hasSum_geometric_two.mul_left _
  have hsum : Summable f :=
    (summable_nat_add_iff (n + 1)).1 (Summable.of_norm_bounded hgeo.summable htail)
  have h1 := hsum.sum_add_tsum_nat_add (n + 1)
  rw [Finset.sum_range_succ] at h1
  change ‖∑' j, f j - f n‖ ≤ _
  rw [← h1, show ∑ j ∈ Finset.range n, f j + f n + ∑' i, f (i + (n + 1)) - f n =
    ∑ j ∈ Finset.range n, f j + ∑' i, f (i + (n + 1)) by ring]
  have h2 : ‖∑ j ∈ Finset.range n, f j‖ ≤ n * (16 / a ^ 2) := by
    refine (norm_sum_le_of_le (n := fun _ => 16 / a ^ 2) _ fun j hj => ?_).trans (by simp)
    rw [hf]
    simp only
    rw [hcst]
    refine norm_term_below (ha8 n) (by positivity) ?_ (hd _).1 (hd _).2 hzr
    have h3 : 2 * k j ≤ k n := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
      rw [show j + i + 1 = (j + 1) + i by ring]
      exact (hk j).trans (hcast _ _)
    have h4 : (2 : ℝ) * k j ≤ k n := by exact_mod_cast h3
    nlinarith
  have h3 := tsum_of_norm_bounded hgeo htail
  refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
  rw [mul_div_assoc', ← mul_div_right_comm, ← add_div]
  gcongr
  linarith

end HalfLine
