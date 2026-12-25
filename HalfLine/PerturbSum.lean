module

public import HalfLine.Perturb

/-!
# The sum `S` on the real line

The zeros of `1 + S`, where `S` is the sum (6.3): `S` decreases between its poles, and in each
interval `(a_j - π/2, a_j)` there is exactly one zero `α_j` of `1 + S`; there are no other positive
zeros. The function `(1 + S(z)) sin z`, extended to the poles, is `pertN`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ComplexConjugate

namespace HalfLine

variable {ι : Type} {k : ι → ℕ} {d : ι → ℝ}

/-- The sum (6.3) on the real line. At a pole the corresponding term is zero. -/
def pertR (k : ι → ℕ) (d : ι → ℝ) (x : ℝ) : ℝ := ∑' j, 2 * d j / (x ^ 2 - (Real.pi * k j) ^ 2)

theorem pertS_ofReal (x : ℝ) : pertS k d x = pertR k d x := by
  rw [pertS, pertR, ofReal_tsum]
  exact tsum_congr fun j => by push_cast; rfl

theorem pi_le_pole (hk0 : ∀ j, 0 < k j) (j : ι) : Real.pi ≤ Real.pi * k j := by
  have : (1 : ℝ) ≤ k j := by exact_mod_cast hk0 j
  nlinarith [Real.pi_pos]

theorem summable_pertR (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hd2 : Summable fun j => d j ^ 2) (x : ℝ) :
    Summable fun j => 2 * d j / (x ^ 2 - (Real.pi * k j) ^ 2) := by
  refine Summable.of_norm_bounded_eventually ((pert_summable hk hd hd2).mul_left 4) ?_
  have h1 : Tendsto (fun j => (k j : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ hk.tendsto_cofinite)
  filter_upwards [h1.eventually_ge_atTop |x|] with j hj
  have ha := pi_le_pole hk0 j
  have h3 := Real.pi_gt_three
  have h4 : 3 * |x| ≤ Real.pi * k j := by nlinarith [abs_nonneg x]
  have h5 : Real.pi * k j / 2 ≤ (Real.pi * k j) ^ 2 - x ^ 2 := by
    rw [← sq_abs x]
    nlinarith [abs_nonneg x]
  have h6 : 0 < Real.pi * k j / 2 := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_sub_comm, abs_of_pos (h6.trans_le h5),
    abs_of_pos (by linarith [hd j] : 0 < 2 * d j)]
  refine (div_le_div_of_nonneg_left (by linarith [hd j]) h6 h5).trans (le_of_eq ?_)
  field_simp
  ring

/-- `S` decreases on intervals without poles. The manuscript differentiates the series. -/
theorem pertR_lt [Nonempty ι] (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j)
    (hd : ∀ j, 0 < d j) (hd2 : Summable fun j => d j ^ 2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (h : ∀ j, Real.pi * k j < x ∨ y < Real.pi * k j) : pertR k d y < pertR k d x := by
  have key : ∀ j, 2 * d j / (y ^ 2 - (Real.pi * k j) ^ 2) <
      2 * d j / (x ^ 2 - (Real.pi * k j) ^ 2) := by
    intro j
    have h0 : 0 < 2 * d j := by linarith [hd j]
    have ha : 0 < Real.pi * k j := Real.pi_pos.trans_le (pi_le_pole hk0 j)
    rcases h j with h | h
    · exact div_lt_div_of_pos_left h0 (by nlinarith) (by nlinarith)
    · rw [← neg_sub, ← neg_sub ((Real.pi * k j) ^ 2) (x ^ 2), div_neg, div_neg]
      exact neg_lt_neg (div_lt_div_of_pos_left h0 (by nlinarith) (by nlinarith))
  exact (summable_pertR hk hk0 hd hd2 y).tsum_lt_tsum (fun j => (key j).le)
    (key (Classical.arbitrary ι)) (summable_pertR hk hk0 hd hd2 x)

/-- If all the distances from `x` to the poles are at least `π/2`, then `1 + S(x) > 0`. -/
theorem neg_one_lt_pertR (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j))
    (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ j, Real.pi / 2 ≤ |x - Real.pi * k j|) : -1 < pertR k d x := by
  have h1 : |pertR k d x| ≤ 4 / Real.pi * ∑' j, d j / (Real.pi * k j) := by
    rw [pertR, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (hs.hasSum.mul_left (4 / Real.pi)) fun j => ?_
    have ha : 0 < Real.pi * k j := Real.pi_pos.trans_le (pi_le_pole hk0 j)
    have hp := Real.pi_pos
    have h2 : Real.pi / 2 * (Real.pi * k j) ≤ |x ^ 2 - (Real.pi * k j) ^ 2| := by
      rw [sq_sub_sq, abs_mul, mul_comm |x + _|, abs_of_nonneg (by linarith : 0 ≤ x + Real.pi * k j)]
      exact mul_le_mul (h j) (by linarith) ha.le (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hd j] : 0 < 2 * d j)]
    refine (div_le_div_of_nonneg_left (by linarith [hd j]) (by positivity) h2).trans (le_of_eq ?_)
    have : (k j : ℝ) ≠ 0 := by exact_mod_cast (hk0 j).ne'
    field_simp
    ring
  have h2 : 0 ≤ ∑' j, d j / (Real.pi * k j) :=
    tsum_nonneg fun j => div_nonneg (hd j).le (by positivity)
  have h3 : 4 / Real.pi < 2 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have h4 := neg_le_of_abs_le h1
  nlinarith

/-! ### The function `(1 + S(z)) sin z` -/

/-- The extension of `(1 + S(z)) sin z` to the poles. -/
def pertN (k : ι → ℕ) (d : ι → ℝ) (z : ℂ) : ℂ :=
  Complex.sin z + I * cexp (-I * z) * (pertF k d z - 1)

theorem pertN_eq [Countable ι] (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) {z : ℂ}
    (hz : ∀ j, z ^ 2 ≠ (Real.pi * k j : ℂ) ^ 2) :
    pertN k d z = (1 + pertS k d z) * Complex.sin z := by
  rw [pertN, pertF_eq hk0 hd hs hz, Complex.sin]
  have h : cexp (-I * z) * cexp (2 * I * z) = cexp (z * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [show -z * I = -I * z by ring, ← h]
  ring

theorem pert_integral_sin_self {m : ℕ} (hm : 0 < m) :
    ∫ t in (0 : ℝ)..2, (Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * (Real.pi * m : ℂ)) =
      I := by
  have h1 := pert_mul_integral_sin m (Real.pi * m)
  have h2 : (Real.pi : ℂ) * m ≠ 0 := by
    have := Real.pi_ne_zero
    exact_mod_cast mul_ne_zero this (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)
  have h3 : ∫ t in (0 : ℝ)..2, ((Real.cos (Real.pi * m * t) : ℂ) * cexp (I * t * (Real.pi * m : ℂ))
      - I * ((Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * (Real.pi * m : ℂ)))) = 2 := by
    have : ∀ t : ℝ, (Real.cos (Real.pi * m * t) : ℂ) * cexp (I * t * (Real.pi * m : ℂ))
        - I * ((Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * (Real.pi * m : ℂ))) = 1 := by
      intro t
      rw [show I * t * (Real.pi * m : ℂ) = (Real.pi * m * t) * I by ring, Complex.exp_mul_I]
      push_cast
      linear_combination Complex.sin_sq_add_cos_sq (Real.pi * m * t : ℂ) -
        Complex.sin (Real.pi * m * t) ^ 2 * I_sq
    rw [intervalIntegral.integral_congr (g := fun _ => 1) fun t _ => this t]
    simp
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul] at h3
  set J := ∫ t in (0 : ℝ)..2, (Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * (Real.pi * m : ℂ))
  have h4 : J = I * ∫ t in (0 : ℝ)..2, (Real.cos (Real.pi * m * t) : ℂ) *
      cexp (I * t * (Real.pi * m : ℂ)) := by
    refine mul_left_cancel₀ h2 ?_
    rw [h1]; ring
  linear_combination 1 / 2 * h4 + I / 2 * h3 + J / 2 * I_sq

theorem pert_exp_two_pole (m : ℕ) : cexp (2 * I * (Real.pi * m : ℂ)) = 1 := by
  rw [show 2 * I * (Real.pi * m : ℂ) = m * (2 * Real.pi * I) by ring]
  exact Complex.exp_nat_mul_two_pi_mul_I m

/-- The value at a pole. -/
theorem pertF_pole (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) (j : ι) :
    pertF k d (Real.pi * k j : ℂ) = 1 - I * ((d j / (Real.pi * k j) : ℝ) : ℂ) := by
  have : Countable ι := hk.countable
  have h := hasSum_pertF hd hs (Real.pi * k j : ℂ)
  have h2 := h.unique (hasSum_single j fun i hi => ?_)
  · rw [pert_integral_sin_self (hk0 j)] at h2
    linear_combination h2
  · rw [pert_integral_sin (k i), pert_exp_two_pole]
    · simp
    · intro h3
      have h4 : (Real.pi * k j : ℝ) ^ 2 = (Real.pi * k i) ^ 2 := by exact_mod_cast h3
      have h5 := (sq_eq_sq₀ (by positivity) (by positivity)).1 h4
      have h6 := mul_left_cancel₀ Real.pi_ne_zero h5
      exact hi (hk (by exact_mod_cast h6.symm))

/-- At a pole the function `(1 + S(z)) sin z` has the nonzero limit `d_j cos(a_j) / a_j`. -/
theorem pertN_pole (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) (j : ι) :
    pertN k d (Real.pi * k j : ℂ) =
      ((d j / (Real.pi * k j) * Real.cos (Real.pi * k j) : ℝ) : ℂ) := by
  have h1 : Complex.sin (Real.pi * k j) = 0 := by
    rw [mul_comm]; exact Complex.sin_nat_mul_pi _
  have h2 : cexp (-I * (Real.pi * k j)) = Complex.cos (Real.pi * k j) := by
    rw [show -I * (Real.pi * k j : ℂ) = -(Real.pi * k j) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, h1]
    ring
  rw [pertN, pertF_pole hk hk0 hd hs, h1, h2]
  push_cast
  linear_combination -(d j / (Real.pi * k j) : ℂ) * Complex.cos (Real.pi * k j) * I_sq

end HalfLine
