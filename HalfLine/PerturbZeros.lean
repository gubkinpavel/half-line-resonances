module

public import HalfLine.PerturbSum

/-!
# The zeros of `1 + S`

In each interval `(a_j - π/2, a_j)` there is exactly one zero `α_j` of `1 + S`, there are no other
positive zeros off the poles, and `1 + S > 0` on the imaginary axis. The equation `1 + S(α_j) = 0`
is (6.4).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ComplexConjugate

namespace HalfLine

variable {ι : Type} {k : ι → ℕ} {d : ι → ℝ}

/-- There are no points of `πℤ` in `(πm - π/2, πm)`. -/
theorem ne_int_mul_pi {m : ℕ} {x : ℝ} (h1 : Real.pi * m - Real.pi / 2 < x) (h2 : x < Real.pi * m)
    (n : ℤ) : x ≠ Real.pi * n := by
  rintro rfl
  have h3 : (n : ℝ) < m := lt_of_mul_lt_mul_left h2 Real.pi_pos.le
  have h4 : n + 1 ≤ (m : ℤ) := by
    have : n < (m : ℤ) := by exact_mod_cast h3
    omega
  have h5 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h4
  nlinarith [Real.pi_pos]

theorem pertN_ofReal [Countable ι] (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ j, x ≠ Real.pi * k j) :
    pertN k d x = (((1 + pertR k d x) * Real.sin x : ℝ) : ℂ) := by
  rw [pertN_eq hk0 hd hs, pertS_ofReal]
  · push_cast; rfl
  · intro j hj
    have h4 : x ^ 2 = (Real.pi * k j) ^ 2 := by exact_mod_cast hj
    exact h j ((sq_eq_sq₀ hx (by positivity)).1 h4)

theorem continuous_pertN (hd : ∀ j, 0 < d j) (hs : Summable fun j => d j / (Real.pi * k j)) :
    Continuous (pertN k d) := by
  have := (differentiable_pertF hd hs).continuous
  unfold pertN
  fun_prop

/-- Existence of `α_j`. -/
theorem exists_pertR_zero (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j))
    (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) (j : ι) :
    ∃ α : ℝ, Real.pi * k j - Real.pi / 2 < α ∧ α < Real.pi * k j ∧ 1 + pertR k d α = 0 := by
  have : Countable ι := hk.countable
  have hp := Real.pi_pos
  have ha := pi_le_pole hk0 j
  set a := Real.pi * k j with ha'
  set x₀ := a - Real.pi / 2 with hx₀
  have hdist : ∀ i, Real.pi / 2 ≤ |x₀ - Real.pi * k i| := by
    intro i
    rcases le_or_gt (k j) (k i) with h | h
    · have h1 : (k j : ℝ) ≤ k i := by exact_mod_cast h
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · have h1 : (k i : ℝ) + 1 ≤ k j := by exact_mod_cast h
      refine le_trans ?_ (le_abs_self _)
      nlinarith
  have hne₀ : ∀ i, x₀ ≠ Real.pi * k i := fun i hi => by
    have := hdist i
    rw [hi, sub_self, abs_zero] at this
    linarith
  have h1 := neg_one_lt_pertR hk0 hd hs hsmall (by linarith : 0 ≤ x₀) hdist
  have hcos : Real.cos a ^ 2 = 1 := by
    have h2 : Real.sin a = 0 := by rw [ha', mul_comm]; exact Real.sin_nat_mul_pi _
    have := Real.sin_sq_add_cos_sq a
    rw [h2] at this
    linarith
  have hf : ContinuousOn (fun x : ℝ => (pertN k d x).re * Real.cos a) (Icc x₀ a) := by
    have := continuous_pertN hd hs
    exact Continuous.continuousOn (by fun_prop)
  obtain ⟨α, hα, hα0⟩ := intermediate_value_Ioo (by linarith : x₀ ≤ a) hf
    (show (0 : ℝ) ∈ Ioo _ _ by
      constructor
      · rw [pertN_ofReal hk0 hd hs (by linarith) hne₀, ofReal_re, hx₀,
          Real.sin_sub_pi_div_two, ← hx₀]
        nlinarith
      · have h3 := pertN_pole hk hk0 hd hs j
        rw [← ofReal_natCast, ← ofReal_mul] at h3
        rw [h3, ofReal_re, mul_assoc, ← sq, hcos, mul_one]
        exact div_pos (hd j) (by linarith))
  refine ⟨α, hα.1, hα.2, ?_⟩
  have hint := ne_int_mul_pi hα.1 hα.2
  have hα1 : 0 ≤ α := by linarith [hα.1]
  simp only at hα0
  rw [pertN_ofReal hk0 hd hs hα1 fun i => by exact_mod_cast hint (k i), ofReal_re] at hα0
  rcases mul_eq_zero.1 hα0 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
      exact absurd (by rw [mul_comm]; exact hn.symm) (hint n)
  · rw [h] at hcos
    norm_num at hcos

/-- The positive zeros of `1 + S` off the poles are the points `α_j`. -/
theorem pertR_zero_unique [Nonempty ι] (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j)
    (hd : ∀ j, 0 < d j) (hd2 : Summable fun j => d j ^ 2) {α : ι → ℝ}
    (hα : ∀ j, Real.pi * k j - Real.pi / 2 < α j ∧ α j < Real.pi * k j ∧ 1 + pertR k d (α j) = 0)
    {x : ℝ} (hx : 0 ≤ x) (hxk : ∀ j, x ≠ Real.pi * k j) (h0 : 1 + pertR k d x = 0) :
    ∃ j, α j = x := by
  classical
  have hex : ∃ n : ℕ, ∃ j, k j = n ∧ x < Real.pi * k j := by
    by_contra! h
    have : 0 ≤ pertR k d x := by
      refine tsum_nonneg fun j => div_nonneg (by linarith [hd j]) ?_
      have := h _ j rfl
      have h2 : 0 ≤ Real.pi * k j := by positivity
      nlinarith
    linarith
  obtain ⟨j, hj, hxj⟩ := Nat.find_spec hex
  have hmin : ∀ i, x < Real.pi * k i → k j ≤ k i := fun i hi => by
    rw [hj]; exact Nat.find_min' hex ⟨i, rfl, hi⟩
  have hαpos : 0 ≤ α j := by
    linarith [(hα j).1, pi_le_pole hk0 j, Real.pi_pos]
  have h1 : ∀ i, α j < Real.pi * k i → k j ≤ k i := fun i hi => by
    by_contra! h
    have h2 : (k i : ℝ) + 1 ≤ k j := by exact_mod_cast h
    nlinarith [(hα j).1, Real.pi_pos]
  refine ⟨j, ?_⟩
  rcases lt_trichotomy (α j) x with h | h | h
  · refine absurd (pertR_lt hk hk0 hd hd2 hαpos h fun i => ?_) (by linarith [(hα j).2.2])
    rcases lt_trichotomy (Real.pi * k i) (α j) with h2 | h2 | h2
    · exact Or.inl h2
    · exact absurd h2.symm (by exact_mod_cast ne_int_mul_pi (hα j).1 (hα j).2.1 (k i))
    · have h3 : (k j : ℝ) ≤ k i := by exact_mod_cast h1 i h2
      exact Or.inr (hxj.trans_le (by gcongr))
  · exact h
  · refine absurd (pertR_lt hk hk0 hd hd2 hx h fun i => ?_) (by linarith [(hα j).2.2])
    rcases lt_trichotomy (Real.pi * k i) x with h2 | h2 | h2
    · exact Or.inl h2
    · exact absurd h2.symm (hxk i)
    · have h3 : (k j : ℝ) ≤ k i := by exact_mod_cast hmin i h2
      exact Or.inr ((hα j).2.1.trans_le (by gcongr))

/-- (6.4): `a_j² - α_j² = 2 d_j / (1 + r_j)`. -/
theorem pert_shift (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hd2 : Summable fun j => d j ^ 2) (j : ι) {α : ℝ} (h1 : 0 ≤ α) (h2 : α < Real.pi * k j)
    (h : 1 + pertR k d α = 0) :
    (Real.pi * k j) ^ 2 - α ^ 2 = 2 * d j /
      (1 + ∑' i : {i // i ≠ j}, 2 * d i / (α ^ 2 - (Real.pi * k i) ^ 2)) := by
  have h3 := (summable_pertR hk hk0 hd hd2 α).tsum_subtype_add_tsum_subtype_compl {j}
  rw [tsum_singleton j (f := fun j => 2 * d j / (α ^ 2 - (Real.pi * k j) ^ 2))] at h3
  change _ + (∑' i : {i // i ≠ j}, 2 * d i / (α ^ 2 - (Real.pi * k i) ^ 2)) = pertR k d α at h3
  have h4 : 0 < (Real.pi * k j) ^ 2 - α ^ 2 := by nlinarith
  have h5 : 1 + ∑' i : {i // i ≠ j}, 2 * d i / (α ^ 2 - (Real.pi * k i) ^ 2) =
      2 * d j / ((Real.pi * k j) ^ 2 - α ^ 2) := by
    rw [← neg_sub, div_neg] at h3
    linarith
  rw [h5, div_div_cancel₀ (by linarith [hd j])]

/-- `|S(z)| ≤ 2 ∑ d_j / a_j` on the imaginary axis. -/
theorem norm_pertS_le (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) {z : ℂ} {E : ℝ} (hE : E ≤ 0)
    (hz : z ^ 2 = E) : ‖pertS k d z‖ ≤ 2 * ∑' j, d j / (Real.pi * k j) := by
  rw [pertS]
  refine tsum_of_norm_bounded (hs.hasSum.mul_left 2) fun j => ?_
  have ha := pi_le_pole hk0 j
  have h3 := Real.pi_gt_three
  have h2 : Real.pi * k j ≤ (Real.pi * k j) ^ 2 - E := by nlinarith
  rw [hz, show 2 * (d j : ℂ) / (E - (Real.pi * k j : ℂ) ^ 2) =
    ((2 * d j / (E - (Real.pi * k j) ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_sub_comm, abs_of_pos (by linarith [hd j] : 0 < 2 * d j),
    abs_of_pos (by linarith : 0 < (Real.pi * k j) ^ 2 - E), ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by linarith [hd j]) (by linarith) h2

/-- `1 + S(z) ≠ 0` on the imaginary axis. -/
theorem one_add_pertS_ne_zero (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j))
    (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) {z : ℂ} {E : ℝ} (hE : E ≤ 0)
    (hz : z ^ 2 = E) : 1 + pertS k d z ≠ 0 := by
  have h1 := norm_pertS_le hk0 hd hs hE hz
  intro h
  rw [show pertS k d z = -1 by linear_combination h, norm_neg, norm_one] at h1
  linarith

end HalfLine
