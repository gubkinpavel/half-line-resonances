module

public import HalfLine.SingleSum
public import HalfLine.SingleDepth
public import HalfLine.PerturbRealize

/-!
# Proposition 6.2: isolated changes

`single_main` is the theorem `single` of `Challenge.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {k : ℕ → ℕ} {d Y : ℕ → ℝ}

theorem lac_pole_ge (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1)) (n : ℕ) :
    12 * 2 ^ n ≤ Real.pi * k n := by
  have h1 := lac_mul_le hk 0 n
  rw [zero_add] at h1
  have h2 : 2 ^ n * 4 ≤ k n := le_trans (by gcongr) h1
  have h3 : (2 : ℝ) ^ n * 4 ≤ k n := by exact_mod_cast h2
  have h4 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith [Real.pi_gt_three]

theorem tendsto_lac_pole (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1)) :
    Tendsto (fun n => Real.pi * k n) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  have := lac_pole_ge hk0 hk n
  have h4 : (0 : ℝ) < 2 ^ n := by positivity
  linarith

/-- (6.7) implies (6.2). -/
theorem lac_small (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1))
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1) : 2 * ∑' j, d j / (Real.pi * k j) < 1 := by
  have hg : HasSum (fun i : ℕ => 1 / 12 * (1 / 2 : ℝ) ^ i) (1 / 12 * 2) :=
    hasSum_geometric_two.mul_left _
  have h : ‖∑' j, d j / (Real.pi * k j)‖ ≤ 1 / 12 * 2 := by
    refine tsum_of_norm_bounded hg fun j => ?_
    have h1 := lac_pole_ge hk0 hk j
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have h3 : 0 < Real.pi * k j := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (hd j).1.le h3.le)]
    calc d j / (Real.pi * k j) ≤ 1 / (12 * 2 ^ j) := by
          gcongr
          exact (hd j).2
      _ = _ := by rw [one_div_pow]; field_simp
  have := (le_abs_self _).trans h
  linarith

theorem lac_injective (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1)) :
    Function.Injective k ∧ ∀ n, 0 < k n := by
  have hpos : ∀ n, 0 < k n := fun n => by
    have := lac_mul_le hk 0 n
    rw [zero_add] at this
    exact (by positivity : 0 < 2 ^ n * k 0).trans_le this
  exact ⟨(strictMono_nat_of_lt_succ fun n => by have := hk n; have := hpos n; omega).injective,
    hpos⟩

/-- The number of the preceding poles is `O(log a_n)`. -/
theorem lac_index_le (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1)) (n : ℕ) :
    (n + 1 : ℝ) ≤ 2 * Real.log (Real.pi * k n) := by
  have h1 := lac_pole_ge hk0 hk n
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : Real.log (2 ^ (n + 1)) ≤ Real.log (Real.pi * k n) :=
    Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
  rw [Real.log_pow] at h3
  push_cast at h3
  nlinarith [Real.log_two_gt_d9]

/-- The relative error in (6.10). -/
def lacErr (k : ℕ → ℕ) (d Y : ℕ → ℝ) (n : ℕ) : ℝ :=
  8 / Y n + 24 * ((n + 1) * Y n / (Real.pi * k n * d n))

variable (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1)) (hd : ∀ n, 0 < d n ∧ d n ≤ 1)
  (hgrow : Tendsto (fun n => Real.pi * k n * d n / Real.log (Real.pi * k n) ^ 2) atTop atTop)
  (hY : ∀ n, 1 / 2 < Y n ∧ Real.exp (2 * Y n) / Y n = 2 * (Real.pi * k n) / d n)

include hk0 hk hd hgrow hY

theorem tendsto_lac_aux :
    Tendsto (fun n => (n + 1) * Y n / (Real.pi * k n * d n)) atTop (𝓝 0) := by
  have ha := tendsto_lac_pole hk0 hk
  have ha0 : ∀ n, 0 < Real.pi * k n := fun n =>
    lt_of_lt_of_le (by positivity) (lac_pole_ge hk0 hk n)
  have h1 := (hgrow.inv_tendsto_atTop).const_mul 4
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h1
  · have := (hY n).1
    have := (hd n).1
    have := ha0 n
    positivity
  · filter_upwards [depth_le_log ha0 ha hd hgrow hY] with n hn
    have h2 := lac_index_le hk0 hk n
    have h3 := (hY n).1
    have h4 : 0 < Real.pi * k n * d n := mul_pos (ha0 n) (hd n).1
    simp only [Pi.inv_apply, inv_div]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ h4.le
    calc (n + 1) * Y n ≤ 2 * Real.log (Real.pi * k n) * (2 * Real.log (Real.pi * k n)) :=
          mul_le_mul h2 hn (by linarith) (by linarith)
      _ = _ := by ring

theorem tendsto_lacErr : Tendsto (lacErr k d Y) atTop (𝓝 0) := by
  have ha0 : ∀ n, 0 < Real.pi * k n := fun n =>
    lt_of_lt_of_le (by positivity) (lac_pole_ge hk0 hk n)
  have h1 := (tendsto_depth ha0 (tendsto_lac_pole hk0 hk) hd hY).const_div_atTop 8
  have h2 := (tendsto_lac_aux hk0 hk hd hgrow hY).const_mul 24
  have h3 := h1.add h2
  rw [mul_zero, add_zero] at h3
  exact h3

/-- (6.10). -/
theorem lac_asymp : ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    ‖pertS k d (pertB (k n) (Y n) + ζ) - I * (2 * Real.exp (-2 * Y n) : ℝ)‖ ≤
      lacErr k d Y n * (2 * Real.exp (-2 * Y n)) := by
  have ha0 : ∀ n, 0 < Real.pi * k n := fun n =>
    lt_of_lt_of_le (by positivity) (lac_pole_ge hk0 hk n)
  have hYt := tendsto_depth ha0 (tendsto_lac_pole hk0 hk) hd hY
  filter_upwards [hYt.eventually_ge_atTop 2, (tendsto_lac_aux hk0 hk hd hgrow hY).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h1 h2 ζ hζ
  have hd0 := (hd n).1
  have hY0 : 0 < Y n := by linarith
  have ha := ha0 n
  -- `Y/a ≤ (n+1) Y / (a d)`
  have h3 : Y n / (Real.pi * k n) ≤ (n + 1) * Y n / (Real.pi * k n * d n) := by
    rw [div_le_div_iff₀ ha (by positivity)]
    have : (0 : ℝ) ≤ n := by positivity
    have h4 : d n ≤ n + 1 := by linarith [(hd n).2]
    calc Y n * (Real.pi * k n * d n) = d n * Y n * (Real.pi * k n) := by ring
      _ ≤ _ := by gcongr
  have h4 : 2 * Y n ≤ Real.pi * k n := by
    have := h3.trans h2
    rw [div_le_div_iff₀ ha two_pos] at this
    linarith
  have h5 : 2 * Real.exp (-2 * Y n) = d n / (Real.pi * k n * Y n) := by
    have h6 := (hY n).2
    rw [div_eq_div_iff hY0.ne' hd0.ne'] at h6
    rw [neg_mul, Real.exp_neg, eq_div_iff (by positivity)]
    field_simp
    linarith
  have h7 := norm_main_term_le h1 h4 hd0 hζ
  have h8 := norm_pertS_sub_term_le hk0 hk hd n (Y n) hζ
  rw [h5]
  have h9 : 16 * (n + 1) / (Real.pi * k n) ^ 2 =
      16 * ((n + 1) * Y n / (Real.pi * k n * d n)) * (d n / (Real.pi * k n * Y n)) := by
    field_simp
  rw [h9] at h8
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h8 h7).trans ?_)
  rw [← add_mul, lacErr]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_div_assoc 8 (Y n)]
  linarith

omit hk0 hk hd hgrow hY

/-- **Proposition 6.2**, isolated changes. The sequences are numbered from zero. -/
theorem single_main (k : ℕ → ℕ) (d Y : ℕ → ℝ) (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1))
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1) (hd2 : Summable fun n => d n ^ 2)
    (hgrow : Tendsto (fun n => Real.pi * k n * d n / Real.log (Real.pi * k n) ^ 2) atTop atTop)
    (hY : ∀ n, 1 / 2 < Y n ∧ Real.exp (2 * Y n) / Y n = 2 * (Real.pi * k n) / d n) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ IsPerturbation q k d ∧
      Tendsto (fun n => Y n - (1 / 2 * Real.log (Real.pi * k n / d n) +
        1 / 2 * Real.log (Real.log (Real.pi * k n / d n)))) atTop (𝓝 0) ∧
      ∃ z : ℕ → ℂ, (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧
        Tendsto (fun n => z n - (Real.pi * k n - Real.pi / 4 - I * Y n)) atTop (𝓝 0) := by
  have ha0 : ∀ n, 0 < Real.pi * k n := fun n =>
    lt_of_lt_of_le (by positivity) (lac_pole_ge hk0 hk n)
  have ha := tendsto_lac_pole hk0 hk
  obtain ⟨hinj, hpos⟩ := lac_injective hk0 hk
  obtain ⟨q, hq, hE, hℓ, hF⟩ := pert_exists hinj hpos (fun n => (hd n).1) hd2
    (lac_small hk0 hk hd)
  have hp := pert_isPerturbation hinj hpos (fun n => (hd n).1) hd2 hF
  exact ⟨q, hq, hE, hℓ, hp, depth_asymp ha0 ha hd hY,
    pert_resonances hq hp k (tendsto_depth ha0 ha hd hY) (tendsto_lacErr hk0 hk hd hgrow hY)
      (lac_asymp hk0 hk hd hgrow hY)⟩

end HalfLine
