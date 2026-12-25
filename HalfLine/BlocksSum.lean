module

public import HalfLine.BlocksCentres
public import HalfLine.BlocksRiemann
public import HalfLine.SingleSum

/-!
# The sum `S` near a group of poles

Estimate (6.15) of Section 6.3 with an explicit error: near `b_n = A_n - π/4 - iY` the sum `S` is
`i c_* / (n A_n √M_n)` up to a small relative error. The group with the number `n` gives a Riemann
sum, the other groups are estimated by absolute values.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The sum over the group `n`, normalized: `ξ = z - A`, the poles are `A + π (j - M)`. -/
theorem norm_group_le {M : ℕ} (hM : 0 < M) {A : ℝ} (hA : 5 * M ≤ A) {η : ℂ}
    (hη : η.im ≤ -(1 / 4)) (hη1 : ‖η‖ ≤ 1) :
    ‖∑ j ∈ Finset.range (2 * M + 1), 2 * (A : ℂ) / ((A + M * η) ^ 2 -
      ((A + Real.pi * (j - M) : ℝ) : ℂ) ^ 2) - I * cStar‖ ≤
      32 * ‖η + I / 2‖ + 132 / M + 60 * M / A := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hA0 : 0 < A := by linarith
  have hterm : ∀ j ∈ Finset.range (2 * M + 1), ‖2 * (A : ℂ) / ((A + M * η) ^ 2 -
      ((A + Real.pi * (j - M) : ℝ) : ℂ) ^ 2) -
      (M * η - Real.pi * ((j : ℝ) - M : ℝ))⁻¹‖ ≤ 20 / A := by
    intro j hj
    have hj1 : (j : ℝ) ≤ 2 * M := by
      have := Finset.mem_range.1 hj
      exact_mod_cast (by omega : j ≤ 2 * M)
    set s : ℝ := (j : ℝ) - M with hs
    have hs1 : |s| ≤ M := abs_le.2 ⟨by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)], by linarith⟩
    set v : ℂ := M * η + Real.pi * (s : ℝ) with hv
    have hv1 : ‖v‖ ≤ 5 * M := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
      nlinarith [Real.pi_lt_four, Real.pi_pos, abs_nonneg s]
    have hv2 : A ≤ ‖2 * A + v‖ := by
      have h1 := norm_sub_norm_le (2 * A : ℂ) (-v)
      rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg hA0.le] at h1
      linarith
    have hw : (M : ℝ) / 4 ≤ ‖M * η - Real.pi * (s : ℝ)‖ := by
      have h1 := abs_im_le_norm (M * η - Real.pi * (s : ℝ))
      have h2 : (M * η - Real.pi * (s : ℝ)).im = M * η.im := by simp
      rw [h2, abs_of_nonpos (by nlinarith)] at h1
      nlinarith
    have hv0 : 2 * A + v ≠ 0 := norm_pos_iff.1 (by linarith)
    have hw0 : M * η - Real.pi * (s : ℝ) ≠ 0 := norm_pos_iff.1 (by linarith)
    have e1 : (A + M * η) ^ 2 - ((A + Real.pi * s : ℝ) : ℂ) ^ 2 =
        (M * η - Real.pi * (s : ℝ)) * (2 * A + v) := by
      rw [hv]; push_cast; ring
    have e2 : 2 * (A : ℂ) / ((M * η - Real.pi * (s : ℝ)) * (2 * A + v)) -
        (M * η - Real.pi * (s : ℝ))⁻¹ = -v / ((M * η - Real.pi * (s : ℝ)) * (2 * A + v)) := by
      field_simp
      ring
    rw [e1, e2, norm_div, norm_neg, norm_mul]
    calc _ ≤ 5 * M / (M / 4 * A) := by gcongr
      _ = _ := by field_simp; ring
  have h1 := norm_riemann_le hM hη
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ j ∈ Finset.range (2 * M + 1), (M * η - Real.pi * ((j : ℝ) - M : ℝ))⁻¹) _).trans ?_
  rw [← Finset.sum_sub_distrib]
  have h2 := norm_sum_le_of_le _ hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at h2
  have h3 : (2 * (M : ℝ) + 1) * (20 / A) ≤ 60 * M / A := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hA0]
    linarith
  linarith

variable {N : ℕ → ℕ}

/-- The sum over the group `m`. -/
def blG (N : ℕ → ℕ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑ j : Fin (2 * blM N m + 1), 2 * (blD N ⟨m, j⟩ : ℂ) /
    (z ^ 2 - (Real.pi * blK N ⟨m, j⟩ : ℂ) ^ 2)

namespace IsCentres

variable (h : IsCentres N)

include h

theorem eight_le (n : ℕ) : 8 ≤ Real.pi * N n := by
  linarith [h.T_le n, h.two_le n]

theorem three_M_ge (n : ℕ) : (2 * (blM N n : ℝ) + 1) ≤ 3 * blT N n := by
  linarith [h.M_le n, h.two_le n]

/-- The groups `m < n`. -/
theorem norm_blG_below {m n : ℕ} (hmn : m < n) {z : ℂ} (hz : |z.re - Real.pi * N n| ≤ 2) :
    ‖blG N z m‖ ≤ 48 * blT N n / (Real.pi * N n) ^ 2 := by
  have hg := h.growth_pow m (n - m)
  rw [Nat.add_sub_cancel' hmn.le] at hg
  have h4 : 4 ≤ 4 ^ (n - m) := by
    calc 4 = 4 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : 4 * N m ≤ N n := le_trans (by gcongr) hg
  have hterm : ∀ j ∈ Finset.univ, ‖2 * (blD N ⟨m, j⟩ : ℂ) /
      (z ^ 2 - (Real.pi * blK N ⟨m, j⟩ : ℂ) ^ 2)‖ ≤ 16 / (Real.pi * N n) ^ 2 := by
    intro j _
    have h1 := (h.blK_bounds ⟨m, j⟩).2
    have h2 : 2 * blK N ⟨m, j⟩ ≤ N n := by simp only at h1; omega
    have h3 : (2 * blK N ⟨m, j⟩ : ℝ) ≤ N n := by exact_mod_cast h2
    have := norm_term_below (b := Real.pi * blK N ⟨m, j⟩) (h.eight_le n) (by positivity)
      (by nlinarith [Real.pi_pos]) (h.blD_pos ⟨m, j⟩) (h.blD_le_one ⟨m, j⟩) hz
    simpa using this
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h5 : blT N m ≤ blT N n := by
    refine Real.log_le_log (h.A_pos m) ?_
    have : (N m : ℝ) ≤ N n := by exact_mod_cast (by omega : N m ≤ N n)
    exact mul_le_mul_of_nonneg_left this Real.pi_pos.le
  have h6 := h.three_M_ge m
  calc (2 * (blM N m : ℝ) + 1) * (16 / (Real.pi * N n) ^ 2)
      ≤ 3 * blT N n * (16 / (Real.pi * N n) ^ 2) := by gcongr; linarith
    _ = _ := by ring

/-- The groups `m > n`. -/
theorem norm_blG_above (n i : ℕ) {z : ℂ} (hz : |z.re - Real.pi * N n| ≤ 2) :
    ‖blG N z (i + (n + 1))‖ ≤ 24 * blT N n / (Real.pi * N n) ^ 2 * (1 / 2) ^ i := by
  set m := i + (n + 1) with hm
  have hg := h.growth_pow n (i + 1)
  rw [show n + (i + 1) = m by omega] at hg
  have hgR : (4 : ℝ) ^ (i + 1) * (Real.pi * N n) ≤ Real.pi * N m := by
    have h1 : (4 : ℝ) ^ (i + 1) * N n ≤ N m := by exact_mod_cast hg
    calc _ = Real.pi * (4 ^ (i + 1) * N n) := by ring
      _ ≤ _ := by gcongr
  have hA := h.A_pos n
  have hAm := h.A_pos m
  have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
  have hN : 4 * (Real.pi * N n) ≤ Real.pi * N m := by
    refine le_trans ?_ hgR
    rw [pow_succ]; nlinarith
  have hterm : ∀ j ∈ Finset.univ, ‖2 * (blD N ⟨m, j⟩ : ℂ) /
      (z ^ 2 - (Real.pi * blK N ⟨m, j⟩ : ℂ) ^ 2)‖ ≤ 16 / (Real.pi * N m) ^ 2 := by
    intro j _
    have h1 : (7 * N m : ℝ) ≤ 8 * blK N ⟨m, j⟩ := by exact_mod_cast (h.blK_bounds ⟨m, j⟩).1
    have h2 : 7 / 8 * (Real.pi * N m) ≤ Real.pi * blK N ⟨m, j⟩ := by nlinarith [Real.pi_pos]
    have := norm_term_above (b := Real.pi * blK N ⟨m, j⟩) (h.eight_le n) (by linarith)
      (h.blD_pos ⟨m, j⟩) (h.blD_le_one ⟨m, j⟩) hz
    push_cast at this
    refine this.trans ?_
    calc 8 / (Real.pi * blK N ⟨m, j⟩) ^ 2 ≤ 8 / (7 / 8 * (Real.pi * N m)) ^ 2 := by gcongr
      _ = 512 / 49 / (Real.pi * N m) ^ 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr; norm_num
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h6 := h.three_M_ge m
  -- `log A / A` decreases
  have h7 : blT N m / (Real.pi * N m) ≤ blT N n / (Real.pi * N n) := by
    have he : Real.exp 1 ≤ Real.pi * N n := by
      linarith [h.eight_le n, Real.exp_one_lt_d9]
    exact Real.log_div_self_antitoneOn he (he.trans (by linarith)) (by linarith)
  have h8 : 0 < blT N n := by linarith [h.two_le n]
  calc (2 * (blM N m : ℝ) + 1) * (16 / (Real.pi * N m) ^ 2)
      ≤ 3 * blT N m * (16 / (Real.pi * N m) ^ 2) := by gcongr
    _ = 48 * (blT N m / (Real.pi * N m)) * (1 / (Real.pi * N m)) := by field_simp; ring
    _ ≤ 48 * (blT N n / (Real.pi * N n)) * (1 / (4 ^ (i + 1) * (Real.pi * N n))) := by gcongr
    _ = 12 * blT N n / (Real.pi * N n) ^ 2 * (1 / 4) ^ i := by
      rw [pow_succ, one_div_pow]; field_simp; ring
    _ ≤ _ := by gcongr <;> norm_num

end IsCentres

end HalfLine
