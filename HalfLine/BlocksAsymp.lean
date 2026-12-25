module

public import HalfLine.BlocksSum

/-!
# The asymptotics of `S` near a group of poles

The depth (6.14) and the asymptotics (6.15): with `Y_n = ½ log (2 n A_n √M_n / c_*)` the sum `S` is
`2i e^{-2Y_n} (1 + o(1))` near `A_n - π/4 - iY_n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The series (6.3) converges absolutely for every complex `z`. -/
theorem summable_pertS {ι : Type} {k : ι → ℕ} {d : ι → ℝ} (hk : Function.Injective k)
    (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j) (hd2 : Summable fun j => d j ^ 2) (z : ℂ) :
    Summable fun j => 2 * (d j : ℂ) / (z ^ 2 - (Real.pi * k j : ℂ) ^ 2) := by
  refine Summable.of_norm_bounded_eventually ((pert_summable hk hd hd2).mul_left 4) ?_
  have h1 : Tendsto (fun j => (k j : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ hk.tendsto_cofinite)
  filter_upwards [h1.eventually_ge_atTop ‖z‖] with j hj
  have ha := pi_le_pole hk0 j
  have h3 := Real.pi_gt_three
  have h4 : 3 * ‖z‖ ≤ Real.pi * k j := by nlinarith [norm_nonneg z]
  have h5 : Real.pi * k j / 2 ≤ ‖z ^ 2 - (Real.pi * k j : ℂ) ^ 2‖ := by
    have h6 := norm_sub_norm_le ((Real.pi * k j : ℂ) ^ 2) (z ^ 2)
    rw [norm_sub_rev, norm_pow, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le] at h6
    nlinarith [norm_nonneg z]
  have h6 : 0 < Real.pi * k j / 2 := by linarith
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (hd j).le]
  refine (div_le_div_of_nonneg_left (by linarith [hd j]) h6 h5).trans (le_of_eq ?_)
  field_simp
  ring

variable {N : ℕ → ℕ}

/-- The depth (6.14). -/
def blY (N : ℕ → ℕ) (n : ℕ) : ℝ :=
  1 / 2 * Real.log (2 * ((n : ℝ) + 1) * (Real.pi * N n) * √(blM N n) / cStar)

/-- The error in (6.15), before the division by `c_*`. -/
def blErr (N : ℕ → ℕ) (n : ℕ) : ℝ :=
  32 * (|blY N n / blM N n - 1 / 2| + 2 / blM N n) + 132 / blM N n +
    60 * blM N n / (Real.pi * N n) +
    48 * ((n : ℝ) + 1) ^ 2 * √(blM N n) * blT N n / (Real.pi * N n)

namespace IsCentres

variable (h : IsCentres N)

include h

/-- The groups with the numbers `m ≠ n`. -/
theorem norm_pertS_sub_blG_le (n : ℕ) {z : ℂ} (hz : |z.re - Real.pi * N n| ≤ 2) :
    ‖pertS (blK N) (blD N) z - blG N z n‖ ≤
      48 * ((n : ℝ) + 1) * blT N n / (Real.pi * N n) ^ 2 := by
  have hs := summable_pertS h.blK_injective h.blK_pos h.blD_pos h.summable_blD_sq z
  have h1 : pertS (blK N) (blD N) z = ∑' m, blG N z m := by
    rw [pertS, hs.tsum_sigma]
    exact tsum_congr fun m => tsum_fintype _
  have hs2 : Summable (blG N z) := hs.sigma.congr fun m => tsum_fintype _
  have h2 := hs2.sum_add_tsum_nat_add (n + 1)
  rw [Finset.sum_range_succ] at h2
  rw [h1, ← h2, show ∑ m ∈ Finset.range n, blG N z m + blG N z n +
    ∑' i, blG N z (i + (n + 1)) - blG N z n =
    ∑ m ∈ Finset.range n, blG N z m + ∑' i, blG N z (i + (n + 1)) by ring]
  have h3 := norm_sum_le_of_le (Finset.range n) fun m hm =>
    h.norm_blG_below (Finset.mem_range.1 hm) hz
  have hg : HasSum (fun i : ℕ => 24 * blT N n / (Real.pi * N n) ^ 2 * (1 / 2 : ℝ) ^ i)
      (24 * blT N n / (Real.pi * N n) ^ 2 * 2) := hasSum_geometric_two.mul_left _
  have h4 := tsum_of_norm_bounded hg fun i => h.norm_blG_above n i hz
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans (le_of_eq ?_))
  ring

theorem exp_blY (n : ℕ) :
    2 * Real.exp (-2 * blY N n) =
      cStar / (((n : ℝ) + 1) * (Real.pi * N n) * √(blM N n)) := by
  have hA := h.A_pos n
  have hM : (0 : ℝ) < blM N n := by exact_mod_cast h.one_le_M n
  have hc := cStar_pos
  have h1 : 0 < 2 * ((n : ℝ) + 1) * (Real.pi * N n) * √(blM N n) / cStar := by positivity
  rw [blY, show -2 * (1 / 2 * Real.log (2 * ((n : ℝ) + 1) * (Real.pi * N n) * √(blM N n) /
    cStar)) = -Real.log (2 * ((n : ℝ) + 1) * (Real.pi * N n) * √(blM N n) / cStar) by ring,
    Real.exp_neg, Real.exp_log h1]
  field_simp

/-- (6.15) for a fixed `n`. -/
theorem norm_pertS_blocks_le (n : ℕ) (hY : |blY N n / blM N n - 1 / 2| ≤ 1 / 8)
    (hM8 : 16 ≤ blM N n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖pertS (blK N) (blD N) (pertB (N n) (blY N n) + ζ) - I * (2 * Real.exp (-2 * blY N n) : ℝ)‖ ≤
      blErr N n / cStar * (2 * Real.exp (-2 * blY N n)) := by
  have hA := h.A_pos n
  have hM : (16 : ℝ) ≤ blM N n := by exact_mod_cast hM8
  have hM0 : (0 : ℝ) < blM N n := by linarith
  have hMc : (blM N n : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc := cStar_pos
  set M := blM N n with hMdef
  set A := Real.pi * N n with hAdef
  set Y := blY N n with hYdef
  set η : ℂ := (-(Real.pi / 4) - I * Y + ζ) / M with hη
  have hz : pertB (N n) Y + ζ = A + M * η := by
    rw [hη, mul_div_cancel₀ _ hMc, pertB, hAdef]; push_cast; ring
  have hη2 : ‖η + I / 2‖ ≤ |Y / M - 1 / 2| + 2 / M := by
    have e : η + I / 2 = -I * ((Y / M - 1 / 2 : ℝ) : ℂ) + (ζ - ((Real.pi / 4 : ℝ) : ℂ)) / M := by
      rw [hη]; push_cast; field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]) ?_)
    rw [norm_div, Complex.norm_natCast]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Real.pi_lt_four]
  have hsmall : 2 / (M : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hM0]; linarith
  have hη3 : ‖η + I / 2‖ ≤ 1 / 4 := by linarith
  have hηim : η.im ≤ -(1 / 4) := by
    have h1 := (le_abs_self _).trans ((abs_im_le_norm (η + I / 2)).trans hη3)
    have h2 : (η + I / 2).im = η.im + 1 / 2 := by simp
    linarith
  have hη1 : ‖η‖ ≤ 1 := by
    have h1 := norm_sub_le (η + I / 2) (I / 2)
    rw [add_sub_cancel_right] at h1
    have h2 : ‖I / 2‖ = 1 / 2 := by simp
    linarith
  have h1 := norm_group_le (by omega : 0 < M) (A := A)
    (by linarith [h.M_le n, h.T_le n, h.two_le n]) hηim hη1
  have h2 := h.norm_pertS_sub_blG_le n (pertB_re_near (N n) Y hζ)
  set c := 1 / (((n : ℝ) + 1) * A * √M) with hcdef
  have hs0 : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  have hc0 : 0 < c := by positivity
  have h3 : blG N (pertB (N n) Y + ζ) n = (c : ℂ) * ∑ j ∈ Finset.range (2 * M + 1),
      2 * (A : ℂ) / ((A + M * η) ^ 2 - ((A + Real.pi * (j - M) : ℝ) : ℂ) ^ 2) := by
    rw [hz, blG, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => (c : ℂ) *
      (2 * (A : ℂ) / ((A + M * η) ^ 2 - ((A + Real.pi * (j - M) : ℝ) : ℂ) ^ 2)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : (Real.pi * blK N ⟨n, j⟩ : ℂ) = ((A + Real.pi * (j - M) : ℝ) : ℂ) := by
      rw [← ofReal_natCast (blK N ⟨n, j⟩), ← ofReal_mul, h.blK_cast ⟨n, j⟩]
      congr 1
      rw [hAdef]; ring
    have h5 : (blD N ⟨n, j⟩ : ℂ) = (c : ℂ) * A := by
      rw [← ofReal_mul]
      congr 1
      rw [hcdef]
      change 1 / (((n : ℝ) + 1) * √(M : ℝ)) = _
      field_simp
    rw [h4, h5]
    ring
  have hexp : 2 * Real.exp (-2 * Y) = cStar / (((n : ℝ) + 1) * A * √(M : ℝ)) := h.exp_blY n
  have h6 : I * (2 * Real.exp (-2 * Y) : ℝ) = (c : ℂ) * (I * cStar) := by
    rw [hexp, hcdef]; push_cast; ring
  have h7 : ‖blG N (pertB (N n) Y + ζ) n - I * (2 * Real.exp (-2 * Y) : ℝ)‖ ≤
      c * (32 * ‖η + I / 2‖ + 132 / M + 60 * M / A) := by
    rw [h3, h6, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    gcongr
  have h8 : 48 * ((n : ℝ) + 1) * blT N n / A ^ 2 =
      c * (48 * ((n : ℝ) + 1) ^ 2 * √M * blT N n / A) := by
    rw [hcdef]; field_simp
  have h9 : blErr N n / cStar * (2 * Real.exp (-2 * Y)) = c * blErr N n := by
    rw [hexp, hcdef]; field_simp
  rw [h8] at h2
  rw [h9]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h2 h7).trans ?_)
  rw [← mul_add, blErr]
  refine mul_le_mul_of_nonneg_left ?_ hc0.le
  linarith

end IsCentres

end HalfLine
