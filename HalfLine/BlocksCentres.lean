module

public import Mathlib

/-!
# Groups of consecutive changes: the choice of the poles

The poles and coefficients (6.13) of the second part of Theorem 1.3: `a_{n,j} = A_n + πj`,
`d_{n,j} = 1/(n √M_n)`, `|j| ≤ M_n = ⌊log A_n⌋`. The numbers `A_n = π N_n` grow so fast that (6.12)
holds and the sums in (6.2) are small. The groups are numbered from zero, so `n` of the manuscript is
`n + 1`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace HalfLine

/-- `log A_n`, `A_n = π N_n`. -/
def blT (N : ℕ → ℕ) (n : ℕ) : ℝ := Real.log (Real.pi * N n)

/-- `M_n = ⌊log A_n⌋`. -/
def blM (N : ℕ → ℕ) (n : ℕ) : ℕ := ⌊blT N n⌋₊

theorem lt_blM (N : ℕ → ℕ) (n : ℕ) : blT N n < blM N n + 1 := Nat.lt_floor_add_one _

/-- The conditions on the centres: (6.12) without the condition on `ω`, and a quantitative form of
the requirement that `A_1` is large. -/
structure IsCentres (N : ℕ → ℕ) : Prop where
  growth : ∀ n, 4 * N n ≤ N (n + 1)
  large : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 + 1 ≤ blT N n
  small : ∀ n : ℕ, blT N n / (Real.pi * N n) ≤ 1 / 32 * (1 / 2) ^ n

/-- The indices of the poles. -/
abbrev BlockIdx (N : ℕ → ℕ) : Type := Σ n : ℕ, Fin (2 * blM N n + 1)

/-- The poles, divided by `π`. -/
def blK (N : ℕ → ℕ) (x : BlockIdx N) : ℕ := N x.1 - blM N x.1 + x.2

/-- The coefficients. -/
def blD (N : ℕ → ℕ) (x : BlockIdx N) : ℝ := 1 / (((x.1 : ℝ) + 1) * √(blM N x.1))

theorem exists_centres {ω : ℝ → ℝ} (hunb : Tendsto ω atTop atTop) :
    ∃ N : ℕ → ℕ, IsCentres N ∧ ∀ n : ℕ, (n : ℝ) + 1 ≤ ω (Real.pi * N n / 2) := by
  have hA : Tendsto (fun N : ℕ => Real.pi * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  have h1 : ∀ n : ℕ, ∃ f : ℕ, ∀ N ≥ f, ((n : ℝ) + 1) ^ 2 + 1 ≤ Real.log (Real.pi * N) ∧
      Real.log (Real.pi * N) / (Real.pi * N) ≤ 1 / 32 * (1 / 2) ^ n ∧
      (n : ℝ) + 1 ≤ ω (Real.pi * N / 2) := by
    intro n
    refine eventually_atTop.1 ?_
    have h2 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hA
    have h3 : (0 : ℝ) < 1 / 32 * (1 / 2) ^ n := by positivity
    exact ((Real.tendsto_log_atTop.comp hA).eventually_ge_atTop _).and
      ((h2.eventually (ge_mem_nhds h3)).and
        ((hunb.comp (hA.atTop_div_const two_pos)).eventually_ge_atTop _))
  choose f hf using h1
  set N : ℕ → ℕ := fun n => Nat.rec (f 0) (fun n m => max (4 * m) (f (n + 1))) n with hN
  have hNf : ∀ n, f n ≤ N n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  exact ⟨N, ⟨fun n => le_max_left _ _, fun n => (hf n _ (hNf n)).1,
    fun n => (hf n _ (hNf n)).2.1⟩, fun n => (hf n _ (hNf n)).2.2⟩

namespace IsCentres

variable {N : ℕ → ℕ} (h : IsCentres N)

include h

theorem two_le (n : ℕ) : 2 ≤ blT N n := by
  have := h.large n
  have h1 : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem N_pos (n : ℕ) : 0 < N n := by
  by_contra h0
  have h1 := h.two_le n
  rw [blT, Nat.eq_zero_of_not_pos h0] at h1
  norm_num at h1

theorem A_pos (n : ℕ) : 0 < Real.pi * N n :=
  mul_pos Real.pi_pos (by exact_mod_cast h.N_pos n)

theorem M_le (n : ℕ) : (blM N n : ℝ) ≤ blT N n :=
  Nat.floor_le (by linarith [h.two_le n])

theorem one_le_M (n : ℕ) : 1 ≤ blM N n :=
  Nat.le_floor (by push_cast; linarith [h.two_le n])

theorem T_le (n : ℕ) : 32 * blT N n ≤ Real.pi * N n := by
  have h1 := h.small n
  have h2 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [div_le_iff₀ (h.A_pos n)] at h1
  nlinarith [h.A_pos n]

theorem M_le_N (n : ℕ) : 8 * blM N n ≤ N n := by
  have h1 := h.M_le n
  have h2 := h.T_le n
  have h3 : (0 : ℝ) < N n := by exact_mod_cast h.N_pos n
  have h4 : (8 * blM N n : ℝ) ≤ N n := by nlinarith [Real.pi_lt_four]
  exact_mod_cast h4

theorem growth_pow (n i : ℕ) : 4 ^ i * N n ≤ N (n + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc 4 ^ (i + 1) * N n = 4 * (4 ^ i * N n) := by ring
      _ ≤ 4 * N (n + i) := by gcongr
      _ ≤ _ := h.growth _

theorem blK_bounds (x : BlockIdx N) : 7 * N x.1 ≤ 8 * blK N x ∧ 8 * blK N x ≤ 9 * N x.1 := by
  have h1 := h.M_le_N x.1
  have h2 := x.2.isLt
  unfold blK
  omega

theorem blK_cast (x : BlockIdx N) :
    (blK N x : ℝ) = N x.1 + ((x.2 : ℕ) - blM N x.1 : ℝ) := by
  have h1 := h.M_le_N x.1
  rw [blK, Nat.cast_add, Nat.cast_sub (by omega)]
  ring

theorem blK_pos (x : BlockIdx N) : 0 < blK N x := by
  have h1 := h.blK_bounds x
  have h2 := h.N_pos x.1
  omega

theorem blK_lt {x y : BlockIdx N} (hxy : x.1 < y.1) : blK N x < blK N y := by
  have h1 := h.blK_bounds x
  have h2 := h.blK_bounds y
  have h3 := h.N_pos x.1
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hxy
  have h4 := h.growth_pow x.1 (i + 1)
  rw [← add_assoc, ← hi, pow_succ] at h4
  have h5 : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  have h6 : 4 * N x.1 ≤ N y.1 := by nlinarith
  omega

theorem blK_injective : Function.Injective (blK N) := by
  intro x y hxy
  rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
  · exact absurd hxy (h.blK_lt h1).ne
  · obtain ⟨n, j⟩ := x
    obtain ⟨m, i⟩ := y
    obtain rfl : n = m := h1
    simp only [blK, add_right_inj] at hxy
    rw [Fin.ext hxy]
  · exact absurd hxy (h.blK_lt h1).ne'

theorem blD_pos (x : BlockIdx N) : 0 < blD N x := by
  have : (0 : ℝ) < blM N x.1 := by exact_mod_cast h.one_le_M x.1
  unfold blD
  positivity

theorem blD_le_one (x : BlockIdx N) : blD N x ≤ 1 := by
  have h1 : (1 : ℝ) ≤ √(blM N x.1) := Real.one_le_sqrt.2 (by exact_mod_cast h.one_le_M x.1)
  have h2 : (0 : ℝ) ≤ x.1 := by positivity
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

theorem summable_blD_sq : Summable fun x => blD N x ^ 2 := by
  refine (summable_sigma_of_nonneg fun x => sq_nonneg _).2 ⟨fun n => Summable.of_finite, ?_⟩
  have h0 := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 3
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun j => sq_nonneg _) (fun n => ?_) h0
  have hM : (1 : ℝ) ≤ blM N n := by exact_mod_cast h.one_le_M n
  have hM0 : (0 : ℝ) < blM N n := by linarith
  rw [tsum_fintype]
  simp only [blD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_pow, mul_pow, Real.sq_sqrt hM0.le]
  push_cast
  rw [one_pow, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) + 1)]

/-- (6.2) for the groups. -/
theorem blD_small : 2 * ∑' x, blD N x / (Real.pi * blK N x) < 1 := by
  have hpos : ∀ x : BlockIdx N, 0 ≤ blD N x / (Real.pi * blK N x) := fun x =>
    div_nonneg (h.blD_pos x).le (by positivity)
  have hterm : ∀ n : ℕ, ∑ j : Fin (2 * blM N n + 1),
      blD N ⟨n, j⟩ / (Real.pi * blK N ⟨n, j⟩) ≤ 1 / 8 * (1 / 2) ^ n := by
    intro n
    have hA := h.A_pos n
    have hM : (1 : ℝ) ≤ blM N n := by exact_mod_cast h.one_le_M n
    have h1 : ∀ j ∈ Finset.univ, blD N ⟨n, j⟩ / (Real.pi * blK N ⟨n, j⟩) ≤
        8 / (7 * (Real.pi * N n)) := by
      intro j _
      have h2 : (7 * N n : ℝ) ≤ 8 * blK N ⟨n, j⟩ := by exact_mod_cast (h.blK_bounds ⟨n, j⟩).1
      have h3 : (7 * (Real.pi * N n) / 8 : ℝ) ≤ Real.pi * blK N ⟨n, j⟩ := by
        nlinarith [Real.pi_pos]
      calc _ ≤ 1 / (7 * (Real.pi * N n) / 8) := by
            gcongr
            exact h.blD_le_one _
        _ = _ := by field_simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h4 := h.small n
    have h5 := h.M_le n
    calc (2 * (blM N n : ℝ) + 1) * (8 / (7 * (Real.pi * N n)))
        ≤ (3 * blT N n) * (8 / (7 * (Real.pi * N n))) := by gcongr; linarith
      _ = 24 / 7 * (blT N n / (Real.pi * N n)) := by field_simp; ring
      _ ≤ 24 / 7 * (1 / 32 * (1 / 2) ^ n) := by gcongr
      _ ≤ _ := by
        have : (0 : ℝ) < (1 / 2) ^ n := by positivity
        linarith
  have hg : HasSum (fun i : ℕ => 1 / 8 * (1 / 2 : ℝ) ^ i) (1 / 8 * 2) :=
    hasSum_geometric_two.mul_left _
  have hsum : Summable fun x => blD N x / (Real.pi * blK N x) := by
    refine (summable_sigma_of_nonneg hpos).2 ⟨fun n => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun j => hpos _) (fun n => ?_)
      hg.summable
    rw [tsum_fintype]; exact hterm n
  rw [hsum.tsum_sigma]
  have h1 := hsum.sigma.tsum_le_tsum (g := fun n : ℕ => 1 / 8 * (1 / 2 : ℝ) ^ n)
    (fun n => by rw [tsum_fintype]; exact hterm n) hg.summable
  rw [hg.tsum_eq] at h1
  linarith

end IsCentres

end HalfLine
