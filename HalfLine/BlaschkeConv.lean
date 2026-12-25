module

public import HalfLine.Defs

/-!
# Blaschke products in the lower half-plane: convergence

The Blaschke product of Section 3.3 of the manuscript, `B(z) = ∏ (conj l / l) (z - l) / (z - conj l)`,
for a multiset given by a multiplicity function `S : ℂ → ℕ`: estimates of one factor, locally uniform
convergence, differentiability off the poles.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine

/-- A locally finite multiset in the lower half-plane with the Blaschke condition. -/
structure BlaschkeSet (S : ℂ → ℕ) : Prop where
  low : InLowerHalfPlane S
  sum : Summable fun z : ℂ => (S z : ℝ) * (|z.im| / (1 + ‖z‖ ^ 2))
  fin : ∀ R : ℝ, {z : ℂ | S z ≠ 0 ∧ ‖z‖ ≤ R}.Finite

/-- The Blaschke factor with a zero at `l`, equal to one at the origin. -/
def blFactor (l z : ℂ) : ℂ := conj l / l * ((z - l) / (z - conj l))

/-- The Blaschke product of §3.3 with the zeros `S`. -/
def blaschke (S : ℂ → ℕ) (z : ℂ) : ℂ := ∏' l, blFactor l z ^ S l

/-! ### One factor -/

theorem blFactor_sub_one {l z : ℂ} (hl : l ≠ 0) (hz : z ≠ conj l) :
    blFactor l z - 1 = -2 * I * l.im * z / (l * (z - conj l)) := by
  have h1 : z - conj l ≠ 0 := sub_ne_zero.2 hz
  have h2 : l - conj l = 2 * I * l.im := by rw [sub_conj]; push_cast; ring
  rw [blFactor, eq_div_iff (mul_ne_zero hl h1)]
  field_simp
  linear_combination -z * h2

theorem norm_blFactor {l : ℂ} (hl : l ≠ 0) (z : ℂ) :
    ‖blFactor l z‖ = ‖z - l‖ / ‖z - conj l‖ := by
  rw [blFactor, norm_mul, norm_div, norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hl), one_mul]

/-- The distances from `z` to `l` and to its reflection. -/
theorem normSq_sub_conj (l z : ℂ) : ‖z - l‖ ^ 2 = ‖z - conj l‖ ^ 2 - 4 * z.im * l.im := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, conj_re, conj_im]; ring

theorem norm_blFactor_le_one {l z : ℂ} (hl : l.im < 0) (hz : z.im ≤ 0) : ‖blFactor l z‖ ≤ 1 := by
  rw [norm_blFactor (by rintro rfl; simp at hl)]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [normSq_sub_conj]; nlinarith

theorem norm_blFactor_lt_one {l z : ℂ} (hl : l.im < 0) (hz : z.im < 0) : ‖blFactor l z‖ < 1 := by
  rw [norm_blFactor (by rintro rfl; simp at hl)]
  have h0 : 0 < ‖z - conj l‖ := norm_pos_iff.2 fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [div_lt_one h0]
  refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
  rw [normSq_sub_conj]; nlinarith

theorem norm_blFactor_real {l : ℂ} (hl : l.im < 0) (x : ℝ) : ‖blFactor l x‖ = 1 := by
  rw [norm_blFactor (by rintro rfl; simp at hl)]
  have h0 : ‖(x : ℂ) - conj l‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have h1 := normSq_sub_conj l x
  rw [ofReal_im, mul_zero, zero_mul, sub_zero] at h1
  rw [div_eq_one_iff_eq h0]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem blFactor_symm (l z : ℂ) : blFactor (-conj l) (-conj z) = conj (blFactor l z) := by
  simp only [blFactor, map_mul, map_div₀, map_sub, map_neg, conj_conj]
  rw [neg_div_neg_eq, show -conj z - -conj l = -(conj z - conj l) by ring,
    show -conj z - -l = -(conj z - l) by ring, neg_div_neg_eq]

section Convergence

variable {S : ℂ → ℕ}

theorem BlaschkeSet.ne_zero (h : BlaschkeSet S) {l : ℂ} (hl : S l ≠ 0) : l ≠ 0 := by
  rintro rfl; simpa using h.low 0 hl

/-- Points of the closed lower half-plane are not poles. -/
theorem BlaschkeSet.ne_conj (h : BlaschkeSet S) {z : ℂ} (hz : z.im ≤ 0) :
    ∀ l, S l ≠ 0 → z ≠ conj l := by
  rintro l hl rfl
  have := h.low l hl
  rw [conj_im] at hz; linarith

theorem BlaschkeSet.mono (h : BlaschkeSet S) {T : ℂ → ℕ} (hT : ∀ z, T z ≤ S z) :
    BlaschkeSet T where
  low z hz := h.low z fun h0 => hz (Nat.le_zero.1 (h0 ▸ hT z))
  sum := h.sum.of_nonneg_of_le (fun z => by positivity) fun z =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT z) (by positivity)
  fin R := (h.fin R).subset fun z hz => ⟨fun h0 => hz.1 (Nat.le_zero.1 (h0 ▸ hT z)), hz.2⟩

/-- Near a point which is not a pole all the poles stay at a distance comparable to `1 + |l|`. -/
theorem BlaschkeSet.exists_sep (h : BlaschkeSet S) {z₀ : ℂ} (hz : ∀ l, S l ≠ 0 → z₀ ≠ conj l) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z ∈ Metric.ball z₀ δ, ∀ l, S l ≠ 0 →
      δ * (1 + ‖l‖) ≤ ‖z - conj l‖ := by
  set T := {l : ℂ | S l ≠ 0 ∧ ‖l‖ ≤ 2 * ‖z₀‖ + 3}
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ l ∈ T, ε * (2 * ‖z₀‖ + 5) < ‖z₀ - conj l‖ := by
    refine (h.fin _).eventually_all.2 fun l hl => ?_
    have h2 : Tendsto (fun ε : ℝ => ε * (2 * ‖z₀‖ + 5)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun ε : ℝ => ε * (2 * ‖z₀‖ + 5) := by fun_prop
      simpa using this.tendsto 0
    exact h2.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 (hz l hl.1)))
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / 4 :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually_lt_const (by norm_num)
  obtain ⟨δ, h4, h5, h6⟩ := (h1.and (h3.and self_mem_nhdsWithin)).exists
  have h6 : 0 < δ := h6
  refine ⟨δ, h6, by linarith, fun z hzb l hl => ?_⟩
  have h7 : ‖z - z₀‖ < δ := by rwa [← mem_ball_iff_norm]
  have h9 : ‖z₀ - conj l‖ ≤ ‖z - z₀‖ + ‖z - conj l‖ := by
    have := norm_sub_le (z - conj l) (z - z₀)
    rw [show z - conj l - (z - z₀) = z₀ - conj l by ring] at this; linarith
  by_cases hlT : ‖l‖ ≤ 2 * ‖z₀‖ + 3
  · have := h4 l ⟨hl, hlT⟩
    have : δ * (1 + ‖l‖) ≤ δ * (2 * ‖z₀‖ + 4) := by
      gcongr ?_ * ?_; linarith
    linarith
  · rw [not_le] at hlT
    have h8 : ‖l‖ ≤ ‖z₀‖ + ‖z₀ - conj l‖ := by
      have := norm_sub_le z₀ (z₀ - conj l)
      rwa [sub_sub_cancel, norm_conj] at this
    have : δ * (1 + ‖l‖) ≤ 1 / 4 * (1 + ‖l‖) := by gcongr
    linarith [norm_nonneg z₀]

theorem BlaschkeSet.isOpen_compl (h : BlaschkeSet S) :
    IsOpen {z : ℂ | ∀ l, S l ≠ 0 → z ≠ conj l} := by
  rw [Metric.isOpen_iff]
  intro z₀ hz
  obtain ⟨δ, h0, -, h1⟩ := h.exists_sep hz
  refine ⟨δ, h0, fun z hzb l hl => sub_ne_zero.1 (norm_pos_iff.1 ?_)⟩
  exact lt_of_lt_of_le (by positivity) (h1 z hzb l hl)

theorem norm_pow_sub_one_le (w : ℂ) (n : ℕ) :
    ‖w ^ n - 1‖ ≤ n * ‖w - 1‖ * Real.exp (n * ‖w - 1‖) := by
  have h1 := (Finset.range n).norm_prod_one_add_sub_one_le fun _ => w - 1
  simp only [add_sub_cancel, Finset.prod_const, Finset.card_range, Finset.sum_const,
    nsmul_eq_mul] at h1
  refine h1.trans ?_
  set x := (n : ℝ) * ‖w - 1‖
  have h2 := Real.add_one_le_exp (-x)
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- Domination of the factors of the Blaschke product near a point which is not a pole. -/
theorem BlaschkeSet.exists_bound (h : BlaschkeSet S) {z₀ : ℂ} (hz : ∀ l, S l ≠ 0 → z₀ ≠ conj l) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ z ∈ Metric.ball z₀ δ, ∀ l, S l ≠ 0 → z ≠ conj l) ∧
      ∃ u : ℂ → ℝ, Summable u ∧ ∀ l, ∀ z ∈ Metric.ball z₀ δ, ‖blFactor l z ^ S l - 1‖ ≤ u l := by
  obtain ⟨δ₁, h0, h1, h2⟩ := h.exists_sep hz
  obtain ⟨δ₂, h0', h1', h2'⟩ := h.exists_sep (z₀ := 0)
    fun l hl => ((map_ne_zero (starRingEnd ℂ)).2 (h.ne_zero hl)).symm
  have hne : ∀ z ∈ Metric.ball z₀ δ₁, ∀ l, S l ≠ 0 → z ≠ conj l := fun z hzb l hl =>
    sub_ne_zero.1 (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (h2 z hzb l hl)))
  set C : ℝ := 2 * (‖z₀‖ + 1) / (δ₁ * δ₂)
  set v : ℂ → ℝ := fun l => C * ((S l : ℝ) * (|l.im| / (1 + ‖l‖ ^ 2)))
  have hv : Summable v := h.sum.mul_left C
  have hv0 : ∀ l, 0 ≤ v l := fun l => by positivity
  refine ⟨δ₁, h0, hne, fun l => v l * Real.exp (∑' l, v l), hv.mul_right _, fun l z hzb => ?_⟩
  by_cases hl : S l = 0
  · rw [hl, pow_zero, sub_self, norm_zero]; exact mul_nonneg (hv0 l) (Real.exp_pos _).le
  have hz1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have h3 : ‖z - z₀‖ < δ₁ := by rwa [← mem_ball_iff_norm]
    have := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at this; linarith
  have h4 : S l * ‖blFactor l z - 1‖ ≤ v l := by
    rw [blFactor_sub_one (h.ne_zero hl) (hne z hzb l hl)]
    simp only [v]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_I, norm_real]
    have h5 := h2 z hzb l hl
    have h6 := h2' 0 (Metric.mem_ball_self h0') l hl
    rw [zero_sub, norm_neg, norm_conj] at h6
    have h7 : δ₁ * δ₂ * (1 + ‖l‖ ^ 2) ≤ ‖l‖ * ‖z - conj l‖ := by
      calc δ₁ * δ₂ * (1 + ‖l‖ ^ 2) ≤ δ₁ * δ₂ * ((1 + ‖l‖) * (1 + ‖l‖)) := by
            gcongr; nlinarith [norm_nonneg l]
        _ = (δ₂ * (1 + ‖l‖)) * (δ₁ * (1 + ‖l‖)) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ 2 * |l.im| * (‖z₀‖ + 1) / (δ₁ * δ₂ * (1 + ‖l‖ ^ 2)) := by
          simp only [Real.norm_eq_abs, mul_one, Complex.norm_ofNat]
          gcongr
      _ = _ := by simp only [C]; field_simp
  refine (norm_pow_sub_one_le _ _).trans ?_
  change _ ≤ v l * Real.exp (∑' l, v l)
  gcongr
  exact h4.trans (hv.le_tsum l fun j _ => hv0 j)

/-- The product converges locally uniformly off the poles. -/
theorem BlaschkeSet.hasProdLocallyUniformlyOn (h : BlaschkeSet S) :
    HasProdLocallyUniformlyOn (fun l z => blFactor l z ^ S l) (blaschke S)
      {z : ℂ | ∀ l, S l ≠ 0 → z ≠ conj l} := by
  refine hasProdLocallyUniformlyOn_of_of_forall_exists_nhds fun z₀ hz => ?_
  obtain ⟨δ, h0, h1, u, hu, h2⟩ := h.exists_bound hz
  have h3 : Metric.closedBall z₀ (δ / 2) ⊆ Metric.ball z₀ δ :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨Metric.closedBall z₀ (δ / 2),
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (by linarith)), ?_⟩
  have h4 := Summable.hasProdUniformlyOn_one_add (f := fun l z => blFactor l z ^ S l - 1)
    (isCompact_closedBall z₀ (δ / 2)) hu
    (Eventually.of_forall fun l z hz => h2 l z (h3 hz)) fun l => by
      by_cases hl : S l = 0
      · simp only [hl, pow_zero]; fun_prop
      · refine ContinuousOn.sub (ContinuousOn.pow ?_ _) continuousOn_const
        unfold blFactor
        refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
        exact fun z hz => sub_ne_zero.2 (h1 z (h3 hz) l hl)
  simp only [add_sub_cancel] at h4
  exact h4

theorem hasProd_blaschke (h : BlaschkeSet S) {z : ℂ} (hz : ∀ l, S l ≠ 0 → z ≠ conj l) :
    HasProd (fun l => blFactor l z ^ S l) (blaschke S z) :=
  h.hasProdLocallyUniformlyOn.hasProd hz

theorem differentiableAt_blFactor_pow {l z : ℂ} {n : ℕ} (hz : n ≠ 0 → z ≠ conj l) :
    DifferentiableAt ℂ (fun z => blFactor l z ^ n) z := by
  by_cases hl : n = 0
  · simp [hl]
  · unfold blFactor
    have := sub_ne_zero.2 (hz hl)
    fun_prop (disch := assumption)

theorem differentiableOn_blaschke (h : BlaschkeSet S) :
    DifferentiableOn ℂ (blaschke S) {z : ℂ | ∀ l, S l ≠ 0 → z ≠ conj l} := by
  refine (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1
    h.hasProdLocallyUniformlyOn).differentiableOn (Eventually.of_forall fun s => ?_) h.isOpen_compl
  refine DifferentiableOn.fun_finsetProd fun l _ z hz => ?_
  exact (differentiableAt_blFactor_pow fun hl => hz l hl).differentiableWithinAt

theorem differentiableAt_blaschke (h : BlaschkeSet S) {z : ℂ} (hz : ∀ l, S l ≠ 0 → z ≠ conj l) :
    DifferentiableAt ℂ (blaschke S) z :=
  (differentiableOn_blaschke h).differentiableAt (h.isOpen_compl.mem_nhds hz)

end Convergence

end HalfLine
