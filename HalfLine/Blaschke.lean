module

public import HalfLine.BlaschkeConv

/-!
# Blaschke products in the lower half-plane: zeros, bounds, symmetry, logarithmic derivative

The main results are `analyticOrderAt_blaschke`, `norm_blaschke_le_one`, `norm_blaschke_real`,
`blaschke_symm` and formula (3.2) of the manuscript, `B'/B = -2iP` on the real line, where `P` is the
Poisson density of the zeros (`hasDerivAt_blaschke_real`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine

variable {S : ℂ → ℕ}

/-! ### Products of Blaschke products -/

theorem blaschke_add {T : ℂ → ℕ} (hS : BlaschkeSet S) (hT : BlaschkeSet T) {z : ℂ}
    (hz : ∀ l, S l ≠ 0 → z ≠ conj l) (hz' : ∀ l, T l ≠ 0 → z ≠ conj l) :
    blaschke (fun l => S l + T l) z = blaschke S z * blaschke T z := by
  have := (hasProd_blaschke hS hz).mul (hasProd_blaschke hT hz')
  simp only [← pow_add] at this
  exact this.tprod_eq

theorem BlaschkeSet.add {T : ℂ → ℕ} (hS : BlaschkeSet S) (hT : BlaschkeSet T) :
    BlaschkeSet fun l => S l + T l where
  low z hz := by
    by_cases h : S z = 0
    · exact hT.low z fun h' => hz (by simp [h, h'])
    · exact hS.low z h
  sum := by simpa only [Nat.cast_add, add_mul] using hS.sum.add hT.sum
  fin R := ((hS.fin R).union (hT.fin R)).subset fun z hz => by
    by_cases h : S z = 0
    · exact Or.inr ⟨fun h' => hz.1 (by simp [h, h']), hz.2⟩
    · exact Or.inl ⟨h, hz.2⟩

/-- The multiset consisting of the point `l` with multiplicity `n`. -/
def singlePoint (l : ℂ) (n : ℕ) (z : ℂ) : ℕ := if z = l then n else 0

theorem blaschkeSet_single {l : ℂ} (hl : l.im < 0) (n : ℕ) : BlaschkeSet (singlePoint l n) where
  low z hz := by
    unfold singlePoint at hz
    split_ifs at hz with h
    · rwa [h]
    · exact absurd rfl hz
  sum := by
    refine summable_of_ne_finset_zero (s := {l}) fun z hz => ?_
    rw [singlePoint, ite_eq_right (by simpa using hz), Nat.cast_zero, zero_mul]
  fin R := (Set.finite_singleton l).subset fun z hz => by
    by_contra h
    exact hz.1 (ite_eq_right h)

theorem blaschke_single (l : ℂ) (n : ℕ) (z : ℂ) : blaschke (singlePoint l n) z = blFactor l z ^ n := by
  rw [blaschke, tprod_eq_mulSingle l fun z hz => by rw [singlePoint, ite_eq_right hz, pow_zero], singlePoint,
    ite_eq_left rfl]

/-! ### Zeros -/

theorem blaschke_ne_zero (h : BlaschkeSet S) {z : ℂ} (hz : ∀ l, S l ≠ 0 → z ≠ conj l)
    (h0 : S z = 0) : blaschke S z ≠ 0 := by
  obtain ⟨δ, hδ, -, u, hu, h2⟩ := h.exists_bound hz
  have h3 := tprod_one_add_ne_zero_of_summable (f := fun l => blFactor l z ^ S l - 1)
    (fun l => by
      rw [add_sub_cancel]
      by_cases hl : S l = 0
      · simp [hl]
      have h1 := h.ne_zero hl
      refine pow_ne_zero _ (mul_ne_zero (div_ne_zero ((map_ne_zero _).2 h1) h1) (div_ne_zero ?_ ?_))
      · exact sub_ne_zero.2 fun e => hl (e ▸ h0)
      · exact sub_ne_zero.2 (hz l hl))
    (hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => h2 l z (Metric.mem_ball_self hδ))
  simp only [add_sub_cancel] at h3
  exact h3

/-- The multiset `S` splits into its part at `z₀` and the rest. -/
theorem blaschke_split (h : BlaschkeSet S) (z₀ : ℂ) {z : ℂ} (hz : ∀ l, S l ≠ 0 → z ≠ conj l) :
    blaschke S z = blFactor z₀ z ^ S z₀ * blaschke (fun l => if l = z₀ then 0 else S l) z := by
  have h2 : BlaschkeSet fun l => if l = z₀ then 0 else S l :=
    h.mono fun l => by split_ifs <;> simp
  have h3 := (hasProd_ite_eq z₀ (blFactor z₀ z ^ S z₀)).mul
    (hasProd_blaschke h2 (z := z) fun l hl => hz l fun h0 => hl (by simp [h0]))
  refine Eq.trans ?_ h3.tprod_eq
  refine tprod_congr fun l => ?_
  by_cases hl : l = z₀ <;> simp [hl]

theorem analyticOrderAt_blFactor {l : ℂ} (hl : l.im < 0) : analyticOrderAt (blFactor l) l = 1 := by
  have h0 : l ≠ 0 := by rintro rfl; simp at hl
  have h1 : l - conj l ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have h2 : AnalyticAt ℂ (fun z => conj l / l / (z - conj l)) l := by
    fun_prop (disch := assumption)
  have h3 : AnalyticAt ℂ (blFactor l) l := by
    unfold blFactor; fun_prop (disch := assumption)
  rw [← Nat.cast_one, h3.analyticOrderAt_eq_natCast]
  refine ⟨_, h2, div_ne_zero (div_ne_zero ((map_ne_zero _).2 h0) h0) h1,
    Eventually.of_forall fun z => ?_⟩
  rw [blFactor, pow_one, smul_eq_mul]; ring

theorem analyticOrderAt_blaschke (h : BlaschkeSet S) {z : ℂ}
    (hz : ∀ l, S l ≠ 0 → z ≠ conj l) : analyticOrderAt (blaschke S) z = S z := by
  set T : ℂ → ℕ := fun l => if l = z then 0 else S l
  have hT : BlaschkeSet T := h.mono fun l => by simp only [T]; split_ifs <;> simp
  have hTz : ∀ w, (∀ l, S l ≠ 0 → w ≠ conj l) → ∀ l, T l ≠ 0 → w ≠ conj l := fun w hw l hl =>
    hw l fun h0 => hl (by simp [T, h0])
  have h1 : blaschke S =ᶠ[𝓝 z] fun w => blFactor z w ^ S z * blaschke T w :=
    Filter.mem_of_superset (h.isOpen_compl.mem_nhds hz) fun w hw => blaschke_split h z hw
  have h2 : AnalyticAt ℂ (blaschke T) z :=
    (differentiableOn_blaschke hT).analyticAt (hT.isOpen_compl.mem_nhds (hTz z hz))
  have h3 : analyticOrderAt (blaschke T) z = 0 :=
    h2.analyticOrderAt_eq_zero.2 (blaschke_ne_zero hT (hTz z hz) (by simp [T]))
  rw [analyticOrderAt_congr h1]
  by_cases h0 : S z = 0
  · simpa [h0] using h3
  · have h4 := h.low z h0
    have h5 : z - conj z ≠ 0 := sub_ne_zero.2 (hz z h0)
    have h6 : AnalyticAt ℂ (blFactor z) z := by unfold blFactor; fun_prop (disch := assumption)
    rw [analyticOrderAt_fun_mul (h6.fun_pow _) h2, h3, add_zero, show (fun w => blFactor z w ^ S z) = blFactor z ^ S z from rfl,
      analyticOrderAt_pow h6,
      analyticOrderAt_blFactor h4]
    simp

/-! ### Bounds and symmetry -/

theorem norm_blaschke_le_one (h : BlaschkeSet S) {z : ℂ} (hz : z.im ≤ 0) :
    ‖blaschke S z‖ ≤ 1 := by
  refine le_of_tendsto (hasProd_blaschke h (h.ne_conj hz)).norm (Eventually.of_forall fun s => ?_)
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
  by_cases hl : S l = 0
  · simp [hl]
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_blFactor_le_one (h.low l hl) hz)

theorem norm_blaschke_real (h : BlaschkeSet S) (x : ℝ) : ‖blaschke S x‖ = 1 := by
  refine tendsto_nhds_unique (hasProd_blaschke h (h.ne_conj (by simp))).norm ?_
  refine tendsto_const_nhds.congr fun s => (Finset.prod_eq_one fun l _ => ?_).symm
  by_cases hl : S l = 0
  · simp [hl]
  rw [norm_pow, norm_blFactor_real (h.low l hl), one_pow]

/-- A nontrivial Blaschke product is less than one in the open lower half-plane. -/
theorem norm_blaschke_lt_one (h : BlaschkeSet S) {l z : ℂ} (hl : S l ≠ 0) (hz : z.im < 0) :
    ‖blaschke S z‖ < 1 := by
  rw [blaschke_split h l (h.ne_conj hz.le), norm_mul, norm_pow]
  have h1 := norm_blaschke_le_one (S := fun w => if w = l then 0 else S w)
    (h.mono fun w => by split_ifs <;> simp) hz.le
  have h2 := pow_lt_one₀ (norm_nonneg _) (norm_blFactor_lt_one (h.low l hl) hz) hl
  nlinarith [norm_nonneg (blFactor l z ^ S l), norm_pow (blFactor l z) (S l),
    norm_nonneg (blaschke (fun w => if w = l then 0 else S w) z)]

theorem blaschke_zero (h : BlaschkeSet S) : blaschke S 0 = 1 := by
  refine Eq.trans (tprod_congr fun l => ?_) tprod_one
  by_cases hl : S l = 0
  · simp [hl]
  have h1 := h.ne_zero hl
  have h2 := (map_ne_zero (starRingEnd ℂ)).2 h1
  rw [blFactor, zero_sub, zero_sub, neg_div_neg_eq, div_mul_div_cancel₀ h1, div_self h2, one_pow]

theorem blaschke_symm (h : BlaschkeSet S) (hs : IsSymmetric S) (z : ℂ) :
    blaschke S (-conj z) = conj (blaschke S z) := by
  have _ := h
  have hinv : Function.Involutive fun l : ℂ => -conj l := fun l => by simp
  rw [blaschke, blaschke, Function.LeftInverse.map_tprod _ (g := starRingEnd ℂ) (g' := starRingEnd ℂ)
    continuous_conj continuous_conj conj_conj, ← hinv.toPerm.tprod_eq]
  refine tprod_congr fun l => ?_
  rw [Function.Involutive.coe_toPerm, hs, blFactor_symm, map_pow]

/-! ### The Poisson density and the logarithmic derivative -/

theorem BlaschkeSet.exists_poisson_bound (h : BlaschkeSet S) (x₀ : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∃ u : ℂ → ℝ, Summable u ∧ ∀ l, ∀ x : ℝ, |x - x₀| < δ →
      (S l : ℝ) * (|l.im| / ‖(x : ℂ) - l‖ ^ 2) ≤ u l := by
  obtain ⟨δ, h0, -, h1⟩ := h.exists_sep (h.ne_conj (z := x₀) (by simp))
  refine ⟨δ, h0, _, h.sum.mul_left (δ ^ 2)⁻¹, fun l x hx => ?_⟩
  by_cases hl : S l = 0
  · simp [hl]
  have h2 := h1 x (by rw [mem_ball_iff_norm, ← ofReal_sub, norm_real]; exact hx) l hl
  have h3 := normSq_sub_conj l x
  rw [ofReal_im, mul_zero, zero_mul, sub_zero] at h3
  rw [h3, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← div_eq_inv_mul, div_div]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  calc (1 + ‖l‖ ^ 2) * δ ^ 2 ≤ (δ * (1 + ‖l‖)) ^ 2 := by
        rw [mul_pow, mul_comm]; gcongr; nlinarith [norm_nonneg l]
    _ ≤ _ := by gcongr

theorem BlaschkeSet.summable_poisson (h : BlaschkeSet S) (x : ℝ) :
    Summable fun l : ℂ => (S l : ℝ) * (|l.im| / ‖(x : ℂ) - l‖ ^ 2) := by
  obtain ⟨δ, h0, u, hu, h1⟩ := h.exists_poisson_bound x
  exact hu.of_nonneg_of_le (fun l => by positivity) fun l => h1 l x (by simpa using h0)

theorem poisson_eq_ofReal (S : ℂ → ℕ) (x : ℝ) : poisson S x =
    ∑' l : ℂ, ENNReal.ofReal ((S l : ℝ) * (|l.im| / ‖(x : ℂ) - l‖ ^ 2)) := by
  refine tsum_congr fun l => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem poisson_toReal (S : ℂ → ℕ) (x : ℝ) : (poisson S x).toReal =
    ∑' l : ℂ, (S l : ℝ) * (|l.im| / ‖(x : ℂ) - l‖ ^ 2) := by
  rw [poisson_eq_ofReal, ENNReal.tsum_toReal_eq fun l => ENNReal.ofReal_ne_top]
  exact tsum_congr fun l => ENNReal.toReal_ofReal (by positivity)

theorem poisson_lt_top (h : BlaschkeSet S) (x : ℝ) : poisson S x < ⊤ := by
  rw [poisson_eq_ofReal, ← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity)
    (h.summable_poisson x)]
  exact ENNReal.ofReal_lt_top

theorem continuous_poisson (h : BlaschkeSet S) : Continuous fun x => (poisson S x).toReal := by
  simp only [poisson_toReal]
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨δ, h0, u, hu, h1⟩ := h.exists_poisson_bound x₀
  refine (continuousOn_tsum (s := Metric.ball x₀ δ) (fun l => ?_) hu fun l x hx => ?_).continuousAt
    (Metric.ball_mem_nhds _ h0)
  · by_cases hl : S l = 0
    · simp only [hl, Nat.cast_zero, zero_mul]; exact continuousOn_const
    · refine Continuous.continuousOn (continuous_const.mul (continuous_const.div (by fun_prop) ?_))
      refine fun x => pow_ne_zero _ (norm_ne_zero_iff.2 fun h2 => ?_)
      have h3 := h.low l hl
      rw [← sub_eq_zero.1 h2, ofReal_im] at h3
      exact lt_irrefl _ h3
  · rw [Real.norm_of_nonneg (by positivity)]
    exact h1 l x (by rwa [Metric.mem_ball, Real.dist_eq] at hx)

theorem logDeriv_blFactor {l z : ℂ} (hl : l ≠ 0) (h1 : z ≠ l) (h2 : z ≠ conj l) :
    logDeriv (blFactor l) z = 2 * I * l.im / ((z - l) * (z - conj l)) := by
  have h1 := sub_ne_zero.2 h1
  have h2 := sub_ne_zero.2 h2
  have h3 : l - conj l = 2 * I * l.im := by rw [sub_conj]; push_cast; ring
  have h4 : HasDerivAt (blFactor l) (conj l / l * ((1 * (z - conj l) - (z - l) * 1) /
      (z - conj l) ^ 2)) z :=
    (((hasDerivAt_id z).sub_const l).div ((hasDerivAt_id z).sub_const (conj l)) h2).const_mul _
  have h5 := (map_ne_zero (starRingEnd ℂ)).2 hl
  rw [logDeriv_apply, h4.deriv, blFactor, ← h3]
  field_simp
  ring

/-- (3.2): `B'/B = -2iP` on the real line. -/
theorem hasDerivAt_blaschke_real (h : BlaschkeSet S) (x : ℝ) :
    HasDerivAt (blaschke S) (-2 * I * (poisson S x).toReal * blaschke S x) x := by
  have hx := h.ne_conj (z := x) (by simp)
  have hx' : ∀ l, S l ≠ 0 → (x : ℂ) ≠ l := fun l hl e => by
    have := h.low l hl
    rw [← e, ofReal_im] at this; exact lt_irrefl _ this
  have hB : blaschke S x ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_blaschke_real h]; exact one_ne_zero)
  have hterm : ∀ l, logDeriv (fun z => blFactor l z ^ S l) x =
      -2 * I * (((S l : ℝ) * (|l.im| / ‖(x : ℂ) - l‖ ^ 2) : ℝ) : ℂ) := fun l => by
    by_cases hl : S l = 0
    · simp [hl]
    have h1 : DifferentiableAt ℂ (blFactor l) x := by
      have := sub_ne_zero.2 (hx l hl)
      unfold blFactor; fun_prop (disch := assumption)
    have h2 : ((x : ℂ) - l) * (x - conj l) = ((‖(x : ℂ) - l‖ ^ 2 : ℝ) : ℂ) := by
      have := mul_conj' ((x : ℂ) - l)
      rw [map_sub, conj_ofReal] at this
      rw [this]; push_cast; rfl
    rw [logDeriv_fun_pow h1, logDeriv_blFactor (h.ne_zero hl) (hx' l hl) (hx l hl), h2,
      abs_of_neg (h.low l hl)]
    push_cast; ring
  have h3 := logDeriv_tprod_eq_tsum (f := fun l z => blFactor l z ^ S l) h.isOpen_compl hx
    (fun l => ?_) (fun l z hz => ?_) ?_
    h.hasProdLocallyUniformlyOn.multipliableLocallyUniformlyOn hB
  · simp only [hterm] at h3
    rw [tsum_mul_left, ← ofReal_tsum, ← poisson_toReal] at h3
    have h4 := (differentiableAt_blaschke h hx).hasDerivAt
    refine h4.congr_deriv ?_
    rw [← h3, ← div_eq_iff hB]; rfl
  · by_cases hl : S l = 0
    · simp [hl]
    exact pow_ne_zero _ (norm_ne_zero_iff.1
      (by rw [norm_blFactor_real (h.low l hl)]; exact one_ne_zero))
  · exact (differentiableAt_blFactor_pow fun hl => hz l hl).differentiableWithinAt
  · simp only [hterm]
    exact (ofRealCLM.summable (h.summable_poisson x)).mul_left _

end HalfLine
