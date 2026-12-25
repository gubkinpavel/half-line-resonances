module

public import HalfLine.Blaschke
public import HalfLine.Divide
public import HalfLine.EntireZeros
public import HalfLine.HalfPlane

/-!
# The inner function of a Jost function and its zeros

For an entire function `F` with the properties of a Jost function without zeros in the closed upper
half-plane (`InnerData`), the function `I(z) = e^{-iLz} F(z) / F(-z)` is an inner function in the
lower half-plane. By the Phragmén-Lindelöf principle `|I|` is bounded by every finite partial
product of the Blaschke product with the same zeros. Hence the zeros satisfy the Blaschke condition
and `|I| ≤ |B|`. This is the first half of the canonical factorization used in Lemma 3.1.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex

namespace HalfLine

/-- The properties of a Jost function `F`, without zeros in the closed upper half-plane, which are
used in the factorization of `e^{-iLz} F(z) / F(-z)`; `S` is the multiset of its zeros. -/
structure InnerData (F : ℂ → ℂ) (L : ℝ) (S : ℂ → ℕ) : Prop where
  diff : Differentiable ℂ F
  symm : ∀ z, F (-conj z) = conj (F z)
  ne : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0
  bound : ∃ C : ℝ, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (L * max 0 (-z.im))
  inv : ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im → c ≤ ‖F z‖
  order : ∀ z, analyticOrderAt F z = S z

/-- The inner function `I(z) = e^{-iLz} F(z) / F(-z)`. -/
def innerQuot (F : ℂ → ℂ) (L : ℝ) (z : ℂ) : ℂ := cexp (-I * L * z) * F z / F (-z)

namespace InnerData

variable {F : ℂ → ℂ} {L : ℝ} {S : ℂ → ℕ}

theorem mult_eq_zero (h : InnerData F L S) {z : ℂ} (hz : 0 ≤ z.im) : S z = 0 := by
  have := (h.diff.analyticAt z).analyticOrderAt_eq_zero.2 (h.ne z hz)
  rw [h.order] at this; exact_mod_cast this

theorem low (h : InnerData F L S) : InLowerHalfPlane S := fun z hz => by
  by_contra h0
  exact hz (h.mult_eq_zero (not_lt.1 h0))

theorem apply_eq_zero_iff (h : InnerData F L S) (z : ℂ) : F z = 0 ↔ S z ≠ 0 := by
  rw [← not_iff_not, not_not, ← ne_eq, ← (h.diff.analyticAt z).analyticOrderAt_eq_zero, h.order]
  exact_mod_cast Iff.rfl

theorem norm_neg_real (h : InnerData F L S) (x : ℝ) : ‖F (-x)‖ = ‖F x‖ := by
  have := h.symm x
  rw [conj_ofReal] at this
  rw [this, norm_conj]

theorem innerQuot_bounded (h : InnerData F L S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.im ≤ 0 → ‖innerQuot F L z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨c, hc, hc'⟩ := h.inv
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
  refine ⟨C / c, by positivity, fun z hz => ?_⟩
  have h1 := hC z
  have h2 := hc' (-z) (by simpa using hz)
  rw [max_eq_right (by linarith)] at h1
  rw [innerQuot, norm_div, norm_mul, norm_exp]
  have h3 : (-I * L * z).re = L * z.im := by simp
  rw [h3]
  gcongr
  calc _ ≤ Real.exp (L * z.im) * (C * Real.exp (L * -z.im)) := by gcongr
    _ = C := by rw [mul_left_comm, ← Real.exp_add]; simp

/-- Far away a Blaschke factor is not small. -/
theorem _root_.HalfLine.le_norm_blFactor {l z : ℂ} (hl : l ≠ 0) (hz : 2 * ‖l‖ ≤ ‖z‖) :
    1 / 3 ≤ ‖blFactor l z‖ := by
  have h0 : 0 < ‖l‖ := norm_pos_iff.2 hl
  have h1 := norm_sub_norm_le z l
  have h2 : ‖z - conj l‖ ≤ ‖z‖ + ‖l‖ := (norm_sub_le _ _).trans (by rw [norm_conj])
  have h3 : 0 < ‖z - conj l‖ := by
    have := norm_sub_norm_le z (conj l)
    rw [norm_conj] at this; linarith
  rw [norm_blFactor hl, le_div_iff₀ h3]; linarith

/-- The quotient of the inner function by a finite Blaschke product, in the upper half-plane. -/
private theorem finite_quot (h : InnerData F L S) (Z : Finset ℂ) (hZ : ∀ l ∈ Z, l.im < 0) :
    ∃ f : ℂ → ℂ, (∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ f z) ∧ (∀ x : ℝ, ‖f x‖ ≤ 1) ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ * ∏ l ∈ Z, ‖blFactor l (-z)‖ ^ S l = ‖innerQuot F L (-z)‖ := by
  have hord : ∀ z, analyticOrderAt F z ≠ ⊤ := fun z => by rw [h.order]; simp
  obtain ⟨g, dg, -, hg⟩ := exists_divide h.diff Z hord
  simp only [h.order, ENat.toNat_natCast] at hg
  have hpole : ∀ l ∈ Z, ∀ z : ℂ, 0 ≤ z.im → ‖-z - conj l‖ ≠ 0 := fun l hl z hz =>
    norm_ne_zero_iff.2 fun h0 => by
      have h1 := congrArg Complex.im h0
      have h2 := hZ l hl
      simp at h1; linarith
  refine ⟨fun z => cexp (I * L * z) * (g (-z) * ∏ l ∈ Z, (-z - conj l) ^ S l) / F z,
    fun z hz => ?_, fun x => ?_, fun z hz => ?_⟩
  · have := h.ne z hz
    have h1 := h.diff z
    fun_prop (disch := assumption)
  · have h1 : ‖g (-x) * ∏ l ∈ Z, (-(x : ℂ) - conj l) ^ S l‖ = ‖F x‖ := by
      rw [← h.norm_neg_real, hg, norm_mul, norm_mul, mul_comm, norm_prod, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [norm_pow, norm_pow, ← ofReal_neg]
      congr 1
      have := normSq_sub_conj l (-x : ℝ)
      rw [ofReal_im, mul_zero, zero_mul, sub_zero] at this
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this).symm
    have h2 : (I * L * x : ℂ).re = 0 := by simp
    rw [norm_div, norm_mul, h1, norm_exp, h2, Real.exp_zero, one_mul]
    exact div_self_le_one _
  · rw [norm_div, norm_mul, norm_mul, innerQuot, norm_div, norm_mul, neg_neg, hg (-z), norm_mul,
      norm_prod, norm_prod, div_mul_eq_mul_div, show -I * L * -z = I * L * z by ring]
    rw [mul_assoc, mul_assoc ‖g (-z)‖, ← Finset.prod_mul_distrib, mul_comm ‖g (-z)‖]
    congr 3
    refine Finset.prod_congr rfl fun l hl => ?_
    have h1 : l ≠ 0 := by rintro rfl; simpa using hZ 0 hl
    rw [norm_pow, norm_pow, ← mul_pow, norm_blFactor h1, mul_div_cancel₀ _ (hpole l hl z hz)]

/-- The inner function is dominated by the finite partial products of the Blaschke product
(Phragmén-Lindelöf). -/
theorem norm_innerQuot_le_prod (h : InnerData F L S) (Z : Finset ℂ) {z : ℂ} (hz : z.im ≤ 0) :
    ‖innerQuot F L z‖ ≤ ∏ l ∈ Z, ‖blFactor l z‖ ^ S l := by
  classical
  wlog hZ : ∀ l ∈ Z, l.im < 0 generalizing Z
  · refine (this (Z.filter fun l => S l ≠ 0) fun l hl => h.low l (Finset.mem_filter.1 hl).2).trans
      (le_of_eq (Finset.prod_filter_of_ne fun l _ h1 h2 => h1 (by rw [h2, pow_zero])))
  obtain ⟨f, hd, hr, hf⟩ := finite_quot h Z hZ
  obtain ⟨C, hC0, hC⟩ := h.innerQuot_bounded
  -- boundedness of the quotient
  set R := ∑ l ∈ Z, 2 * ‖l‖
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := f)
    fun z hz => (hd z hz.2).continuousAt.continuousWithinAt
  have hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ max M (C * ∏ l ∈ Z, 3 ^ S l) := fun z hz => by
    rcases le_total ‖z‖ R with h1 | h1
    · exact (hM z ⟨by simpa using h1, hz⟩).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h2 : 1 ≤ (∏ l ∈ Z, ‖blFactor l (-z)‖ ^ S l) * ∏ l ∈ Z, (3 : ℝ) ^ S l := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.one_le_prod₀ fun l hl => ?_
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        have h3 : 2 * ‖l‖ ≤ ‖z‖ := le_trans
          (Finset.single_le_sum (f := fun l => 2 * ‖l‖) (fun _ _ => by positivity) hl) h1
        have := le_norm_blFactor (z := -z) (l := l) (by rintro rfl; simpa using hZ 0 hl)
          (by rwa [norm_neg])
        linarith
      calc ‖f z‖ ≤ ‖f z‖ * ((∏ l ∈ Z, ‖blFactor l (-z)‖ ^ S l) * ∏ l ∈ Z, (3 : ℝ) ^ S l) :=
            le_mul_of_one_le_right (norm_nonneg _) h2
        _ = ‖innerQuot F L (-z)‖ * ∏ l ∈ Z, (3 : ℝ) ^ S l := by rw [← mul_assoc, hf z hz]
        _ ≤ _ := by gcongr; exact hC _ (by simpa using hz)
  have h1 : DiffContOnCl ℂ f {z | 0 < z.im} := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_setOfPred_lt_im] at hz
    exact (hd z hz).differentiableWithinAt
  have h2 := norm_le_of_upper_half_plane h1 (N := 0)
    (C := max M (C * ∏ l ∈ Z, 3 ^ S l)) (fun z hz => by rw [pow_zero, mul_one]; exact hb z hz) hr
    (z := -z) (by simpa using hz)
  have h3 := hf (-z) (by simpa using hz)
  simp only [neg_neg] at h3
  rw [← h3]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => by positivity) h2

/-- The zeros satisfy the Blaschke condition. -/
theorem blaschkeSet (h : InnerData F L S) : BlaschkeSet S where
  low := h.low
  sum := by
    -- a point `-it` which is not a zero
    obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ F (-(t * I)) ≠ 0 := by
      have h1 : Tendsto (fun t : ℝ => F (-(t * I))) (𝓝[>] 0) (𝓝 (F 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have : Continuous fun t : ℝ => F (-(t * I)) := by have := h.diff.continuous; fun_prop
        simpa using this.tendsto 0
      have h2 := h1.eventually_ne (h.ne 0 (by simp))
      have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually_lt_const one_pos
      obtain ⟨t, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
      exact ⟨t, h6, h5.le, h4⟩
    set z₀ : ℂ := -(t * I)
    have hz₀ : z₀.im = -t := by simp [z₀]
    set u : ℂ → ℝ := fun l => (S l : ℝ) * (|l.im| / (1 + ‖l‖ ^ 2))
    have hp : 0 < ‖innerQuot F L z₀‖ := norm_pos_iff.2
      (div_ne_zero (mul_ne_zero (exp_ne_zero _) ht) (h.ne _ (by simp [hz₀, ht0.le])))
    refine summable_of_sum_le (c := -Real.log (‖innerQuot F L z₀‖ ^ 2) / (2 * t))
      (fun l => by positivity) fun Z => ?_
    have h1 : ∀ l, (‖blFactor l z₀‖ ^ S l) ^ 2 ≤ Real.exp (-(2 * t) * u l) := fun l => by
      by_cases hl : S l = 0
      · simp [u, hl]
      have hl0 := h.low l hl
      have hne : l ≠ 0 := by rintro rfl; simp at hl0
      have h2 : ‖z₀ - conj l‖ ≤ 1 + ‖l‖ := (norm_sub_le _ _).trans (by
        rw [norm_conj, norm_neg, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg ht0.le]; linarith)
      have h3 : 0 < ‖z₀ - conj l‖ := norm_pos_iff.2 fun h0 => by
        have := congrArg Complex.im h0
        rw [sub_im, hz₀, conj_im, zero_im] at this; linarith
      have h4 : ‖z₀ - conj l‖ ^ 2 ≤ 2 * (1 + ‖l‖ ^ 2) := by
        nlinarith [norm_nonneg l, sq_nonneg (1 - ‖l‖)]
      have h5 : ‖blFactor l z₀‖ ^ 2 ≤ 1 - 2 * t * (|l.im| / (1 + ‖l‖ ^ 2)) := by
        rw [norm_blFactor hne, div_pow, normSq_sub_conj, hz₀, sub_div, div_self (by positivity),
          abs_of_neg hl0, mul_div_assoc']
        refine sub_le_sub_left ?_ _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h4 (mul_nonneg ht0.le (neg_nonneg.2 hl0.le))
        nlinarith
      rw [← pow_mul, mul_comm, pow_mul]
      calc _ ≤ Real.exp (-(2 * t * (|l.im| / (1 + ‖l‖ ^ 2)))) ^ S l := by
            gcongr
            have := Real.add_one_le_exp (-(2 * t * (|l.im| / (1 + ‖l‖ ^ 2)))); linarith
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; simp only [u]; ring
    have h2 := h.norm_innerQuot_le_prod Z (z := z₀) (by rw [hz₀]; linarith)
    have h3 : ‖innerQuot F L z₀‖ ^ 2 ≤ Real.exp (-(2 * t) * ∑ l ∈ Z, u l) := by
      calc _ ≤ (∏ l ∈ Z, ‖blFactor l z₀‖ ^ S l) ^ 2 := by gcongr
        _ = ∏ l ∈ Z, (‖blFactor l z₀‖ ^ S l) ^ 2 := (Finset.prod_pow _ _ _).symm
        _ ≤ ∏ l ∈ Z, Real.exp (-(2 * t) * u l) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l _ => h1 l
        _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]
    have h4 := (Real.log_le_iff_le_exp (by positivity)).2 h3
    rw [le_div_iff₀ (by positivity)]; linarith
  fin R := by
    have h0 : F ≠ 0 := fun h0 => h.ne 0 (by simp) (congrFun h0 0)
    refine (finite_zeros_of_entire h.diff h0 (isCompact_closedBall (0 : ℂ) R)).subset fun z hz => ?_
    exact ⟨by simpa using hz.2, (h.apply_eq_zero_iff z).2 hz.1⟩

/-- `|I| ≤ |B|` in the lower half-plane. -/
theorem norm_innerQuot_le_blaschke (h : InnerData F L S) {z : ℂ} (hz : z.im ≤ 0) :
    ‖innerQuot F L z‖ ≤ ‖blaschke S z‖ := by
  refine ge_of_tendsto (hasProd_blaschke h.blaschkeSet (h.blaschkeSet.ne_conj hz)).norm
    (Eventually.of_forall fun Z => ?_)
  refine (h.norm_innerQuot_le_prod Z hz).trans (le_of_eq ?_)
  exact Finset.prod_congr rfl fun l _ => (norm_pow _ _).symm

end InnerData

end HalfLine
