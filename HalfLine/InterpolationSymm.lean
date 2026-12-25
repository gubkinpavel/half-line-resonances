module

public import HalfLine.Interpolation

/-!
# Symmetrization in Section 5.2

The union of `Λ` and `-conj Λ`, the operation `g ↦ (g(z) - conj g(-conj z)) / 2`, and the pointwise
bound for a function of `PW([-τ,τ])` with a small `L²` norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate

namespace HalfLine

namespace Hormander

/-- The union of `S` and `-conj S`, with the larger multiplicity at each point. -/
def symmSet (S : ℂ → ℕ) (z : ℂ) : ℕ := max (S z) (S (-conj z))

theorem symmSet_symm (S : ℂ → ℕ) (z : ℂ) : symmSet S (-conj z) = symmSet S z := by
  simp [symmSet, max_comm]

theorem norm_neg_conj (z : ℂ) : ‖-conj z‖ = ‖z‖ := by rw [norm_neg, RCLike.norm_conj]

theorem symmSet_cases {S : ℂ → ℕ} {z : ℂ} (h : symmSet S z ≠ 0) : S z ≠ 0 ∨ S (-conj z) ≠ 0 := by
  by_contra! h'
  exact h (by simp [symmSet, h'])

theorem symmSet_low {S : ℂ → ℕ} (hS : InLowerHalfPlane S) : InLowerHalfPlane (symmSet S) :=
  fun z hz => by
    rcases symmSet_cases hz with h | h
    · exact hS z h
    · simpa using hS _ h

theorem symmSet_strip {S : ℂ → ℕ} {c : ℝ} (hS : OutsideLogStrip S c) :
    OutsideLogStrip (symmSet S) c := fun z hz => by
  rcases symmSet_cases hz with h | h
  · exact hS z h
  · have := hS _ h
    rw [norm_neg_conj] at this
    simpa using this

theorem poissonSup_symmSet {S : ℂ → ℕ} (hD : poissonSup S < ⊤) : poissonSup (symmSet S) < ⊤ := by
  refine lt_of_le_of_lt (iSup_le fun x => ?_) (ENNReal.add_lt_top.2 ⟨hD, hD⟩)
  have h1 : poisson (symmSet S) x ≤ poisson S x + poisson S (-x) := by
    let e : ℂ ≃ ℂ := ⟨fun z => -conj z, fun z => -conj z, fun z => by simp, fun z => by simp⟩
    have h2 : poisson S (-x) = ∑' z : ℂ, (S (-conj z) : ℝ≥0∞) *
        ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) := by
      rw [poisson, ← e.tsum_eq]
      refine tsum_congr fun z => ?_
      have h3 : ‖((-x : ℝ) : ℂ) - e z‖ = ‖(x : ℂ) - z‖ := by
        rw [← norm_neg_conj ((x : ℂ) - z)]
        congr 1
        simp [e]; ring
      rw [h3]
      simp [e]
    rw [h2, poisson, poisson, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    rw [← add_mul]
    gcongr
    have : symmSet S z ≤ S z + S (-conj z) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    exact_mod_cast this
  exact h1.trans (add_le_add (le_iSup (poisson S) x) (le_iSup (poisson S) (-x)))

/-- The transformation `g(z) ↦ conj g(-conj z)` does not decrease the order of a zero. -/
theorem order_neg_conj_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    analyticOrderAt f (-conj z) ≤ analyticOrderAt (fun w => conj (f (-conj w))) z := by
  have hd : Differentiable ℂ fun w => conj (f (-conj w)) := fun w => by
    have h2 : DifferentiableAt ℂ (fun w => f (-w)) (conj w) := (hf.comp differentiable_neg) _
    simpa [Function.comp_def] using h2.conj_conj
  refine ENat.forall_natCast_le_iff_le.1 fun n hn => ?_
  rw [natCast_le_analyticOrderAt (hf.analyticAt _)] at hn
  rw [natCast_le_analyticOrderAt (hd.analyticAt _)]
  obtain ⟨g, hg, hgf⟩ := hn
  have hc : Continuous fun w : ℂ => -conj w := by fun_prop
  have ht : Tendsto (fun w : ℂ => -conj w) (𝓝 z) (𝓝 (-conj z)) := hc.tendsto z
  refine ⟨fun w => (-1) ^ n * conj (g (-conj w)), ?_, ?_⟩
  · have h1 : ∀ᶠ w in 𝓝 (-conj z), DifferentiableAt ℂ g w := hg.eventually_analyticAt.mono
      fun w hw => hw.differentiableAt
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ht.eventually h1] with w hw
    refine DifferentiableAt.const_mul ?_ _
    have h2 : DifferentiableAt ℂ (fun w => g (-w)) (conj w) :=
      DifferentiableAt.comp (conj w) hw differentiable_neg.differentiableAt
    simpa [Function.comp_def] using h2.conj_conj
  · filter_upwards [ht.eventually hgf] with w hw
    rw [hw]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, map_neg, conj_conj]
    rw [← mul_assoc, ← mul_pow]
    congr 2; ring

variable {g : ℂ → ℂ} {a b τ : ℝ}

theorem isPaleyWiener_const_mul (h : IsPaleyWiener g a b) (c : ℂ) :
    IsPaleyWiener (fun z => c * g z) a b := by
  obtain ⟨γ, hγ, hG⟩ := h
  refine ⟨fun t => c * γ t, hγ.const_mul c, fun z => ?_⟩
  beta_reduce
  rw [hG, ← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

theorem isPaleyWiener_add {f : ℂ → ℂ} (hab : a ≤ b) (hf : IsPaleyWiener f a b)
    (hg : IsPaleyWiener g a b) : IsPaleyWiener (fun z => f z + g z) a b := by
  obtain ⟨γ, hγ, hG⟩ := hg
  obtain ⟨φ, hφ, hF⟩ := hf
  refine ⟨fun t => φ t + γ t, hφ.add hγ, fun z => ?_⟩
  have hi : ∀ {γ : ℝ → ℂ}, MemLp γ 2 (volume.restrict (Icc a b)) →
      IntervalIntegrable (fun t => γ t * cexp (I * t * z)) volume a b := fun h => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (integrableOn_pw h).mul_continuousOn (Continuous.continuousOn (by fun_prop)) isCompact_Icc
  beta_reduce
  rw [hF, hG, ← intervalIntegral.integral_add (hi hφ) (hi hγ)]
  simp only [add_mul]

/-- The density of `conj g(-conj z)` is the conjugate of the density of `g`. -/
theorem isPaleyWiener_neg_conj (h : IsPaleyWiener g a b) :
    IsPaleyWiener (fun z => conj (g (-conj z))) a b := by
  obtain ⟨γ, hγ, hG⟩ := h
  refine ⟨fun t => conj (γ t), hγ.star, fun z => ?_⟩
  beta_reduce
  rw [hG, intervalIntegral, intervalIntegral, map_sub, ← integral_conj, ← integral_conj]
  simp only [map_mul, ← exp_conj, map_neg, conj_I, conj_ofReal, conj_conj]
  simp only [neg_mul, mul_neg, neg_neg]

/-- The Cauchy-Schwarz bound `|g(z)| ≤ √(τη) e^{τ|Im z|}` for `g ∈ PW([-τ,τ])`, `‖g‖² ≤ η`. -/
theorem norm_le_of_paleyWiener (hτ : 0 < τ) {η : ℝ} (h : IsPaleyWiener g (-τ) τ)
    (h2 : ∫ x : ℝ, ‖g x‖ ^ 2 ≤ η) (z : ℂ) : ‖g z‖ ≤ √(τ * η) * Real.exp (τ * |z.im|) := by
  obtain ⟨γ, hγ, hG⟩ := h
  have hab : -τ ≤ τ := by linarith
  have h3 := norm_pw_le hab (integrableOn_pw hγ) z
  rw [← hG, max_eq_mul_abs τ _ hτ.le] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  apply Real.le_sqrt_of_sq_le
  set m := ∫ t in Icc (-τ) τ, ‖γ t‖
  have i1 : Integrable (fun t => ‖γ t‖) (volume.restrict (Icc (-τ) τ)) := (integrableOn_pw hγ).norm
  have i2 : Integrable (fun t => ‖γ t‖ ^ 2) (volume.restrict (Icc (-τ) τ)) :=
    (memLp_two_iff_integrable_sq_norm hγ.aestronglyMeasurable).1 hγ
  have h4 : 2 * Real.pi * ∫ t in Icc (-τ) τ, ‖γ t‖ ^ 2 ≤ η := by
    have h5 := integral_norm_sq_paleyWiener hab hγ
    simp only [← hG] at h5
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h5
    linarith
  have h6 : 0 ≤ ∫ t in Icc (-τ) τ, (‖γ t‖ - m / (2 * τ)) ^ 2 := by positivity
  have h7 : ∫ t in Icc (-τ) τ, (‖γ t‖ - m / (2 * τ)) ^ 2 =
      (∫ t in Icc (-τ) τ, ‖γ t‖ ^ 2) - m ^ 2 / (2 * τ) := by
    have e : ∀ t, (‖γ t‖ - m / (2 * τ)) ^ 2 =
        ‖γ t‖ ^ 2 - m / τ * ‖γ t‖ + (m / (2 * τ)) ^ 2 := fun t => by field_simp; ring
    simp only [e]
    have i3 : Integrable (fun _ : ℝ => (m / (2 * τ)) ^ 2) (volume.restrict (Icc (-τ) τ)) :=
      integrable_const _
    have i4 : Integrable (fun t => ‖γ t‖ ^ 2 - m / τ * ‖γ t‖) (volume.restrict (Icc (-τ) τ)) :=
      i2.sub (i1.const_mul _)
    rw [integral_add i4 i3, integral_sub i2 (i1.const_mul _),
      integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
    change _ - m / τ * m + _ = _
    field_simp; ring
  rw [h7, sub_nonneg, div_le_iff₀ (by positivity)] at h6
  have h8 : 0 ≤ ∫ t in Icc (-τ) τ, ‖γ t‖ ^ 2 := by positivity
  have h9 := Real.pi_gt_three
  calc m ^ 2 ≤ (∫ t in Icc (-τ) τ, ‖γ t‖ ^ 2) * (2 * τ) := h6
    _ ≤ (2 * Real.pi * ∫ t in Icc (-τ) τ, ‖γ t‖ ^ 2) * τ := by nlinarith [mul_nonneg h8 hτ.le]
    _ ≤ η * τ := by gcongr
    _ = _ := mul_comm _ _

end Hormander

end HalfLine
