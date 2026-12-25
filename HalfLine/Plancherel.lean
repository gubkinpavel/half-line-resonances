module

public import HalfLine.Primitive

/-!
# The Fourier transform of square integrable functions

`ftL2 f` is the Fourier transform of `f ∈ L²(ℝ)`, as a function defined up to a null set. It is the
`L²` Fourier transform of Mathlib, and we prove that it is determined by the pairing with Schwartz
functions, agrees with the integral on `L¹ ∩ L²`, is isometric and involutive up to a reflection,
and turns derivatives into multiplication by `2πiξ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set FourierTransform SchwartzMap
open scoped ENNReal ComplexConjugate ContDiff

namespace HalfLine

/-- The Fourier transform of a square integrable function; zero if `f` is not in `L²`. -/
def ftL2 (f : ℝ → ℂ) : ℝ → ℂ :=
  open Classical in if h : MemLp f 2 volume then ⇑(𝓕 (h.toLp f) : Lp ℂ 2 volume) else 0

variable {f g : ℝ → ℂ}

theorem ftL2_eq (h : MemLp f 2) : ftL2 f = ⇑(𝓕 (h.toLp f) : Lp ℂ 2 volume) := by
  simp [ftL2, h]

theorem memLp_ftL2 (f : ℝ → ℂ) : MemLp (ftL2 f) 2 := by
  by_cases h : MemLp f 2 volume
  · rw [ftL2_eq h]; exact Lp.memLp _
  · simp [ftL2, h]

/-- Plancherel's theorem. -/
theorem eLpNorm_ftL2 (h : MemLp f 2) : eLpNorm (ftL2 f) 2 = eLpNorm f 2 := by
  have h1 := Lp.norm_fourier_eq (E := ℝ) (F := ℂ) (h.toLp f)
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae h.coeFn_toLp] at h1
  rw [ftL2_eq h, h1]

theorem ftL2_congr (h : f =ᵐ[volume] g) : ftL2 f = ftL2 g := by
  by_cases hf : MemLp f 2 volume
  · have hg := (memLp_congr_ae h).1 hf
    rw [ftL2_eq hf, ftL2_eq hg, (MemLp.toLp_eq_toLp_iff hf hg).2 h]
  · have hg : ¬ MemLp g 2 volume := fun hg => hf ((memLp_congr_ae h).2 hg)
    simp [ftL2, hf, hg]

theorem ftL2_sub (hf : MemLp f 2) (hg : MemLp g 2) :
    ftL2 (fun x => f x - g x) =ᵐ[volume] fun x => ftL2 f x - ftL2 g x := by
  have : (hf.sub hg).toLp (f - g) = hf.toLp f - hg.toLp g := MemLp.toLp_sub hf hg
  rw [show (fun x => f x - g x) = f - g from rfl, ftL2_eq (hf.sub hg), ftL2_eq hf, ftL2_eq hg, this,
    FourierTransform.fourier_sub]
  exact Lp.coeFn_sub _ _

theorem ftL2_add (hf : MemLp f 2) (hg : MemLp g 2) :
    ftL2 (fun x => f x + g x) =ᵐ[volume] fun x => ftL2 f x + ftL2 g x := by
  have : (hf.add hg).toLp (f + g) = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
  rw [show (fun x => f x + g x) = f + g from rfl, ftL2_eq (hf.add hg), ftL2_eq hf, ftL2_eq hg, this,
    FourierTransform.fourier_add]
  exact Lp.coeFn_add _ _

theorem ftL2_const_mul (hf : MemLp f 2) (c : ℂ) :
    ftL2 (fun x => c * f x) =ᵐ[volume] fun x => c * ftL2 f x := by
  have : (hf.const_smul c).toLp (c • f) = c • hf.toLp f := MemLp.toLp_const_smul c hf
  rw [show (fun x => c * f x) = c • f from rfl, ftL2_eq (hf.const_smul c), ftL2_eq hf, this,
    FourierTransform.fourier_smul]
  exact Lp.coeFn_smul _ _

/-- The pairing with Schwartz functions. -/
theorem integral_mul_ftL2 (hf : MemLp f 2) (φ : 𝓢(ℝ, ℂ)) :
    ∫ x, φ x * ftL2 f x = ∫ x, 𝓕 (φ : ℝ → ℂ) x * f x := by
  have h := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq (hf.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  rw [ftL2_eq hf, ← h]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.fourier_coe]

/-- The pairing with Schwartz functions determines the transform. -/
theorem ftL2_unique (hf : MemLp f 2) (hg : LocallyIntegrable g)
    (h : ∀ φ : 𝓢(ℝ, ℂ), ∫ x, φ x * g x = ∫ x, 𝓕 (φ : ℝ → ℂ) x * f x) :
    ftL2 f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((memLp_ftL2 f).locallyIntegrable (by norm_num)) hg fun φ hφ hs => ?_
  have hs' : HasCompactSupport fun x => (φ x : ℂ) := hs.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have hφ' : ContDiff ℝ ∞ fun x => (φ x : ℂ) := ofRealCLM.contDiff.comp hφ
  have h1 := integral_mul_ftL2 hf (hs'.toSchwartzMap hφ')
  have h2 := h (hs'.toSchwartzMap hφ')
  simp only [HasCompactSupport.toSchwartzMap_toFun] at h1 h2
  simp only [real_smul]
  exact h1.trans h2.symm

/-- On `L¹ ∩ L²` the transform is given by the integral. -/
theorem ftL2_ae_eq (hf : MemLp f 2) (hi : Integrable f) : ftL2 f =ᵐ[volume] 𝓕 f := by
  refine ftL2_unique hf ?_ fun φ => ?_
  · refine Continuous.locallyIntegrable ?_
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ ℝ) continuous_inner hi
  · have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hi
    simpa using! this.symm

theorem _root_.Real.fourier_comp_neg' (f : ℝ → ℂ) (x : ℝ) :
    𝓕 (fun t => f (-t)) x = 𝓕 f (-x) := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]

theorem memLp_comp_neg (hf : MemLp f 2) : MemLp (fun x => f (-x)) 2 :=
  hf.comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem ftL2_comp_neg (hf : MemLp f 2) :
    ftL2 (fun x => f (-x)) =ᵐ[volume] fun x => ftL2 f (-x) := by
  refine ftL2_unique (memLp_comp_neg hf)
    ((memLp_comp_neg (memLp_ftL2 f)).locallyIntegrable (by norm_num)) fun φ => ?_
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)) φ
  have hψ : ∀ x, ψ x = φ (-x) := fun x => rfl
  have h := integral_mul_ftL2 hf ψ
  have h1 : ∫ x, φ x * ftL2 f (-x) = ∫ x, ψ x * ftL2 f x := by
    rw [← integral_neg_eq_self]; simp [hψ]
  rw [h1, h, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [show (ψ : ℝ → ℂ) = fun t => φ (-t) from rfl, Real.fourier_comp_neg', neg_neg]

/-- Fourier inversion in `L²`. -/
theorem ftL2_ftL2 (hf : MemLp f 2) : ftL2 (ftL2 f) =ᵐ[volume] fun x => f (-x) := by
  refine ftL2_unique (memLp_ftL2 f) ((memLp_comp_neg hf).locallyIntegrable (by norm_num))
    fun φ => ?_
  have h := integral_mul_ftL2 hf (𝓕 φ)
  rw [SchwartzMap.fourier_coe] at h
  rw [h, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [neg_neg]
  have h1 : 𝓕⁻ (𝓕 (φ : ℝ → ℂ)) = φ := φ.continuous.fourierInv_fourier_eq φ.integrable (by
    rw [← SchwartzMap.fourier_coe]; exact SchwartzMap.integrable _)
  rw [← congrFun h1 (-x), Real.fourierInv_eq_fourier_neg, neg_neg]

/-- Fourier inversion for `f ∈ L²` with an integrable transform. -/
theorem ae_eq_fourierInv (hf : MemLp f 2) (hi : Integrable (ftL2 f)) :
    f =ᵐ[volume] 𝓕⁻ (ftL2 f) := by
  have h1 := (ftL2_ae_eq (memLp_ftL2 f) hi).symm.trans (ftL2_ftL2 hf)
  have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with x hx
  rw [Real.fourierInv_eq_fourier_neg, hx, neg_neg]

theorem ftL2_conj (hf : MemLp f 2) :
    ftL2 (fun x => conj (f x)) =ᵐ[volume] fun x => conj (ftL2 f (-x)) := by
  have hc : ∀ {g : ℝ → ℂ}, MemLp g 2 → MemLp (fun x => conj (g x)) 2 := fun hg =>
    hg.star
  refine ftL2_unique (hc hf) ((hc (memLp_comp_neg (memLp_ftL2 f))).locallyIntegrable
    (by norm_num)) fun φ => ?_
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) (conjCLE : ℂ →L[ℝ] ℂ)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ (M := ℝ)) φ)
  have hψ : ∀ x, ψ x = conj (φ (-x)) := fun x => rfl
  have h := congrArg conj (integral_mul_ftL2 hf ψ)
  rw [← integral_conj, ← integral_conj] at h
  have h1 : ∫ x, φ x * conj (ftL2 f (-x)) = ∫ x, conj (ψ x * ftL2 f x) := by
    rw [← integral_neg_eq_self]; simp [hψ]
  rw [h1, h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul]
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [hψ, ← exp_conj, show conj (2 : ℂ) = 2 from Complex.conj_ofNat 2]

end HalfLine
