module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Zeros of entire functions

Finiteness of the set of zeros in a compact set, the symmetry of the multiplicities, and the
construction of an entire function from a meromorphic function without zeros and poles.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace HalfLine

/-- An entire function that is not identically zero has finitely many zeros in a compact set. -/
theorem finite_zeros_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : {z ∈ K | f z = 0}.Finite := by
  by_contra h
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hK (fun z hz => hz.1)
  have h1 : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  refine h0 (h1.eq_of_frequently_eq (g := 0) (fun _ _ => analyticAt_const) (z₀ := z) ?_)
  exact (accPt_iff_frequently_nhdsNE.1 hz).mono fun w hw => hw.2

/-- The order of a zero is preserved by the symmetry `f(-conj z) = conj (f z)`. -/
theorem analyticOrderAt_neg_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ z, f (-conj z) = conj (f z)) (z : ℂ) :
    analyticOrderAt f (-conj z) = analyticOrderAt f z := by
  have hle : ∀ z, analyticOrderAt f z ≤ analyticOrderAt f (-conj z) := by
    intro z
    refine ENat.forall_natCast_le_iff_le.1 fun n hn => ?_
    rw [natCast_le_analyticOrderAt (hf.analyticAt _)] at hn ⊢
    obtain ⟨g, hg, hgf⟩ := hn
    have hc : Continuous fun w : ℂ => -conj w := by fun_prop
    have ht : Tendsto (fun w : ℂ => -conj w) (𝓝 (-conj z)) (𝓝 z) := by
      simpa using hc.tendsto (-conj z)
    refine ⟨fun w => (-1) ^ n * conj (g (-conj w)), ?_, ?_⟩
    · have h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := hg.eventually_analyticAt.mono
        fun w hw => hw.differentiableAt
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [ht.eventually h1] with w hw
      refine DifferentiableAt.const_mul ?_ _
      have h2 : DifferentiableAt ℂ (fun w => g (-w)) (conj w) :=
        DifferentiableAt.comp (conj w) hw differentiable_neg.differentiableAt
      have h3 := h2.conj_conj
      simpa [Function.comp_def] using h3
    · filter_upwards [ht.eventually hgf] with w hw
      have h1 : f w = conj (f (-conj w)) := by rw [h]; simp
      rw [h1, hw]
      simp only [smul_eq_mul, map_mul, map_pow, map_sub, map_neg, conj_conj]
      rw [← mul_assoc, ← mul_pow]
      congr 2; ring
  refine le_antisymm ?_ (hle z)
  simpa using hle (-conj z)

variable {V : ℝ → ℝ} {S : ℂ → ℕ}

/-- The order of a zero of `f(-z)`. -/
theorem analyticOrderAt_comp_neg_eq (f : ℂ → ℂ) (z : ℂ) :
    analyticOrderAt (fun w => f (-w)) z = analyticOrderAt f (-z) :=
  analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun w => -w) (by fun_prop) (by simp)

/-- A meromorphic function without zeros and poles is, after changing its values on a discrete set,
an entire function without zeros. -/
theorem exists_entire_of_order_zero {N : ℂ → ℂ} (hN : ∀ z, MeromorphicAt N z)
    (h0 : ∀ z, meromorphicOrderAt N z = 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, h z ≠ 0) ∧ ∀ z, h =ᶠ[𝓝[≠] z] N := by
  have hm : MeromorphicOn N univ := fun z _ => hN z
  have h1 := meromorphicNFOn_toMeromorphicNFOn N univ
  have h2 : ∀ z, meromorphicOrderAt (toMeromorphicNFOn N univ) z = 0 := fun z => by
    rw [meromorphicOrderAt_toMeromorphicNFOn hm (mem_univ z), h0]
  refine ⟨toMeromorphicNFOn N univ, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · exact ((h1 (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.1 (h2 z).ge).differentiableAt
  · exact (h1 (mem_univ z)).meromorphicOrderAt_eq_zero_iff.1 (h2 z)
  · exact hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)

/-- Two continuous functions which agree near a point agree at the point. -/
theorem eq_of_eventuallyEq_punctured {f g : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) (h : f =ᶠ[𝓝[≠] z] g) : f z = g z :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h

/-- Entire functions which agree on the real line are equal. -/
theorem eq_of_eq_on_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, f x = g x) : f = g := by
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (hf.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) ?_
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_ofReal.tendsto (0 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ofReal_ne_zero.2 hx
  exact h1.frequently (Eventually.of_forall h).frequently

end HalfLine
