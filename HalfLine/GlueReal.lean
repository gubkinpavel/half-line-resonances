module

public import Mathlib

/-!
# Gluing along the real line

By Morera's theorem, a continuous function on `ℂ` which is analytic off the real line is entire.
Consequently two functions analytic in the upper and lower half-planes, continuous up to the real
line and equal there, form one entire function. We also record Liouville's theorem in the form of
the Schwarz reflection principle.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace HalfLine

/-- Morera's theorem for functions analytic off the real line. -/
theorem differentiable_of_off_real {f : ℂ → ℂ} (hc : Continuous f)
    (hd : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ f z) : Differentiable ℂ f := by
  have hcons : ∀ (x₁ x₂ a b : ℝ), (∫ x : ℝ in x₁..x₂, f (x + a * I)) -
      (∫ x : ℝ in x₁..x₂, f (x + b * I)) + I * (∫ y : ℝ in a..b, f (x₂ + y * I)) -
      I * (∫ y : ℝ in a..b, f (x₁ + y * I)) = 0 := by
    intro x₁ x₂
    have h0 : ∀ a b : ℝ, (a = 0 ∨ b = 0) → (∫ x : ℝ in x₁..x₂, f (x + a * I)) -
        (∫ x : ℝ in x₁..x₂, f (x + b * I)) + I * (∫ y : ℝ in a..b, f (x₂ + y * I)) -
        I * (∫ y : ℝ in a..b, f (x₁ + y * I)) = 0 := by
      intro a b hab
      have h1 := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
        (x₁ + a * I) (x₂ + b * I) hc.continuousOn fun z hz => ?_
      · simpa using h1
      · refine (hd z fun h => ?_).differentiableWithinAt
        have h2 := hz.2
        simp only [mem_preimage, add_im, ofReal_im, mul_im, I_im, I_re, mul_one, mul_zero, zero_add,
          add_zero, ofReal_re, h, mem_Ioo] at h2
        rcases hab with rfl | rfl
        · rcases le_total 0 b with hb | hb <;> simp [hb] at h2
        · rcases le_total 0 a with hb | hb <;> simp [hb] at h2
    intro a b
    have i1 : ∀ x : ℝ, ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => f (x + y * I))
        MeasureTheory.volume a b := fun x a b => (hc.comp (by fun_prop)).intervalIntegrable _ _
    have h1 := h0 a 0 (Or.inr rfl)
    have h2 := h0 0 b (Or.inl rfl)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (i1 x₁ a 0) (i1 x₁ 0 b)
    have h4 := intervalIntegral.integral_add_adjacent_intervals (i1 x₂ a 0) (i1 x₂ 0 b)
    rw [← h3, ← h4]
    linear_combination h1 + h2
  intro z
  have h1 : IsConservativeOn f (Metric.ball z 1) := by
    intro u v _
    rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
    simpa using hcons u.re v.re u.im v.im
  have h2 := (h1.isExactOn_ball hc.continuousOn).differentiableOn Metric.isOpen_ball
  exact h2.differentiableAt (Metric.ball_mem_nhds z one_pos)

/-- Gluing of two functions along the real line. -/
theorem differentiable_glue_real {f g : ℂ → ℂ} (hf : ContinuousOn f {z | 0 ≤ z.im})
    (hg : ContinuousOn g {z | z.im ≤ 0}) (hf' : DifferentiableOn ℂ f {z | 0 < z.im})
    (hg' : DifferentiableOn ℂ g {z | z.im < 0}) (h : ∀ x : ℝ, f x = g x) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z : ℂ, 0 ≤ z.im → F z = f z) ∧
      ∀ z : ℂ, z.im ≤ 0 → F z = g z := by
  classical
  have h0 : ∀ z : ℂ, z.im = 0 → f z = g z := fun z hz => by
    have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
    rw [this]; exact h _
  set F : ℂ → ℂ := fun z => if 0 ≤ z.im then f z else g z with hF
  have e1 : ∀ z : ℂ, 0 ≤ z.im → F z = f z := fun z hz => by simp [hF, hz]
  have e2 : ∀ z : ℂ, z.im ≤ 0 → F z = g z := fun z hz => by
    by_cases h1 : 0 ≤ z.im
    · rw [e1 z h1]; exact h0 z (le_antisymm hz h1)
    · simp [hF, h1]
  refine ⟨F, differentiable_of_off_real ?_ fun z hz => ?_, e1, e2⟩
  · have c1 : ContinuousOn F {z : ℂ | 0 ≤ z.im} := hf.congr fun z hz => e1 z hz
    have c2 : ContinuousOn F {z : ℂ | z.im ≤ 0} := hg.congr fun z hz => e2 z hz
    have c3 := c1.union_of_isClosed c2 (isClosed_le continuous_const continuous_im)
      (isClosed_le continuous_im continuous_const)
    rw [← continuousOn_univ]
    exact c3.mono fun z _ => le_total 0 z.im
  · rcases lt_or_gt_of_ne hz with h1 | h1
    · have ho : {z : ℂ | z.im < 0} ∈ 𝓝 z := (isOpen_lt continuous_im continuous_const).mem_nhds h1
      refine (hg'.differentiableAt ho).congr_of_eventuallyEq ?_
      filter_upwards [ho] with w hw using e2 w (le_of_lt hw)
    · have ho : {z : ℂ | 0 < z.im} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_im).mem_nhds h1
      refine (hf'.differentiableAt ho).congr_of_eventuallyEq ?_
      filter_upwards [ho] with w hw using e1 w (le_of_lt hw)

/-- The reflection principle with Liouville's theorem: a function in the closed upper half-plane,
bounded, real on the real line and tending to one at infinity, is equal to one. -/
theorem eq_one_of_real {f : ℂ → ℂ} (hf : ContinuousOn f {z | 0 ≤ z.im})
    (hf' : DifferentiableOn ℂ f {z | 0 < z.im}) (hr : ∀ x : ℝ, (f x).im = 0)
    (h1 : Tendsto f (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 1)) {z : ℂ} (hz : 0 ≤ z.im) :
    f z = 1 := by
  have hconj : ∀ z : ℂ, (conj z).im = -z.im := conj_im
  have b1 : ContinuousOn (fun z => conj (f (conj z))) {z | z.im ≤ 0} := by
    refine continuous_conj.comp_continuousOn (hf.comp continuous_conj.continuousOn fun z hz => ?_)
    have hz' : z.im ≤ 0 := hz
    show 0 ≤ (conj z).im
    rw [hconj]; linarith
  have b2 : DifferentiableOn ℂ (fun z => conj (f (conj z))) {z | z.im < 0} := by
    intro z hz
    have hz' : z.im < 0 := hz
    have ho : {z : ℂ | 0 < z.im} ∈ 𝓝 (conj z) :=
      (isOpen_lt continuous_const continuous_im).mem_nhds (by
        show 0 < (conj z).im
        rw [hconj]; linarith)
    have h2 := (hf'.differentiableAt ho).conj_conj
    rw [conj_conj] at h2
    exact h2.differentiableWithinAt
  have b3 : ∀ x : ℝ, f x = conj (f (conj (x : ℂ))) := fun x => by
    rw [conj_ofReal]; exact (conj_eq_iff_im.2 (hr x)).symm
  obtain ⟨F, hF, e1, e2⟩ := differentiable_glue_real hf b1 hf' b2 b3
  have h2 : Tendsto F (cocompact ℂ) (𝓝 1) := by
    have a1 : Tendsto F (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 1) :=
      h1.congr' (mem_inf_of_right fun z hz => (e1 z hz).symm)
    have a2 : Tendsto F (cocompact ℂ ⊓ 𝓟 {z | z.im ≤ 0}) (𝓝 1) := by
      have a3 : Tendsto (fun z : ℂ => conj z) (cocompact ℂ ⊓ 𝓟 {z | z.im ≤ 0})
          (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) := by
        refine tendsto_inf.2 ⟨?_, ?_⟩
        · exact (conjCLE.toHomeomorph.isClosedEmbedding.tendsto_cocompact).mono_left inf_le_left
        · refine tendsto_principal.2 (mem_inf_of_right fun z hz => ?_)
          have hz' : z.im ≤ 0 := hz
          show 0 ≤ (conj z).im
          rw [hconj]; linarith
      have a4 := (continuous_conj.tendsto 1).comp (h1.comp a3)
      rw [map_one] at a4
      exact a4.congr' (mem_inf_of_right fun z hz => (e2 z hz).symm)
    have a5 := a1.sup a2
    rwa [← inf_sup_left, sup_principal, show {z : ℂ | 0 ≤ z.im} ∪ {z | z.im ≤ 0} = univ from
      eq_univ_of_forall fun z => le_total 0 z.im, principal_univ, inf_top_eq] at a5
  rw [← e1 z hz]
  exact hF.apply_eq_of_tendsto_cocompact z h2

end HalfLine
