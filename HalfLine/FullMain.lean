module

public import HalfLine.ReconstructZero
public import HalfLine.Uniqueness

/-!
# Theorem 1.1

The criterion follows from the necessity part (`HalfLine.FullNecessity`) and from the reconstruction
(`HalfLine.ReconstructZero`). The numbers `ℓ`, `m`, `β` are determined by the multiset, and the
quotient of two Jost functions with the same resonances is equal to one by the reflection principle
and Liouville's theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal ComplexConjugate

namespace HalfLine

variable {S : ℂ → ℕ} {q q' : ℝ → ℝ}

theorem eq_zero_of_integrable_const {c : ℝ} (h : Integrable fun _ : ℝ => c) : c = 0 := by
  simpa [integrable_const_iff, isFiniteMeasure_iff] using h

/-- The numbers `ℓ`, `m`, `β` in Theorem 1.1 are determined by the multiset. -/
theorem phaseCondition_unique {ℓ ℓ₀ β β₀ : ℝ} {m m₀ : ℕ} (h : PhaseCondition (phaseQ S m ℓ) β)
    (h₀ : PhaseCondition (phaseQ S m₀ ℓ₀) β₀) : ℓ = ℓ₀ ∧ m = m₀ ∧ β = β₀ := by
  have hi : Integrable fun x : ℝ => ((m : ℝ) - m₀) * (1 + x ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  have e : ∀ x : ℝ, phaseQ S m ℓ x - phaseQ S m₀ ℓ₀ x =
      ((m : ℝ) - m₀) * (1 + x ^ 2)⁻¹ + (ℓ₀ - ℓ) := fun x => by
    simp only [phaseQ]; ring
  have hℓ : ℓ = ℓ₀ := by
    have h1 := ((h.integrable.sub h₀.integrable).sub hi).congr (g := fun _ => ℓ₀ - ℓ)
      (Eventually.of_forall fun x => by simp only [Pi.sub_apply, e]; ring)
    linarith [eq_zero_of_integrable_const h1]
  subst hℓ
  have hm : m = m₀ := by
    have h1 := integral_sub h.integrable h₀.integrable
    rw [h.integral_eq_zero, h₀.integral_eq_zero] at h1
    simp only [e, sub_self, add_zero] at h1
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right Real.pi_ne_zero
    exact_mod_cast sub_eq_zero.1 h2
  subst hm
  refine ⟨rfl, rfl, ?_⟩
  have h1 : MemLp (fun _ : ℝ => β₀ - β) 2 := (h.2.sub h₀.2).ae_eq
    (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have h2 := (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).1 h1
  linarith [pow_eq_zero_iff two_ne_zero |>.1 (eq_zero_of_integrable_const h2)]

theorem supportEnd_pos (hq : IsPotential q) (hS : HasResonanceSet q S) (hne : ∃ z, S z ≠ 0) :
    0 < supportEnd q := by
  refine lt_of_le_of_ne (supportEnd_nonneg q) fun h => ?_
  obtain ⟨z, hz⟩ := hne
  have h1 := jost_eq_one_of_supportEnd hq h.symm
  have h2 := resonance_order hS (resonance_low hS z hz)
  rw [(jostFunction_spec_main q hq).1.analyticAt z |>.analyticOrderAt_eq_zero.2 (by
    rw [h1]; exact one_ne_zero)] at h2
  exact hz (by exact_mod_cast h2.symm)

/-- `w(z) → 1` in the closed upper half-plane. -/
theorem tendsto_jost_one (hq : IsPotential q) :
    Tendsto (jostFunction q) (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 1) := by
  have hL : 0 ≤ 2 * supportEnd q := by have := supportEnd_nonneg q; positivity
  obtain ⟨C, hC0, hC⟩ := norm_sub_one_le_of_pw hL (jost_pw hq)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun z : ℂ => C / ‖z‖) (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 0) :=
    (tendsto_norm_cocompact_atTop.const_div_atTop C).mono_left inf_le_left
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ h1
  have h2 : ∀ᶠ z in cocompact ℂ, 1 ≤ ‖z‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [mem_inf_of_left h2, mem_inf_of_right (mem_principal_self _)] with z hz hz'
  have hz'' : 0 ≤ z.im := hz'
  have h3 := hC z
  rw [max_eq_left (by linarith), mul_zero, Real.exp_zero, mul_one] at h3
  have hz1 : (1 : ℝ) ≤ ‖z‖ := hz
  rw [le_div_iff₀ (by linarith)]; linarith

/-- Uniqueness of the Jost function if it does not vanish at the origin: the quotient `w₁/w₂` is
real on the real line and tends to one at infinity. -/
theorem jost_eq_of_ne_zero (hq : IsPotential q) (hE : NoEigenvalues q)
    (h0 : jostFunction q 0 ≠ 0) (hS : HasResonanceSet q S) (hq' : IsPotential q')
    (hE' : NoEigenvalues q') (h0' : jostFunction q' 0 ≠ 0) (hS' : HasResonanceSet q' S)
    (hℓ : supportEnd q = supportEnd q') : jostFunction q = jostFunction q' := by
  set w := jostFunction q
  set w' := jostFunction q'
  have dw : Differentiable ℂ w := (jostFunction_spec_main q hq).1
  have dw' : Differentiable ℂ w' := (jostFunction_spec_main q' hq').1
  have hn : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0 := fun z hz => jost_ne_zero_of_im_nonneg hq hE h0 hz
  have hn' : ∀ z : ℂ, 0 ≤ z.im → w' z ≠ 0 := fun z hz => jost_ne_zero_of_im_nonneg hq' hE' h0' hz
  have hc : ∀ x : ℝ, w (-x) = conj (w x) := fun x => by simpa using jost_symm hq x
  have hc' : ∀ x : ℝ, w' (-x) = conj (w' x) := fun x => by simpa using jost_symm hq' x
  have hreal : ∀ x : ℝ, (w x / w' x).im = 0 := by
    intro x
    have h1 : w x = _ := jost_eq_blaschke hq hE h0 hS (z := x) (by simp)
    have h2 : w' x = _ := jost_eq_blaschke hq' hE' h0' hS' (z := x) (by simp)
    rw [← hℓ] at h2
    rw [show jostFunction q (-x) = conj (w x) from hc x] at h1
    rw [show jostFunction q' (-x) = conj (w' x) from hc' x] at h2
    have hx' := hn' x (by simp)
    have hx'' : conj (w' x) ≠ 0 := (map_ne_zero _).2 hx'
    refine conj_eq_iff_im.1 ?_
    rw [map_div₀, div_eq_div_iff hx'' hx']
    linear_combination conj (w x) * h2 - conj (w' x) * h1
  have hlim : Tendsto (fun z => w z / w' z) (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 1) := by
    have h1 := (tendsto_jost_one hq).div (tendsto_jost_one hq') one_ne_zero
    rw [div_one] at h1
    exact h1
  refine entire_eq_of_eq_on_real dw dw' fun x => ?_
  have h1 := eq_one_of_real (f := fun z => w z / w' z)
    (dw.continuous.continuousOn.div dw'.continuous.continuousOn fun z hz => hn' z hz)
    (dw.differentiableOn.div dw'.differentiableOn fun z hz => hn' z (le_of_lt hz)) hreal hlim
    (z := x) (by simp)
  exact (div_eq_one_iff_eq (hn' x (by simp))).1 h1

/-- Uniqueness of the Jost function in Theorem 1.1. -/
theorem jost_eq_of_resonances (hq : IsPotential q) (hE : NoEigenvalues q)
    (hS : HasResonanceSet q S) (hq' : IsPotential q') (hE' : NoEigenvalues q')
    (hS' : HasResonanceSet q' S) : jostFunction q = jostFunction q' := by
  obtain ⟨m, hm, ho, hP⟩ := phaseCondition_resonances hq hE hS
  obtain ⟨m', hm', ho', hP'⟩ := phaseCondition_resonances hq' hE' hS'
  obtain ⟨hℓ, rfl, -⟩ := phaseCondition_unique hP hP'
  have dw : Differentiable ℂ (jostFunction q) := (jostFunction_spec_main q hq).1
  have dw' : Differentiable ℂ (jostFunction q') := (jostFunction_spec_main q' hq').1
  by_cases h0 : jostFunction q 0 = 0
  · have h0' : jostFunction q' 0 = 0 := by
      rw [← (dw'.analyticAt 0).analyticOrderAt_ne_zero, ho', ← ho]
      exact (dw.analyticAt 0).analyticOrderAt_ne_zero.2 h0
    obtain ⟨p, a1, a2, a3, a4, a5, a6, -⟩ := exists_remove_zero hq hE h0 hS
    obtain ⟨p', b1, b2, b3, b4, b5, b6, -⟩ := exists_remove_zero hq' hE' h0' hS'
    have h1 := jost_eq_of_ne_zero a1 a2 a4 a6 b1 b2 b4 b6 (by rw [a3, b3, hℓ])
    refine entire_eq_of_eq_on_real dw dw' fun x => ?_
    have hx : (x : ℂ) + I ≠ 0 := fun e => by have := congrArg im e; simp at this
    refine mul_left_cancel₀ hx ?_
    rw [← a5, ← b5, h1]
  · have h0' : jostFunction q' 0 ≠ 0 := by
      rw [← (dw'.analyticAt 0).analyticOrderAt_eq_zero, ho', ← ho]
      exact (dw.analyticAt 0).analyticOrderAt_eq_zero.2 h0
    exact jost_eq_of_ne_zero hq hE h0 hS hq' hE' h0' hS' hℓ

/-- **Theorem 1.1**, criterion. -/
theorem full_iff_main (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S)
    (hne : ∃ z, S z ≠ 0) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ HasResonanceSet q S) ↔
      ∃ (ℓ β : ℝ) (m : ℕ), 0 < ℓ ∧ m ≤ 1 ∧ (∀ᵐ x : ℝ, poisson S x < ⊤) ∧
        PhaseCondition (phaseQ S m ℓ) β := by
  constructor
  · rintro ⟨q, hq, hE, hR⟩
    obtain ⟨m, hm, -, h⟩ := phaseCondition_resonances hq hE hR
    exact ⟨_, _, m, supportEnd_pos hq hR hne, hm,
      Eventually.of_forall (poisson_lt_top (blaschkeSet_resonances hq hE hR)), h⟩
  · rintro ⟨ℓ, β, m, hℓ, hm, hfin, h⟩
    obtain ⟨q, h1, h2, h3, -⟩ := exists_potential_of_phase hS hsymm hfin hℓ hm h
    exact ⟨q, h1, h2, h3⟩

set_option linter.unusedVariables false in
/-- **Theorem 1.1**, second part. The potential is unique, and `ℓ`, `m`, `β` are the right endpoint
of its support, the order of the zero of `w` at the origin and `m + ½ ∫ q`. -/
theorem full_unique_main (S : ℂ → ℕ) (q : ℝ → ℝ) (hq : IsPotential q) (hE : NoEigenvalues q)
    (hR : HasResonanceSet q S) (hne : ∃ z, S z ≠ 0) :
    (∀ (ℓ β : ℝ) (m : ℕ), m ≤ 1 → PhaseCondition (phaseQ S m ℓ) β →
      ℓ = supportEnd q ∧ analyticOrderAt (jostFunction q) 0 = m ∧
        β = m + 1 / 2 * ∫ t in Set.Ioi 0, q t) ∧
    ∀ q' : ℝ → ℝ, IsPotential q' → NoEigenvalues q' → HasResonanceSet q' S →
      q' =ᵐ[volume.restrict (Set.Ioi 0)] q := by
  refine ⟨fun ℓ β m _ h => ?_, fun q' hq' hE' hR' => ?_⟩
  · obtain ⟨m₀, -, ho, h₀⟩ := phaseCondition_resonances hq hE hR
    obtain ⟨h1, rfl, h3⟩ := phaseCondition_unique h h₀
    exact ⟨h1, ho, h3⟩
  · exact jost_injective_main q' q hq' hq (jost_eq_of_resonances hq' hE' hR' hq hE hR)

end HalfLine
