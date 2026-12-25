module

public import HalfLine.EigenFlip
public import HalfLine.FullNecessity
public import HalfLine.Uniqueness
public import HalfLine.JostData
public import HalfLine.FullMain
public import HalfLine.CompletionMain

/-!
# Appendix A: prescribed bound states

Theorems A.1 and A.2 of the manuscript.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine

/-- **Theorem A.1**, criterion. -/
theorem eigen_iff_main (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S)
    (hne : ∃ z, S z ≠ 0) (K : Finset ℝ) (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (m : ℕ)
    (hm : m ≤ 1) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ HasResonanceSet q S ∧ HasEigenvalues q K ∧
      analyticOrderAt (jostFunction q) 0 = m) ↔
    ParityCondition S K m ∧ (∀ᵐ x : ℝ, poisson S x < ⊤) ∧
      ∃ ℓ β : ℝ, 0 < ℓ ∧ PhaseCondition (phaseQEigen S K m ℓ) β := by
  have _ := hK
  have hne' : ∃ z, addReflected S K z ≠ 0 := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, fun h => hz (Nat.eq_zero_of_add_eq_zero h).1⟩
  constructor
  · rintro ⟨q, hq, hR, hE, h0⟩
    obtain ⟨-, -, hsign⟩ := jost_eigen_props hq hpos hE
    obtain ⟨q₁, hq₁, hE₁, -, hR₁, h0₁, -, -⟩ := exists_flip_eigen hq hpos hE hR
    have hfin : ∀ x, poisson S x < ⊤ := fun x => (poisson_addReflected_lt_top hpos).1
      (poisson_lt_top (blaschkeSet_resonances hq₁ hE₁ hR₁) x)
    refine ⟨(axisData_jost hq hpos hE hR h0).sign_iff_parity.1 hsign, Eventually.of_forall hfin,
      supportEnd q₁, m + 1 / 2 * ∫ t in Set.Ioi 0, q₁ t, ?_, ?_⟩
    · refine lt_of_le_of_ne (supportEnd_nonneg q₁) fun h => ?_
      obtain ⟨z, hz⟩ := hne'
      have h1 := resonance_order hR₁ (resonance_low hR₁ z hz)
      have h2 : jostFunction q₁ z ≠ 0 := by
        rw [jost_eq_one_of_supportEnd hq₁ h.symm]; exact one_ne_zero
      rw [((jostFunction_spec_main q₁ hq₁).1.analyticAt z).analyticOrderAt_eq_zero.2 h2] at h1
      exact hz (by exact_mod_cast h1.symm)
    · obtain ⟨m', -, h1, h2⟩ := phaseCondition_resonances hq₁ hE₁ hR₁
      have h3 : m' = m := by
        rw [h0₁, h0] at h1; exact_mod_cast h1.symm
      rw [h3] at h2
      rwa [show phaseQ (addReflected S K) m (supportEnd q₁) = phaseQEigen S K m (supportEnd q₁)
        from funext fun x => phaseQ_addReflected hpos m _ (hfin x)] at h2
  · rintro ⟨hp, hfin, ℓ, β, hℓ, hQ⟩
    have hQ' : PhaseCondition (phaseQ (addReflected S K) m ℓ) β :=
      hQ.congr_ae (hfin.mono fun x hx => (phaseQ_addReflected hpos m ℓ hx).symm)
    obtain ⟨q₁, hq₁, hE₁, hR₁⟩ := (full_iff_main _ (addReflected_low hS hpos)
      (addReflected_symm hsymm) hne').2 ⟨ℓ, β, m, hℓ, hm,
        hfin.mono fun x hx => (poisson_addReflected_lt_top hpos).2 hx, hQ'⟩
    obtain ⟨-, h0, -⟩ := (full_unique_main _ q₁ hq₁ hE₁ hR₁ hne').1 ℓ β m hm hQ'
    exact exists_unflip_eigen hq₁ hE₁ hS hpos hR₁ h0 hp

/-- **Theorem A.1**, second part: uniqueness and the values of `ℓ` and `β`. -/
theorem eigen_unique_main (S : ℂ → ℕ) (hne : ∃ z, S z ≠ 0) (K : Finset ℝ) (hK : K.Nonempty)
    (hpos : ∀ κ ∈ K, 0 < κ) (m : ℕ) (q : ℝ → ℝ) (hq : IsPotential q) (hR : HasResonanceSet q S)
    (hE : HasEigenvalues q K) (hm : analyticOrderAt (jostFunction q) 0 = m) :
    (∀ ℓ β : ℝ, PhaseCondition (phaseQEigen S K m ℓ) β →
      ℓ = supportEnd q ∧ β = 1 / 2 * (∫ t in Set.Ioi 0, q t) + 2 * ∑ κ ∈ K, κ + m) ∧
    ∀ q' : ℝ → ℝ, IsPotential q' → HasResonanceSet q' S → HasEigenvalues q' K →
      analyticOrderAt (jostFunction q') 0 = m → q' =ᵐ[volume.restrict (Set.Ioi 0)] q := by
  have _ := hK
  have hne' : ∃ z, addReflected S K z ≠ 0 := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, fun h => hz (Nat.eq_zero_of_add_eq_zero h).1⟩
  have hm1 : m ≤ 1 := by
    have := jost_order_zero_le hq
    rw [hm] at this; exact_mod_cast this
  obtain ⟨q₁, hq₁, hE₁, hℓ₁, hR₁, -, hint, hw₁⟩ := exists_flip_eigen hq hpos hE hR
  obtain ⟨h1, h2⟩ := full_unique_main _ q₁ hq₁ hE₁ hR₁ hne'
  constructor
  · intro ℓ β hQ
    have hfin : ∀ x, poisson S x < ⊤ := fun x => (poisson_addReflected_lt_top hpos).1
      (poisson_lt_top (blaschkeSet_resonances hq₁ hE₁ hR₁) x)
    rw [show phaseQEigen S K m ℓ = phaseQ (addReflected S K) m ℓ
      from funext fun x => (phaseQ_addReflected hpos m _ (hfin x)).symm] at hQ
    obtain ⟨h3, -, h4⟩ := h1 ℓ β m hm1 hQ
    exact ⟨h3.trans hℓ₁, by rw [h4, hint]; ring⟩
  · intro q' hq' hR' hE' _
    obtain ⟨q₂, hq₂, hE₂, -, hR₂, -, -, hw₂⟩ := exists_flip_eigen hq' hpos hE' hR'
    have h3 := jostFunction_congr hq₂ (h2 q₂ hq₂ hE₂ hR₂)
    refine jost_injective_main q' q hq' hq (eq_of_mul_axisProd (K := K) (s := -1)
      (jostFunction_spec_main q' hq').1.continuous (jostFunction_spec_main q hq).1.continuous
      fun z => ?_)
    rw [← hw₁, ← hw₂, h3]

/-- **Theorem A.2**. Allowing eigenvalues does not change the class of multisets contained in
resonance sets. -/
theorem incl_eigen_iff_main (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ InResonanceSet S q) ↔
      poissonSup S < ⊤ ∧ ∃ c : ℝ, 0 < c ∧ OutsideLogStrip S c := by
  rw [← incl_iff_main S hS]
  constructor
  · rintro ⟨q, hq, hR⟩
    obtain ⟨K, hK, hE⟩ := exists_hasEigenvalues hq
    have hT := exists_resonanceSet hq
    obtain ⟨q₁, hq₁, hE₁, -, hR₁, -⟩ := exists_flip_eigen hq hK hE hT
    refine ⟨q₁, hq₁, hE₁, fun z => (hR z).trans ?_⟩
    rw [hT z, hR₁ z]
    exact_mod_cast Nat.le_add_right _ _
  · rintro ⟨q, hq, -, hR⟩
    exact ⟨q, hq, hR⟩

end HalfLine
