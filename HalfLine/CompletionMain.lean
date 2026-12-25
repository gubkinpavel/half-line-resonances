module

public import HalfLine.Simple
public import HalfLine.Completion
public import HalfLine.InclNecessity

/-!
# Theorem 1.2, first proof

The multiset `Γ = Λ ⊔ {φ(t_n)}` satisfies the conditions of Corollary 3.2.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The completed multiset is a full resonance set. -/
theorem MassData.exists_potential {ε ℓ : ℝ} {S : ℂ → ℕ} (h : MassData ε ℓ S)
    (hs : IsSymmetric S) : ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧
      HasResonanceSet q h.gam ∧ supportEnd q = ℓ ∧ jostFunction q 0 ≠ 0 := by
  obtain ⟨h1, h2, h3, β, h4⟩ := h.massQ_spec
  rw [← h.phaseQ_gam] at h1 h2 h3 h4
  exact full_of_simple_main h.gam h.gam_low (h.gam_symm hs) ℓ β h.ell_pos
    (Eventually.of_forall h.poisson_gam_lt_top) h1 h2 h3 h4

/-- **Theorem 1.2**, second part: the potential can be supported on `[0,ℓ]` with
`ℓ = C (1 + D(S) + 1/c)`, where `C` is an absolute constant. -/
theorem incl_length_main : ∃ C : ℝ, 0 < C ∧ ∀ S : ℂ → ℕ, InLowerHalfPlane S → poissonSup S < ⊤ →
    ∀ c : ℝ, 0 < c → OutsideLogStrip S c →
      ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q ∧
        supportEnd q ≤ C * (1 + (poissonSup S).toReal + 1 / c) := by
  refine ⟨1440, by norm_num, fun S _ hD c hc hs => ?_⟩
  obtain ⟨q, h1, h2, h3, h4, -⟩ := (massData_symSet hD hc hs).exists_potential (symSet_symm S)
  refine ⟨q, h1, h2, fun z => ?_, ?_⟩
  · rw [h3 z]
    exact_mod_cast (le_symSet S z).trans ((massData_symSet hD hc hs).le_gam z)
  · rw [h4]
    have h5 : 0 ≤ (poissonSup S).toReal := ENNReal.toReal_nonneg
    have h6 : 40 / c = 40 * (1 / c) := by ring
    rw [h6]
    linarith

/-- **Theorem 1.2**, criterion. -/
theorem incl_iff_main (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q) ↔
      poissonSup S < ⊤ ∧ ∃ c : ℝ, 0 < c ∧ OutsideLogStrip S c := by
  constructor
  · rintro ⟨q, h1, h2, h3⟩
    exact ⟨poissonSup_lt_top h1 h2 h3, exists_outsideLogStrip h1 h3⟩
  · rintro ⟨hD, c, hc, hs⟩
    obtain ⟨C, -, h⟩ := incl_length_main
    obtain ⟨q, h1, h2, h3, -⟩ := h S hS hD c hc hs
    exact ⟨q, h1, h2, h3⟩

end HalfLine
