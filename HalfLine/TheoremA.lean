module

public import HalfLine.AxisSign
public import HalfLine.MarchenkoReal
public import HalfLine.JostData
public import HalfLine.JostPW

/-!
# Theorem A: the characterization of the Jost functions

The direct part follows from the estimates of the Jost solution, and the inverse part from the
Marchenko equation.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- `jost_iff_eigen` of `Challenge.lean`. -/
theorem jost_iff_eigen_main (ℓ : ℝ) (hℓ : 0 < ℓ) (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) (F : ℂ → ℂ) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ supportEnd q ≤ ℓ ∧ HasEigenvalues q K ∧ jostFunction q = F) ↔
      Differentiable ℂ F ∧ (∀ z, F (-conj z) = conj (F z)) ∧
      (∀ z : ℂ, 0 < z.im → (F z = 0 ↔ ∃ κ ∈ K, z = κ * I)) ∧
      (∀ κ ∈ K, analyticOrderAt F (κ * I) = 1) ∧
      (∀ κ ∈ K, 0 < (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (F (-(κ * I))).re) ∧
      (∀ x : ℝ, x ≠ 0 → F x ≠ 0) ∧ analyticOrderAt F 0 ≤ 1 ∧
      ∃ b : ℝ, IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 (2 * ℓ) := by
  constructor
  · rintro ⟨q, hq, hql, hE, rfl⟩
    have hd := hE.jdata hq hK
    refine ⟨hd.diff, hd.symm, fun z hz => ⟨hd.zeros z hz, ?_⟩, fun κ hκ => ?_,
      fun κ hκ => hd.sign hκ, hd.real_ne, jost_order_zero_le hq, _,
      (jost_pw hq).mono le_rfl (by linarith [supportEnd_nonneg q]) (by linarith)⟩
    · rintro ⟨κ, hκ, rfl⟩; exact (hd.eig κ hκ).1
    · obtain ⟨h0, h1, N, hN, h2⟩ := hd.eig κ hκ
      refine order_eq_one hd.diff h0 fun h => ?_
      rw [h, mul_zero] at h2
      exact mul_ne_zero (ofReal_ne_zero.2 hN.ne') h1 (neg_eq_zero.1 h2.symm)
  · rintro ⟨dF, hs, hz, ho, hsg, hr, h0, b, g, hg, hG⟩
    have hL : 0 ≤ 2 * ℓ := by linarith
    have hh : ∀ z, z * (F z - 1) - I * b = hat (2 * ℓ) g z := hG
    obtain rfl := eq_Fh hL hg dF hh
    have hsym : ∀ k, hat (2 * ℓ) g (-conj k) = -conj (hat (2 * ℓ) g k) := fun k => by
      rw [← hh, ← hh, hs]
      simp only [map_sub, map_mul, map_one, conj_I, conj_ofReal]
      ring
    have hd := jdata_of_sign dF hs hK hz ho hsg hr h0 ⟨2 * n1 (2 * ℓ) g, fun k hk hk1 => by
      have := norm_Fh_sub_le hL hg le_rfl (by simpa using hk)
        (norm_pos_iff.1 (by linarith : 0 < ‖k‖))
      simpa using this⟩
    obtain ⟨q, hq, hql, hw⟩ := exists_potential hL hg hd hsym le_rfl
    refine ⟨q, hq, hql, (hasEigenvalues_iff hq hK).2 fun κ => ?_, hw⟩
    rw [hw]
    constructor
    · exact fun hκ => ⟨hK κ hκ, (hd.eig κ hκ).1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨κ', h3, h4⟩ := hd.zeros _ (by simpa using h1) h2
      have : κ = κ' := by simpa using h4
      rwa [this]

/-- `jost_iff` of `Challenge.lean`. -/
theorem jost_iff_main (ℓ : ℝ) (hℓ : 0 < ℓ) (F : ℂ → ℂ) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ supportEnd q ≤ ℓ ∧ NoEigenvalues q ∧ jostFunction q = F) ↔
      Differentiable ℂ F ∧ (∀ z, F (-conj z) = conj (F z)) ∧ (∀ z : ℂ, 0 < z.im → F z ≠ 0) ∧
      (∀ x : ℝ, x ≠ 0 → F x ≠ 0) ∧ analyticOrderAt F 0 ≤ 1 ∧
      ∃ b : ℝ, IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 (2 * ℓ) := by
  have h := jost_iff_eigen_main ℓ hℓ ∅ (by simp) F
  have h1 : ∀ q, HasEigenvalues q ∅ ↔ NoEigenvalues q := fun q => by
    simp [HasEigenvalues, NoEigenvalues]
  simp only [h1] at h
  rw [h]
  simp

end HalfLine
