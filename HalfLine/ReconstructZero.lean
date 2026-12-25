module

public import HalfLine.Reconstruct
public import HalfLine.FullNecessity

/-!
# Existence in Theorem 1.1

The potential is obtained from the function `F` of `HalfLine.Reconstruct` by Korotyaev's theorem.
If `m = 1`, the construction is applied to the multiset with one more point `-i`, and the result is
multiplied by `z/(z+i)`, which replaces the zero at `-i` by a simple zero at the origin.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal ComplexConjugate

namespace HalfLine

variable {S : ℂ → ℕ} {ℓ β : ℝ}

/-- From an entire function to a potential, by Korotyaev's theorem. -/
theorem exists_potential_of_entire (hS : InLowerHalfPlane S) (hℓ : 0 < ℓ) {F : ℂ → ℂ} {b : ℝ}
    (hF : Differentiable ℂ F) (hs : ∀ z, F (-conj z) = conj (F z))
    (h1 : ∀ z : ℂ, 0 < z.im → F z ≠ 0) (h2 : ∀ x : ℝ, x ≠ 0 → F x ≠ 0)
    (h3 : analyticOrderAt F 0 ≤ 1) (h4 : ∀ z : ℂ, z.im < 0 → analyticOrderAt F z = S z)
    (h5 : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 (2 * ℓ)) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ HasResonanceSet q S ∧ supportEnd q ≤ ℓ ∧
      jostFunction q = F := by
  obtain ⟨q, hq, hq1, hq2, hq3⟩ := (jost_iff_main ℓ hℓ F).2 ⟨hF, hs, h1, h2, h3, b, h5⟩
  refine ⟨q, hq, hq2, fun z => ?_, hq1, hq3⟩
  rw [resonanceMult]
  split_ifs with hz
  · rw [hq3, h4 z hz]
  · have : S z = 0 := by by_contra h; exact hz (hS z h)
    rw [this]; rfl

theorem analyticOrderAt_sub_self (a : ℂ) : analyticOrderAt (fun z : ℂ => z - a) a = 1 := by
  rw [← Nat.cast_one, AnalyticAt.analyticOrderAt_eq_natCast (by fun_prop)]
  exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun k => by simp⟩

theorem analyticOrderAt_sub_ne {a z : ℂ} (h : z ≠ a) :
    analyticOrderAt (fun z : ℂ => z - a) z = 0 :=
  (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z - a) z).analyticOrderAt_eq_zero.2 (sub_ne_zero.2 h)

/-- The multiplication by `z/(z+i)`. -/
theorem exists_flip_back {F : ℂ → ℂ} (h : IsReconstruction F (addPoint S (-I)) ℓ β) (hℓ : 0 ≤ ℓ) :
    ∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧ (∀ z, (z + I) * F₁ z = z * F z) ∧
      (∀ z, F₁ (-conj z) = conj (F₁ z)) ∧ analyticOrderAt F₁ 0 = 1 ∧
      (∀ z : ℂ, z.im < 0 → analyticOrderAt F₁ z = S z) ∧
      IsPaleyWiener (fun z => z * (F₁ z - 1) - I * ((β + -1 : ℝ) : ℂ)) 0 (2 * ℓ) := by
  have hF := h.diff
  set d := dslope F (-I)
  have dd : Differentiable ℂ d := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]; exact hF.differentiableOn
  have hFI : F (-I) = 0 := by
    refine (hF.analyticAt _).analyticOrderAt_ne_zero.1 ?_
    rw [h.order (-I) (by simp), addPoint]; simp
  have hd : ∀ z, F z = (z + I) * d z := fun z => by
    have := sub_smul_dslope F (-I) z
    rw [sub_neg_eq_add, smul_eq_mul, hFI, sub_zero] at this
    exact this.symm
  have hid : ∀ z, (z + I) * (z * d z) = z * F z := fun z => by rw [hd z]; ring
  have dF₁ : Differentiable ℂ fun z => z * d z := by fun_prop
  refine ⟨fun z => z * d z, dF₁, hid, ?_, ?_, fun z hz => ?_, ?_⟩
  · refine symm_of_real dF₁ fun x => ?_
    have e1 := hid x
    have e2 := hid (-x)
    have e3 : F (-x) = conj (F x) := by simpa using h.symm x
    have hx : (-x : ℂ) + I ≠ 0 := fun e => by have := congrArg im e; simp at this
    refine mul_left_cancel₀ hx ?_
    rw [e2, e3]
    have e4 := congrArg conj e1
    simp only [map_mul, map_add, conj_ofReal, conj_I] at e4 ⊢
    linear_combination e4
  · have h0 : analyticOrderAt d 0 = 0 := by
      refine (dd.analyticAt 0).analyticOrderAt_eq_zero.2 fun e => h.ne 0 (by simp) ?_
      rw [hd, e, mul_zero]
    have h1 := analyticOrderAt_sub_self 0
    simp only [sub_zero] at h1
    rw [analyticOrderAt_fun_mul (by fun_prop) (dd.analyticAt 0), h0, h1, add_zero]
  · have hz0 : z ≠ 0 := fun e => by rw [e] at hz; simp at hz
    have h1 := analyticOrderAt_sub_ne hz0
    simp only [sub_zero] at h1
    have h2 := h.order z hz
    have h3 : analyticOrderAt F z = analyticOrderAt (fun z : ℂ => z - -I) z +
        analyticOrderAt d z := by
      rw [← analyticOrderAt_fun_mul (by fun_prop) (dd.analyticAt z)]
      exact congrArg (analyticOrderAt · z) (funext fun z => by rw [hd, sub_neg_eq_add])
    rw [analyticOrderAt_fun_mul (by fun_prop) (dd.analyticAt z), h1, zero_add]
    rw [h3, addPoint] at h2
    by_cases hzI : z = -I
    · rw [hzI, analyticOrderAt_sub_self, ite_eq_left rfl, Nat.cast_add, add_comm,
        Nat.cast_one] at h2
      rw [hzI]
      exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) h2
    · rwa [analyticOrderAt_sub_ne hzI, ite_eq_right hzI, zero_add, add_zero] at h2
  · refine pw_mul_rational (R := fun z => z / (z + I)) (C := 2) (r := 2) (by positivity) h.pw hF dF₁
      (fun z hz => ?_) fun z hz => ?_
    · have hz1 : z + I ≠ 0 := fun e => by
        rw [eq_neg_of_add_eq_zero_left e, norm_neg, norm_I] at hz; linarith
      rw [div_mul_eq_mul_div, ← hid z, mul_div_cancel_left₀ _ hz1]
    · have hz1 : ‖z‖ ≤ ‖z + I‖ + 1 := by
        have := norm_sub_le (z + I) I
        rwa [add_sub_cancel_right, norm_I] at this
      have hz2 : z + I ≠ 0 := norm_pos_iff.1 (by linarith)
      have e : z * (z / (z + I) - 1) - I * ((-1 : ℝ) : ℂ) = -1 / (z + I) := by
        push_cast; field_simp; linear_combination I_sq
      rw [e, norm_div, norm_neg, norm_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith

theorem addPoint_eq (S : ℂ → ℕ) (l : ℂ) : addPoint S l = fun z => S z + singlePoint l 1 z := rfl

theorem integrable_phaseQ_zero {m : ℕ} (h : Integrable (phaseQ S m ℓ)) :
    Integrable (phaseQ S 0 ℓ) := by
  refine (h.sub (integrable_inv_one_add_sq.const_mul (m : ℝ))).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, phaseQ]
  push_cast; ring

/-- Existence in Theorem 1.1. -/
theorem exists_potential_of_phase (hS : InLowerHalfPlane S) (hs : IsSymmetric S)
    (hfin : ∀ᵐ x : ℝ, poisson S x < ⊤) (hℓ : 0 < ℓ) {m : ℕ} (hm : m ≤ 1)
    (h : PhaseCondition (phaseQ S m ℓ) β) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ HasResonanceSet q S ∧ supportEnd q ≤ ℓ ∧
      analyticOrderAt (jostFunction q) 0 = m := by
  have hB := blaschkeSet_of_integrable hS hfin (integrable_phaseQ_zero h.integrable)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · obtain ⟨F, hF⟩ := exists_reconstruction hB hs hℓ.le h
    have h0 : analyticOrderAt F 0 = 0 :=
      (hF.diff.analyticAt 0).analyticOrderAt_eq_zero.2 (hF.ne 0 (by simp))
    obtain ⟨q, h1, h2, h3, h4, h5⟩ := exists_potential_of_entire hS hℓ hF.diff hF.symm
      (fun z hz => hF.ne z hz.le) (fun x _ => hF.ne x (by simp)) (by simp [h0]) hF.order hF.pw
    exact ⟨q, h1, h2, h3, h4, by rw [h5, h0]; rfl⟩
  · have hB' : BlaschkeSet (addPoint S (-I)) := by
      rw [addPoint_eq]; exact hB.add (blaschkeSet_single (by simp) 1)
    have hs' : IsSymmetric (addPoint S (-I)) := fun z => by
      have : -conj z = -I ↔ z = -I := by
        constructor
        · intro e
          have := congrArg (fun z => -conj z) e
          simpa using this
        · rintro rfl; simp
      simp only [addPoint, hs z, this]
    have h' : PhaseCondition (phaseQ (addPoint S (-I)) 0 ℓ) β := by
      convert h using 1
      funext x
      rw [phaseQ, phaseQ, poisson_addPoint hB]; simp
    obtain ⟨F, hF⟩ := exists_reconstruction hB' hs' hℓ.le h'
    obtain ⟨F₁, a1, a2, a3, a4, a5, a6⟩ := exists_flip_back hF hℓ.le
    have hne : ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → F₁ z ≠ 0 := fun z hz hz0 e => by
      have := a2 z
      rw [e, mul_zero] at this
      exact mul_ne_zero hz0 (hF.ne z hz) this.symm
    obtain ⟨q, h1, h2, h3, h4, h5⟩ := exists_potential_of_entire hS hℓ a1 a3
      (fun z hz => hne z hz.le fun e => by simp [e] at hz)
      (fun x hx => hne x (by simp) (by simpa using hx)) a4.le a5 a6
    exact ⟨q, h1, h2, h3, h4, by rw [h5, a4]; rfl⟩

end HalfLine
