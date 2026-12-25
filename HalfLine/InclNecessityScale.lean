module

public import HalfLine.JostPW
public import HalfLine.Phase
public import HalfLine.RemoveZero
public import HalfLine.StripLower

/-!
# Scaling of the potential

For `ℓ > 0` the potential `ℓ² q(ℓt)` has the Jost function `w(z/ℓ)`. This is used at the beginning
of Section 4 to reduce the strip estimate to potentials supported on `[0,1]`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The potential `ℓ² q(ℓt)`. -/
def scalePot (ℓ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ := ℓ ^ 2 * q (ℓ * t)

variable {ℓ : ℝ} {q : ℝ → ℝ}

theorem quasi_mul (hℓ : 0 < ℓ) :
    QuasiMeasurePreserving (fun x : ℝ => ℓ * x) volume volume := by
  refine ⟨(measurable_const_mul ℓ).aemeasurable, ?_⟩
  rw [Real.map_volume_mul_left hℓ.ne']
  exact Measure.smul_absolutelyContinuous

theorem ae_scale (hℓ : 0 < ℓ) {p : ℝ → Prop} (h : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p (ℓ * x) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at h ⊢
  filter_upwards [(quasi_mul hℓ).ae h] with x hx h0
  exact hx (mul_pos hℓ h0)

theorem isPotential_scalePot (hq : IsPotential q) (hℓ : 0 < ℓ) : IsPotential (scalePot ℓ q) := by
  obtain ⟨h1, R, hR⟩ := hq
  constructor
  · have hI : NullMeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi.nullMeasurableSet
    rw [← memLp_indicator_iff_restrict hI] at h1 ⊢
    have h2 : MemLp ((Ioi (0 : ℝ)).indicator q) 2 (Measure.map (fun x : ℝ => ℓ * x) volume) := by
      rw [Real.map_volume_mul_left hℓ.ne']
      exact h1.smul_measure ENNReal.ofReal_ne_top
    have h3 := (h2.comp_of_map (measurable_const_mul ℓ).aemeasurable).const_mul (ℓ ^ 2)
    refine h3.ae_eq (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · have : ℓ * x ∈ Ioi (0 : ℝ) := mul_pos hℓ hx
      simp only [Function.comp_apply, indicator_of_mem hx, indicator_of_mem this, scalePot]
    · have : ℓ * x ∉ Ioi (0 : ℝ) := fun h => hx ((mul_pos_iff_of_pos_left hℓ).1 h)
      simp only [Function.comp_apply, indicator_of_notMem hx, indicator_of_notMem this, mul_zero]
  · refine ⟨R / ℓ, ?_⟩
    filter_upwards [ae_scale hℓ hR] with x hx h
    rw [scalePot, hx (by rwa [div_le_iff₀' hℓ] at h), mul_zero]

/-- The potential vanishes almost everywhere to the right of `ℓ(q)`. -/
theorem ae_zero_of_supportEnd (hq : IsPotential q) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), supportEnd q ≤ x → q x = 0 := by
  obtain ⟨R, hR⟩ := hq.2
  set A := {R | 0 ≤ R ∧ ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), R ≤ x → q x = 0}
  have hne : A.Nonempty := ⟨max R 0, le_max_right _ _, by
    filter_upwards [hR] with x hx h using hx ((le_max_left _ _).trans h)⟩
  have h1 : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      supportEnd q + 1 / ((n : ℝ) + 1) ≤ x → q x = 0 := fun n => by
    obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf A) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
    filter_upwards [hr.2] with x hx h using hx (hlt.le.trans h)
  have h2 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ supportEnd q :=
    ae_restrict_of_ae (Measure.ae_ne volume _)
  filter_upwards [ae_all_iff.2 h1, h2] with x hx hne h
  have h3 : 0 < x - supportEnd q := sub_pos.2 (lt_of_le_of_ne h (Ne.symm hne))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h3
  exact hx n (by linarith)

theorem supportEnd_scalePot (hq : IsPotential q) (hℓ : 0 < supportEnd q) :
    supportEnd (scalePot (supportEnd q) q) ≤ 1 := by
  refine csInf_le ⟨0, fun R hR => hR.1⟩ ⟨zero_le_one, ?_⟩
  filter_upwards [ae_scale hℓ (ae_zero_of_supportEnd hq)] with x hx h
  rw [scalePot, hx (by nlinarith), mul_zero]

theorem isSolution_scale (hℓ : 0 < ℓ) {E : ℂ} {f g : ℝ → ℂ} (h : IsSolution q E f g) :
    IsSolution (scalePot ℓ q) (ℓ ^ 2 * E) (fun x => f (ℓ * x)) (fun x => ℓ * g (ℓ * x)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm : MapsTo (fun x : ℝ => ℓ * x) (Ici 0) (Ici 0) := fun x hx => mul_nonneg hℓ.le hx
  have hc : ContinuousOn (fun x : ℝ => ℓ * x) (Ici 0) := by fun_prop
  refine ⟨h1.comp hc hm, continuousOn_const.mul (h2.comp hc hm), fun x hx => ?_⟩
  obtain ⟨a, b⟩ := h3 (ℓ * x) (mul_nonneg hℓ.le hx)
  have key : ∀ F : ℝ → ℂ, ∫ t in (0 : ℝ)..ℓ * x, F t =
      ℓ * ∫ t in (0 : ℝ)..x, F (ℓ * t) := fun F => by
    have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := x) F ℓ
    rw [mul_zero] at this
    rw [← this, real_smul]
  constructor
  · change f (ℓ * x) = f (ℓ * 0) + ∫ t in (0 : ℝ)..x, ℓ * g (ℓ * t)
    rw [mul_zero, intervalIntegral.integral_const_mul, ← key, a]
  · change ℓ * g (ℓ * x) = ℓ * g (ℓ * 0) +
      ∫ t in (0 : ℝ)..x, ((scalePot ℓ q t : ℂ) - ℓ ^ 2 * E) * f (ℓ * t)
    rw [mul_zero, b, key, mul_add, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [scalePot]
    push_cast; ring

/-- The Jost function of `ℓ² q(ℓt)` is `w(z/ℓ)`. -/
theorem jostFunction_scalePot (hq : IsPotential q) (hℓ : 0 < ℓ) (z : ℂ) :
    jostFunction (scalePot ℓ q) (ℓ * z) = jostFunction q z := by
  obtain ⟨f, g, ⟨h1, R, h2⟩, h3⟩ := ((jostFunction_spec_main q hq).2 z).1
  have h4 : IsJostSolution (scalePot ℓ q) (ℓ * z) (fun x => f (ℓ * x))
      (fun x => ℓ * g (ℓ * x)) := by
    refine ⟨?_, R / ℓ, fun x hx => ?_⟩
    · rw [mul_pow]; exact isSolution_scale hℓ h1
    · change f (ℓ * x) = _
      rw [h2 (ℓ * x) (by rwa [div_le_iff₀' hℓ] at hx)]
      congr 1; push_cast; ring
  have h5 := ((jostFunction_spec_main _ (isPotential_scalePot hq hℓ)).2 (ℓ * z)).2 _ _ h4
  rw [← h5, ← h3]; simp

end HalfLine
