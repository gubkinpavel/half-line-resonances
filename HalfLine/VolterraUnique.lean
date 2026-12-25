module

public import HalfLine.Solutions

/-!
# Uniqueness for the Volterra equation

The solution of `b = 1 + ∫_x^∞ (e^{2ik(y-x)} - 1)/(2ik) q(y) b(y) dy` is unique if the potential vanishes on
`(ℓ,∞)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

theorem volt_unique {q b : ℝ → ℂ} {k : ℂ} {ℓ : ℝ} (hq : EM q) (hℓ : ∀ y, ℓ < y → q y = 0)
    (hb : EM fun y => q y * b y) (h : ∀ x, b x = 1 + volt q k b x) : b = jostA q k := by
  have hA := em_jostA hq k
  -- the difference is a solution that vanishes to the right of `ℓ`
  set d : ℝ → ℂ := fun x => b x - jostA q k x
  set J : ℝ → ℂ := fun x => tail (fun y => q y * b y) x - jostJ q k x
  have p1 : IsPrim b fun x => -(2 * I * k) * (b x - 1) - tail (fun y => q y * b y) x := by
    have h1 := (IsPrim.of_hasDerivAt (F := fun _ : ℝ => (1 : ℂ)) (f := fun _ => 0)
      (fun x => hasDerivAt_const x _) continuous_const).add (isPrim_volt hb k)
    have e : (fun x => (1 : ℂ) + volt q k b x) = b := funext fun x => (h x).symm
    rw [e] at h1
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp only [h x]; ring
  have p2 : IsPrim d fun x => -(2 * I * k) * d x - J x :=
    (p1.sub (isPrim_jostA hq k)).congr (Eventually.of_forall fun x => by simp only [d, J]; ring)
  have p3 : IsPrim J fun x => -(q x * d x) :=
    ((isPrim_tail hb.integrable).sub (isPrim_jostJ hq k)).congr
      (Eventually.of_forall fun x => by simp only [d]; ring)
  have hE : IsPrim (fun x : ℝ => cexp (I * k * x)) fun x : ℝ => I * k * cexp (I * k * x) :=
    IsPrim.of_hasDerivAt (hasDerivAt_expIk k) (by fun_prop)
  have hs : Sol q (k ^ 2) (fun x => cexp (I * k * x) * d x)
      (fun x => cexp (I * k * x) * (-(I * k) * d x - J x)) := by
    refine ⟨(hE.mul p2).congr (Eventually.of_forall fun x => by ring),
      (hE.mul ((p2.const_mul (-(I * k))).sub p3)).congr (Eventually.of_forall fun x => ?_)⟩
    simp only
    linear_combination (cexp (I * k * x) * d x * k ^ 2) * I_sq
  have z1 : ∀ f : ℝ → ℂ, tail (fun y => q y * f y) ℓ = 0 := fun f => by
    refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
    simp [hℓ y hy]
  have z2 : ∀ f : ℝ → ℂ, volt q k f ℓ = 0 := fun f => by
    refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
    simp [hℓ y hy]
  have d0 : d ℓ = 0 := by simp only [d]; rw [h ℓ, jostA_eq hq, z2, z2, sub_self]
  have J0 : J ℓ = 0 := by simp only [J, jostJ]; rw [z1, z1, sub_self]
  ext x
  have := hs.eq_zero hq.integrable.locallyIntegrable (x₀ := ℓ) (by simp [d0]) (by simp [d0, J0]) x
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _))

/-- Two potentials with a common nonvanishing solution coincide. -/
theorem Sol.potential_eq {q q' : ℝ → ℂ} {E : ℂ} {f f' : ℝ → ℂ} (h : Sol q E f f')
    (h' : Sol q' E f f') (hf : ∀ x, f x ≠ 0) : q =ᵐ[volume] q' :=
  (h.snd.ae_unique h'.snd).mono fun x hx => sub_left_injective (mul_right_cancel₀ (hf x) hx)

end HalfLine
