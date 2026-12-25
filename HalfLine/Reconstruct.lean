module

public import HalfLine.PoissonBlaschke
public import HalfLine.PhaseIntegral
public import HalfLine.GlueReal
public import HalfLine.EntireZeros

/-!
# Reconstruction from the phase

Section 3.3 of the manuscript in the case `m = 0`. The function `F = e^U` is extended to the lower
half-plane by `F(z) = e^{2iℓz} B(z) F(-z)`; by (3.9) the boundary values agree, so `F` is entire. It
satisfies the conditions of Korotyaev's theorem and its zeros are the points of `S`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal ComplexConjugate

namespace HalfLine

variable {S : ℂ → ℕ} {ℓ β : ℝ}

/-- The Poisson density of a symmetric multiset is even. -/
theorem poisson_neg (hs : IsSymmetric S) (x : ℝ) : poisson S (-x) = poisson S x := by
  have hinv : Function.Involutive fun z : ℂ => -conj z := fun z => by simp
  rw [poisson, ← hinv.toPerm.tsum_eq, poisson]
  refine tsum_congr fun z => ?_
  have h1 : ((-x : ℝ) : ℂ) - -conj z = -conj ((x : ℂ) - z) := by simp; ring
  simp only [Function.Involutive.coe_toPerm]
  rw [hs, h1, norm_neg, norm_conj]; simp

theorem phaseQ_neg (hs : IsSymmetric S) (m : ℕ) (ℓ x : ℝ) : phaseQ S m ℓ (-x) = phaseQ S m ℓ x := by
  rw [phaseQ, phaseQ, poisson_neg hs]; simp

theorem continuous_phaseQ (hB : BlaschkeSet S) : Continuous (phaseQ S 0 ℓ) := by
  have := continuous_poisson hB
  unfold phaseQ
  simp only [Nat.cast_zero, zero_div, add_zero]
  fun_prop

/-- The second equality in (3.9): `e^{2iD(x)} = e^{2iℓx} B(x)`. -/
theorem exp_tail_eq (hB : BlaschkeSet S) (hs : IsSymmetric S) (h : PhaseCondition (phaseQ S 0 ℓ) β)
    (x : ℝ) : cexp (2 * I * (tail (phaseQ S 0 ℓ) x : ℝ)) = cexp (2 * I * ℓ * x) * blaschke S x := by
  set Q := phaseQ S 0 ℓ with hQ
  have hD : ∀ x, HasDerivAt (tail Q) (-Q x) x := fun x =>
    (isPrim_tail h.integrable).hasDerivAt (continuous_phaseQ hB).neg x
  set φ : ℝ → ℂ := fun x => cexp (-(2 * I * (tail Q x : ℝ))) * (cexp (2 * I * ℓ * x) * blaschke S x)
  have h1 : ∀ x, HasDerivAt φ 0 x := by
    intro x
    have a1 : HasDerivAt (fun x : ℝ => cexp (-(2 * I * (tail Q x : ℝ))))
        (cexp (-(2 * I * (tail Q x : ℝ))) * (-(2 * I * (-Q x : ℝ)))) x :=
      ((hD x).ofReal_comp.const_mul (2 * I)).neg.cexp
    have a2 : HasDerivAt (fun x : ℝ => cexp (2 * I * ℓ * x)) (cexp (2 * I * ℓ * x) * (2 * I * ℓ))
        x := by
      have : HasDerivAt (fun x : ℝ => 2 * I * ℓ * (x : ℂ)) (2 * I * ℓ) x := by
        simpa using (hasDerivAt_id x).ofReal_comp.const_mul (2 * I * (ℓ : ℂ))
      exact this.cexp
    have a3 := (hasDerivAt_blaschke_real hB x).comp_ofReal
    convert! a1.mul (a2.mul a3) using 1
    have e : (Q x : ℂ) = (poisson S x).toReal - ℓ := by
      rw [hQ, phaseQ]; push_cast; ring
    rw [ofReal_neg, e]; simp only [Pi.mul_apply]; ring
  have h2 : φ x = φ 0 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
    (fun x => (h1 x).deriv) x 0
  have h0 : tail Q 0 = 0 := by
    have := tail_odd h.integrable h.integral_eq_zero (phaseQ_neg hs 0 ℓ) 0
    rw [neg_zero] at this; linarith
  have h3 : φ 0 = 1 := by simp [φ, h0, blaschke_zero hB]
  rw [h3] at h2
  have h4 : cexp (2 * I * (tail Q x : ℝ)) * φ x = cexp (2 * I * ℓ * x) * blaschke S x := by
    simp only [φ]; rw [← mul_assoc, ← Complex.exp_add]; simp
  rw [← h4, h2, mul_one]

/-- The entire function `F` obtained from the phase. -/
structure IsReconstruction (F : ℂ → ℂ) (S : ℂ → ℕ) (ℓ β : ℝ) : Prop where
  diff : Differentiable ℂ F
  symm : ∀ z, F (-conj z) = conj (F z)
  ne : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0
  order : ∀ z : ℂ, z.im < 0 → analyticOrderAt F z = S z
  pw : IsPaleyWiener (fun z => z * (F z - 1) - I * β) 0 (2 * ℓ)

/-- Symmetry of an entire function follows from its symmetry on the real line. -/
theorem symm_of_real {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∀ x : ℝ, F (-x) = conj (F x)) :
    ∀ z, F (-conj z) = conj (F z) := by
  have hG : Differentiable ℂ fun z => conj (F (-conj z)) := fun z => by
    have h1 : Differentiable ℂ fun z => F (-z) := hF.comp differentiable_neg
    exact (h1 (conj z)).conj_conj |>.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)
      |> fun h2 => by simpa using h2
  have h2 := entire_eq_of_eq_on_real hG hF fun x => by
    simp only [conj_ofReal]; rw [h, conj_conj]
  intro z
  rw [← congrFun h2 z, conj_conj]

theorem neg_blaschke_ne {z : ℂ} (hB : BlaschkeSet S) (hz : z.im ≤ 0) : ∀ l, S l ≠ 0 → z ≠ conj l :=
  fun l hl e => by
    have h1 := hB.low l hl
    have h2 := congrArg im e
    rw [conj_im] at h2; linarith

/-- The Paley–Wiener property of `z(F(z) - 1) - iβ` from the exponential bound on `F`. -/
theorem pw_of_exp_bound {F : ℂ → ℂ} {C : ℝ} (hF : Differentiable ℂ F) (hℓ : 0 ≤ ℓ)
    (hFb : ∀ z, ‖F z‖ ≤ Real.exp C * Real.exp (max (-0 * z.im) (-(2 * ℓ) * z.im)))
    (h2 : MemLp (fun x : ℝ => (x : ℂ) * (F x - 1) - I * β) 2) :
    IsPaleyWiener (fun z => z * (F z - 1) - I * β) 0 (2 * ℓ) := by
  refine isPaleyWiener_of_growth (by positivity) (by fun_prop) h2
    (C := Real.exp C + 1 + |β|) (N := 1) fun z => ?_
  set E := Real.exp (max (-0 * z.im) (-(2 * ℓ) * z.im))
  have hE1 : 1 ≤ E := Real.one_le_exp (le_max_of_le_left (by simp))
  have h2 : ‖z * (F z - 1) - I * β‖ ≤ ‖z‖ * (Real.exp C * E + 1) + |β| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; gcongr; exact hFb z
  calc _ ≤ _ := h2
    _ ≤ (1 + ‖z‖) * (Real.exp C * E + 1 * E) + (1 + ‖z‖) * (|β| * E) := by
      have h3 : |β| ≤ (1 + ‖z‖) * (|β| * E) := by
        have : 1 ≤ (1 + ‖z‖) * E := one_le_mul_of_one_le_of_one_le (by simp) hE1
        nlinarith [abs_nonneg β]
      gcongr
      · linarith
      · linarith
    _ = _ := by ring

/-- The construction of `F` for `m = 0`. -/
theorem exists_reconstruction (hB : BlaschkeSet S) (hs : IsSymmetric S) (hℓ : 0 ≤ ℓ)
    (h : PhaseCondition (phaseQ S 0 ℓ) β) : ∃ F, IsReconstruction F S ℓ β := by
  obtain ⟨U, hU⟩ := h.exists_log (phaseQ_neg hs 0 ℓ)
  have hneg : ∀ z : ℂ, z.im ≤ 0 → 0 ≤ (-z).im := fun z hz => by rw [neg_im]; linarith
  have hB1 : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ (blaschke S) z := fun z hz =>
    differentiableAt_blaschke hB (neg_blaschke_ne hB hz)
  have hE : Differentiable ℂ fun z : ℂ => cexp (2 * I * ℓ * z) := by fun_prop
  have hU1 : ∀ x : ℝ, U (-x) = conj (U x) := fun x => by
    have := hU.symm x (by simp); rwa [conj_ofReal] at this
  have hglue : ∀ x : ℝ, cexp (U x) = cexp (2 * I * ℓ * x) * blaschke S x * cexp (U (-x)) := by
    intro x
    rw [← exp_tail_eq hB hs h, ← Complex.exp_add, hU1, ← hU.im]
    congr 1
    have h1 := sub_conj (U x)
    push_cast at h1; linear_combination h1
  have hUn : DifferentiableOn ℂ (fun z => U (-z)) {z | z.im < 0} :=
    hU.diff.comp differentiable_neg.differentiableOn fun z hz => by
      have hz' : z.im < 0 := hz
      show 0 < (-z).im
      rw [neg_im]; linarith
  have hd2 : DifferentiableOn ℂ (fun z => cexp (2 * I * ℓ * z) * blaschke S z * cexp (U (-z)))
      {z | z.im < 0} := fun z hz => ((hE z).differentiableWithinAt.mul
        (hB1 z (le_of_lt hz)).differentiableWithinAt).mul (hUn z hz).cexp
  obtain ⟨F, hF, e1, e2⟩ := differentiable_glue_real (f := fun z => cexp (U z))
    (g := fun z => cexp (2 * I * ℓ * z) * blaschke S z * cexp (U (-z))) hU.cont.cexp
    ((hE.continuous.continuousOn.mul fun z hz => (hB1 z hz).continuousAt.continuousWithinAt).mul
      (hU.cont.comp continuous_neg.continuousOn fun z hz => hneg z hz).cexp)
    hU.diff.cexp hd2 hglue
  obtain ⟨C, hC⟩ := hU.bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hexp : ∀ z : ℂ, 0 ≤ z.im → ‖cexp (U z)‖ ≤ Real.exp C := fun z hz => by
    rw [norm_exp, Real.exp_le_exp]; exact (re_le_norm _).trans (hC z hz)
  have hFb : ∀ z, ‖F z‖ ≤ Real.exp C * Real.exp (max (-0 * z.im) (-(2 * ℓ) * z.im)) := by
    intro z
    rcases le_total 0 z.im with hz | hz
    · rw [e1 z hz]
      refine (hexp z hz).trans (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp ?_))
      exact le_max_of_le_left (by simp)
    · rw [e2 z hz, norm_mul, norm_mul, norm_exp, mul_comm (Real.exp C)]
      have h1 : (2 * I * ℓ * z).re = -(2 * ℓ) * z.im := by simp
      rw [h1]
      calc _ ≤ Real.exp (max (-0 * z.im) (-(2 * ℓ) * z.im)) * 1 * Real.exp C := by
            gcongr
            · exact le_max_right _ _
            · exact norm_blaschke_le_one hB hz
            · exact hexp _ (hneg z hz)
        _ = _ := by ring
  refine ⟨F, hF, symm_of_real hF fun x => ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · have h1 := e1 (-x) (by simp)
    rw [h1, e1 x (by simp), hU1, ← exp_conj]
  · rw [e1 z hz]; exact exp_ne_zero _
  · have ho : {z : ℂ | z.im < 0} ∈ 𝓝 z := (isOpen_lt continuous_im continuous_const).mem_nhds hz
    have a1 : AnalyticAt ℂ (fun z : ℂ => cexp (2 * I * ℓ * z)) z := hE.analyticAt z
    have a2 : AnalyticAt ℂ (blaschke S) z := by
      refine DifferentiableOn.analyticAt (s := {z : ℂ | z.im < 0}) (fun w hw => ?_) ho
      exact (hB1 w (le_of_lt hw)).differentiableWithinAt
    have a3 : AnalyticAt ℂ (fun z => cexp (U (-z))) z := hUn.cexp.analyticAt ho
    have h1 : analyticOrderAt F z =
        analyticOrderAt (fun z => cexp (2 * I * ℓ * z) * blaschke S z * cexp (U (-z))) z := by
      refine analyticOrderAt_congr ?_
      filter_upwards [ho] with w hw using e2 w (le_of_lt hw)
    have a4 : AnalyticAt ℂ (fun z => cexp (2 * I * ℓ * z) * blaschke S z) z := a1.mul a2
    rw [h1, analyticOrderAt_fun_mul a4 a3, analyticOrderAt_fun_mul a1 a2,
      a1.analyticOrderAt_eq_zero.2 (exp_ne_zero _), a3.analyticOrderAt_eq_zero.2 (exp_ne_zero _),
      analyticOrderAt_blaschke hB (neg_blaschke_ne hB hz.le), zero_add, add_zero]
  · exact pw_of_exp_bound hF hℓ hFb (hU.memLp_exp.ae_eq (Eventually.of_forall fun x => by
      simp only; rw [e1 x (by simp)]))

end HalfLine
