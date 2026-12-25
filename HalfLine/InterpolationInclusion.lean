module

public import HalfLine.InterpolationSymm
public import HalfLine.ExpType

/-!
# The second proof of the inclusion in Theorem 1.2

Given the solution `g` of the interpolation problem (5.1), the function
`F(z) = 1 - e^{iσz} g(z)/z` satisfies the conditions of Theorem A, and it vanishes on `Λ` with the
required multiplicities. This proof uses neither Theorem 1.1 nor the results of Section 4.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate

namespace HalfLine

namespace Hormander

/-- The function `F(z) = 1 - e^{iσz} g(z)/z` of Section 5.2. -/
def interpF (σ : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := 1 - cexp (I * σ * z) * dslope g 0 z

variable {g : ℂ → ℂ} {σ τ M : ℝ}

theorem dslope_zero_of_ne (h0 : g 0 = 0) {z : ℂ} (hz : z ≠ 0) : dslope g 0 z = g z / z := by
  rw [dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero]

theorem differentiable_dslope_zero (hg : Differentiable ℂ g) : Differentiable ℂ (dslope g 0) := by
  rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
  exact hg.differentiableOn

theorem differentiable_interpF (hg : Differentiable ℂ g) : Differentiable ℂ (interpF σ g) := by
  have := differentiable_dslope_zero hg
  unfold interpF; fun_prop

theorem mul_interpF (h0 : g 0 = 0) (z : ℂ) :
    z * (interpF σ g z - 1) = -1 * (cexp (I * σ * z) * g z) := by
  by_cases hz : z = 0
  · simp [hz, h0]
  · rw [interpF, dslope_zero_of_ne h0 hz]; field_simp; ring

theorem interpF_symm (hg : Differentiable ℂ g) (h0 : g 0 = 0)
    (hs : ∀ z, g (-conj z) = -conj (g z)) (z : ℂ) :
    interpF σ g (-conj z) = conj (interpF σ g z) := by
  have hc := (differentiable_interpF (σ := σ) hg).continuous
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
    (f := fun z => interpF σ g (-conj z)) (g := fun z => conj (interpF σ g z))
    (by fun_prop) (by fun_prop) fun w hw => ?_) z
  have hw0 : w ≠ 0 := hw
  have hw1 : -conj w ≠ 0 := neg_ne_zero.2 ((map_ne_zero _).2 hw0)
  simp only [interpF]
  rw [dslope_zero_of_ne h0 hw0, dslope_zero_of_ne h0 hw1, hs, neg_div_neg_eq]
  simp only [map_sub, map_one, map_mul, map_div₀, ← exp_conj, conj_I, conj_ofReal]
  congr 3; ring

/-- `|F - 1| < 1` in the closed upper half-plane. -/
theorem norm_interpF_sub_one_lt (hg : Differentiable ℂ g) (h0 : g 0 = 0) (hτ : 0 < τ)
    (hσ : τ ≤ σ) (hM0 : 0 ≤ M) (hM : M * Real.exp τ < 1)
    (hb : ∀ z, ‖g z‖ ≤ M * Real.exp (τ * |z.im|)) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖interpF σ g z - 1‖ < 1 := by
  have hn : ‖interpF σ g z - 1‖ = Real.exp (-(σ * z.im)) * ‖dslope g 0 z‖ := by
    rw [interpF, sub_sub_cancel_left, norm_neg, norm_mul, norm_exp]
    congr 2; simp
  rw [hn]
  rcases le_total ‖z‖ 1 with h | h
  · have h1 : ‖dslope g 0 z‖ ≤ M * Real.exp τ := by
      refine norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
        Metric.isBounded_ball (differentiable_dslope_zero hg).diffContOnCl (fun w hw => ?_) ?_
      · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
        have hw0 : w ≠ 0 := fun h => by simp [h] at hw
        rw [dslope_zero_of_ne h0 hw0, norm_div, hw, div_one]
        refine (hb w).trans ?_
        have h2 := (abs_im_le_norm w).trans_eq hw
        gcongr
        nlinarith
      · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact h
    have h2 : Real.exp (-(σ * z.im)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hτ.le.trans hσ) hz))
    calc _ ≤ 1 * (M * Real.exp τ) := by gcongr
      _ < 1 := by rwa [one_mul]
  · have hz0 : z ≠ 0 := fun h' => by simp [h'] at h; linarith
    have h1 := hb z
    rw [abs_of_nonneg hz] at h1
    have h2 : M ≤ M * Real.exp τ := le_mul_of_one_le_right hM0 (Real.one_le_exp hτ.le)
    rw [dslope_zero_of_ne h0 hz0, norm_div]
    calc _ ≤ Real.exp (-(σ * z.im)) * (M * Real.exp (τ * z.im) / 1) := by gcongr
      _ = M * Real.exp (-((σ - τ) * z.im)) := by
          rw [div_one, mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ M * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) hz))
      _ < 1 := by linarith

/-- `F` vanishes at the points where `g(z) = z e^{-iσz}`, with multiplicities. -/
theorem order_interpF (hg : Differentiable ℂ g) (h0 : g 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    analyticOrderAt (fun u => g u - u * cexp (-I * σ * u)) z ≤ analyticOrderAt (interpF σ g) z := by
  have h1 : interpF σ g =ᶠ[𝓝 z]
      (fun u => -(cexp (I * σ * u) / u)) • fun u => g u - u * cexp (-I * σ * u) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu
    have hu0 : u ≠ 0 := hu
    have h2 : cexp (I * σ * u) * cexp (-(I * σ * u)) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [Pi.smul_apply', smul_eq_mul, interpF, dslope_zero_of_ne h0 hu0]
    rw [show -I * σ * u = -(I * σ * u) by ring]
    field_simp
    linear_combination (-u) * h2
  have h2 : AnalyticAt ℂ (fun u : ℂ => -(cexp (I * σ * u) / u)) z :=
    ((Differentiable.analyticAt (by fun_prop) z).div analyticAt_id hz).neg
  rw [analyticOrderAt_congr h1, analyticOrderAt_smul h2
    (Differentiable.analyticAt (by fun_prop) z)]
  exact le_add_self

/-- The symmetrization `(g(z) - conj g(-conj z)) / 2` of the solution of (5.1). -/
theorem symmetrize {S : ℂ → ℕ} (hS : ∀ z, S (-conj z) = S z) (hτ : 0 < τ)
    (hg : IsPaleyWiener g (-τ) τ) (h0 : g 0 = 0)
    (hb : ∀ z, ‖g z‖ ≤ M * Real.exp (τ * |z.im|))
    (ho : ∀ z : ℂ, (S z : ℕ∞) ≤ analyticOrderAt (fun u => g u - u * cexp (-I * σ * u)) z) :
    ∃ G : ℂ → ℂ, IsPaleyWiener G (-τ) τ ∧ G 0 = 0 ∧ (∀ z, G (-conj z) = -conj (G z)) ∧
      (∀ z, ‖G z‖ ≤ M * Real.exp (τ * |z.im|)) ∧
      ∀ z : ℂ, (S z : ℕ∞) ≤ analyticOrderAt (fun u => G u - u * cexp (-I * σ * u)) z := by
  have hab : -τ ≤ τ := by linarith
  have hd := hg.differentiable hab
  refine ⟨fun z => 1 / 2 * g z + -(1 / 2) * conj (g (-conj z)), ?_, ?_, fun z => ?_, fun z => ?_,
    fun z => ?_⟩
  · exact isPaleyWiener_add hab (isPaleyWiener_const_mul hg _)
      (isPaleyWiener_const_mul (isPaleyWiener_neg_conj hg) _)
  · simp [h0]
  · simp [map_ofNat]
  · have h1 := hb (-conj z)
    have h2 : (-conj z).im = z.im := by simp
    rw [h2] at h1
    calc _ ≤ ‖1 / 2 * g z‖ + ‖-(1 / 2) * conj (g (-conj z))‖ := norm_add_le _ _
      _ = 1 / 2 * ‖g z‖ + 1 / 2 * ‖g (-conj z)‖ := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, norm_neg]; norm_num
      _ ≤ _ := by linarith [hb z]
  · set E : ℂ → ℂ := fun u => g u - u * cexp (-I * σ * u) with hE
    have hEd : Differentiable ℂ E := by fun_prop
    have h1 : (fun u => 1 / 2 * g u + -(1 / 2) * conj (g (-conj u)) - u * cexp (-I * σ * u)) =
        (fun _ : ℂ => (1 / 2 : ℂ)) • (E - fun u => conj (E (-conj u))) := by
      ext u
      simp only [hE, Pi.smul_apply', Pi.sub_apply, smul_eq_mul, map_sub, map_mul, map_neg,
        ← exp_conj, conj_I, conj_ofReal, conj_conj]
      have e : - -I * (σ : ℂ) * -u = -I * σ * u := by ring
      rw [e]; ring
    have hEc : Differentiable ℂ fun u => conj (E (-conj u)) := fun w => by
      have h2 : DifferentiableAt ℂ (fun w => E (-w)) (conj w) := (hEd.comp differentiable_neg) _
      simpa [Function.comp_def] using h2.conj_conj
    rw [h1, analyticOrderAt_smul analyticAt_const ((hEd.sub hEc).analyticAt z)]
    refine le_trans ?_ le_add_self
    refine le_trans (le_min (ho z) ?_) le_analyticOrderAt_sub
    have h3 := (ho (-conj z)).trans (order_neg_conj_le hEd z)
    rwa [hS] at h3

end Hormander

open Hormander in
/-- **Section 5**, conclusion: the second proof of sufficiency in Theorem 1.2, which does not use
Theorem 1.1. For every large `σ` the potential can be chosen so that
`z (w(z) - 1) ∈ PW([σ-τ,σ+τ])`, that is, (2.1) holds with `b = 0`. -/
theorem interpolation_inclusion_main (S : ℂ → ℕ) (hS : InLowerHalfPlane S)
    (hD : poissonSup S < ⊤) (c : ℝ) (hc : 0 < c) (hstrip : OutsideLogStrip S c) :
    ∃ τ σ₀ : ℝ, 0 < τ ∧ τ < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
      ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q ∧
        IsPaleyWiener (fun z => z * (jostFunction q z - 1)) (σ - τ) (σ + τ) := by
  obtain ⟨τ, hτ, h⟩ := interpolation_main (symmSet S) (symmSet_low hS) (poissonSup_symmSet hD) c hc
    (symmSet_strip hstrip)
  set M := Real.exp (-τ) / 2 with hMdef
  have hM0 : 0 < M := by positivity
  have hM : M * Real.exp τ < 1 := by
    rw [hMdef, div_mul_eq_mul_div, ← Real.exp_add]; norm_num
  obtain ⟨σ₀, h1⟩ := h (M ^ 2 / τ) (by positivity)
  refine ⟨τ, max σ₀ (τ + 1), hτ, lt_max_of_lt_right (by linarith), fun σ hσ => ?_⟩
  obtain ⟨g, hg, hη, hg0, hgo⟩ := h1 σ ((le_max_left _ _).trans hσ)
  have hστ : τ < σ := by linarith [(le_max_right _ _).trans hσ]
  have hb : ∀ z, ‖g z‖ ≤ M * Real.exp (τ * |z.im|) := fun z => by
    have := norm_le_of_paleyWiener hτ hg hη z
    rwa [mul_div_cancel₀ _ hτ.ne', Real.sqrt_sq hM0.le] at this
  obtain ⟨G, hG, hG0, hGs, hGb, hGo⟩ := symmetrize (symmSet_symm S) hτ hg hg0 hb hgo
  have hGd := hG.differentiable (by linarith)
  have hpw : IsPaleyWiener (fun z => z * (interpF σ G z - 1)) (σ - τ) (σ + τ) := by
    have h2 := isPaleyWiener_const_mul (hG.mul_exp σ) (-1)
    simp only [← mul_interpF hG0] at h2
    rwa [show -τ + σ = σ - τ by ring, add_comm τ σ] at h2
  have hne : ∀ z : ℂ, 0 ≤ z.im → interpF σ G z ≠ 0 := fun z hz h0 => by
    have := norm_interpF_sub_one_lt hGd hG0 hτ hστ.le hM0.le hM hGb hz
    rw [h0] at this; simp at this
  have hFd : Differentiable ℂ (interpF σ G) := differentiable_interpF hGd
  obtain ⟨q, hq, -, hE, hw⟩ := (jost_iff_main ((σ + τ) / 2) (by linarith) (interpF σ G)).2
    ⟨hFd, interpF_symm hGd hG0 hGs, fun z hz => hne z hz.le, fun x _ => hne x (by simp), by
      rw [(hFd.analyticAt 0).analyticOrderAt_eq_zero.2 (hne 0 (by simp))]; exact zero_le, 0, by
      have h2 := hpw.mono (a' := 0) (b' := 2 * ((σ + τ) / 2)) (by linarith) (by linarith)
        (by linarith)
      simpa using h2⟩
  refine ⟨q, hq, hE, fun z => ?_, by rw [hw]; exact hpw⟩
  by_cases hz : S z = 0
  · simp [hz]
  have hzi := hS z hz
  rw [resonanceMult, ite_eq_left hzi, hw]
  have h3 : (S z : ℕ∞) ≤ (symmSet S z : ℕ∞) := by
    have : S z ≤ symmSet S z := le_max_left _ _
    exact_mod_cast this
  exact h3.trans ((hGo z).trans (order_interpF hGd hG0 fun h => by simp [h] at hzi))

end HalfLine
