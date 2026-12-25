module

public import HalfLine.JostBounds
public import HalfLine.Pairing

/-!
# Analytic properties of the Jost function

The Jost function of a potential satisfies `JData`: its zeros in the open upper half-plane are
finitely many simple points `iκ`, and `i w'(iκ) = -N w(-iκ)` with `N > 0`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℝ}

theorem psi_axis_real (q : ℝ → ℝ) (κ x : ℝ) : psi q (κ * I) x = ((psi q (κ * I) x).re : ℂ) := by
  have h := psi_conj q (κ * I) x
  rw [show -conj (κ * I : ℂ) = κ * I by simp] at h
  exact (conj_eq_iff_re.1 h.symm).symm

/-- `∫₀^∞ ψ(x,iκ)² dx` is positive. -/
theorem integral_psi_sq (hq : IsPotential q) {κ : ℝ} (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧ ∫ x in Ioi (0 : ℝ), psi q (κ * I) x ^ 2 = A := by
  set g : ℝ → ℝ := fun x => (psi q (κ * I) x).re
  have hc : Continuous g := by
    have := (sol_psi hq (κ * I)).fst.continuous; fun_prop
  have hint : IntegrableOn (fun x => g x ^ 2) (Ioi 0) := by
    refine (integrableOn_psi_sq hq (z := κ * I) (by simpa using hκ)).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    simp only [g]
    rw [psi_axis_real, norm_real, Real.norm_eq_abs, sq_abs, ofReal_re]
  refine ⟨∫ x in Ioi (0 : ℝ), g x ^ 2, ?_, ?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hint]
    have hopen : IsOpen (Function.support (fun x => g x ^ 2) ∩ Ioi 0) :=
      ((hc.pow 2).isOpen_support).inter isOpen_Ioi
    refine hopen.measure_pos volume ⟨supportEnd q + 1, ?_, ?_⟩
    · have h1 := psi_ne_zero_right hq (κ * I) (x := supportEnd q + 1) (by linarith)
      rw [psi_axis_real] at h1
      exact pow_ne_zero 2 (by exact_mod_cast h1)
    · have := supportEnd_nonneg q
      simp only [mem_Ioi]; linarith
  · rw [← integral_complex_ofReal]
    congr 1; ext x; rw [psi_axis_real]; push_cast; rfl

/-- The derivative of the Jost function at an eigenvalue. -/
theorem jost_eig (hq : IsPotential q) {κ : ℝ} (hκ : 0 < κ) (h0 : jostFunction q (κ * I) = 0) :
    jostFunction q (-(κ * I)) ≠ 0 ∧ ∃ N : ℝ, 0 < N ∧
      I * deriv (jostFunction q) (κ * I) = -(N * jostFunction q (-(κ * I))) := by
  have hp : 0 < (κ * I : ℂ).im := by simpa using hκ
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hw := jost_wronskian hq (κ * I)
  rw [h0, zero_mul, zero_sub] at hw
  have hne : jostFunction q (-(κ * I)) ≠ 0 := by
    intro h; rw [h] at hw; simp [hκ.ne'] at hw
  obtain ⟨A, hA, eA⟩ := integral_psi_sq hq hκ
  have d1 := hasDerivAt_wr_fP (em_cpx hq) hp
  rw [show ∫ x in Ioi (0 : ℝ), fP (cpx (ext0 q)) (κ * I) x ^ 2 = A from eA] at d1
  have hP0 : fP (cpx (ext0 q)) (κ * I) 0 = 0 := (psi_zero hq _).trans h0
  have e : (fun k => wr (fP (cpx (ext0 q)) (κ * I)) (fP' (cpx (ext0 q)) (κ * I))
      (fP (cpx (ext0 q)) k) (fP' (cpx (ext0 q)) k) 0) =
      fun k => -psi' q (κ * I) 0 * jostFunction q k := by
    ext k
    rw [wr, hP0, ← psi_zero hq]; ring
  rw [e] at d1
  have d2 := (differentiable_jost hq (κ * I)).hasDerivAt.const_mul (-psi' q (κ * I) 0)
  have e1 := d1.unique d2
  refine ⟨hne, A, hA, ?_⟩
  have hP : psi' q (κ * I) 0 ≠ 0 := by
    intro h; rw [h] at hw; simp [hκ.ne'] at hw
  refine mul_left_cancel₀ hP ?_
  linear_combination I * e1 - A * hw

theorem finite_eigen (hq : IsPotential q) :
    {κ : ℝ | 0 < κ ∧ jostFunction q (κ * I) = 0}.Finite := by
  set A := nrm q * Real.exp (nrm q)
  have hA : 0 ≤ A := mul_nonneg (nrm_nonneg q) (Real.exp_pos _).le
  by_contra hinf
  have hsub : {κ : ℝ | 0 < κ ∧ jostFunction q (κ * I) = 0} ⊆ Icc 0 (1 + A) := by
    rintro κ ⟨hκ, h0⟩
    refine ⟨hκ.le, ?_⟩
    by_contra hlt
    push Not at hlt
    have hn : ‖(κ * I : ℂ)‖ = κ := by simp [abs_of_pos hκ]
    have h1 := norm_jost_sub_one_le_upper hq (z := κ * I) (by rw [hn]; linarith)
      (by simpa using hκ.le)
    rw [h0, zero_sub, norm_neg, norm_one, hn, le_div_iff₀ hκ] at h1
    linarith
  obtain ⟨c, -, hc⟩ := (show Set.Infinite _ from hinf).exists_accPt_of_subset_isCompact
    isCompact_Icc hsub
  have hfr : ∃ᶠ z in 𝓝[≠] (c * I : ℂ), jostFunction q z = 0 := by
    have ht : Tendsto (fun κ : ℝ => (κ * I : ℂ)) (𝓝[≠] c) (𝓝[≠] (c * I)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(Continuous.tendsto (by fun_prop) c).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
    refine ht.frequently ?_
    have := accPt_iff_frequently_nhdsNE.1 hc
    exact this.mono fun κ hκ => hκ.2
  have := ((differentiable_jost hq).differentiableOn.analyticOnNhd isOpen_univ)
    |>.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _) hfr
  exact jost_ne_zero_real hq one_ne_zero (this (mem_univ _))

/-- The Jost function of a potential has the properties `JData`. -/
theorem exists_jdata (hq : IsPotential q) : ∃ K : Finset ℝ,
    (∀ κ, κ ∈ K ↔ 0 < κ ∧ jostFunction q (κ * I) = 0) ∧ JData (jostFunction q) K := by
  have hK : ∀ κ, κ ∈ (finite_eigen hq).toFinset ↔ 0 < κ ∧ jostFunction q (κ * I) = 0 :=
    fun κ => by simp
  refine ⟨_, hK, differentiable_jost hq, jost_symm hq, fun κ h => ((hK κ).1 h).1,
    fun k hk h => ?_, fun κ h => ?_, fun x hx => jost_ne_zero_real hq hx, jost_deriv_zero hq,
    ⟨_, fun k hk h1 => norm_jost_sub_one_le_upper hq h1 hk⟩⟩
  · have h1 := jost_re_eq_zero hq hk h
    have h2 : k = (k.im : ℂ) * I := by apply Complex.ext <;> simp [h1]
    exact ⟨k.im, (hK _).2 ⟨hk, by rw [← h2]; exact h⟩, h2⟩
  · obtain ⟨h1, h2⟩ := (hK κ).1 h
    exact ⟨h2, jost_eig hq h1 h2⟩

theorem hasEigenvalues_iff (hq : IsPotential q) {K : Finset ℝ} (hK : ∀ κ ∈ K, 0 < κ) :
    HasEigenvalues q K ↔ ∀ κ, κ ∈ K ↔ 0 < κ ∧ jostFunction q (κ * I) = 0 := by
  constructor
  · intro h κ
    constructor
    · intro hκ
      obtain ⟨κ', h1, h2, h3⟩ := (isEigenvalue_iff_main q hq _).1 ((h (-κ ^ 2)).2 ⟨κ, hκ, rfl⟩)
      have : κ = κ' := (sq_eq_sq₀ (hK κ hκ).le h1.le).1 (by linarith)
      exact ⟨hK κ hκ, this ▸ h3⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨κ', h3, h4⟩ := (h (-κ ^ 2)).1 ((isEigenvalue_iff_main q hq _).2 ⟨κ, h1, rfl, h2⟩)
      have : κ = κ' := (sq_eq_sq₀ h1.le (hK κ' h3).le).1 (by linarith)
      exact this ▸ h3
  · intro h E
    rw [isEigenvalue_iff_main q hq]
    constructor
    · rintro ⟨κ, h1, h2, h3⟩; exact ⟨κ, (h κ).2 ⟨h1, h3⟩, h2⟩
    · rintro ⟨κ, h1, h2⟩; exact ⟨κ, ((h κ).1 h1).1, h2, ((h κ).1 h1).2⟩

theorem exists_hasEigenvalues (hq : IsPotential q) :
    ∃ K : Finset ℝ, (∀ κ ∈ K, 0 < κ) ∧ HasEigenvalues q K := by
  obtain ⟨K, hK, -⟩ := exists_jdata hq
  have hp : ∀ κ ∈ K, 0 < κ := fun κ h => ((hK κ).1 h).1
  exact ⟨K, hp, (hasEigenvalues_iff hq hp).2 hK⟩

theorem HasEigenvalues.jdata (hq : IsPotential q) {K : Finset ℝ} (hK : ∀ κ ∈ K, 0 < κ)
    (h : HasEigenvalues q K) : JData (jostFunction q) K := by
  obtain ⟨K', hK', hd⟩ := exists_jdata hq
  have : K = K' := by
    ext κ; rw [hK', ((hasEigenvalues_iff hq hK).1 h)]
  exact this ▸ hd

end HalfLine
