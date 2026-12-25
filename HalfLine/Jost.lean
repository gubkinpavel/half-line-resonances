module

public import HalfLine.Potential

/-!
# The Jost function

Existence and uniqueness of the Jost solution, the Jost function is entire, and its values at `z`
and `-z` are related by the Wronskian of the two Jost solutions.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℝ}

/-- The Jost solution `ψ(x,z)`. -/
abbrev psi (q : ℝ → ℝ) (z : ℂ) (x : ℝ) : ℂ := fP (cpx (ext0 q)) z x

/-- The derivative of the Jost solution. -/
abbrev psi' (q : ℝ → ℝ) (z : ℂ) (x : ℝ) : ℂ := fP' (cpx (ext0 q)) z x

theorem sol_psi (hq : IsPotential q) (z : ℂ) :
    Sol (cpx (ext0 q)) (z ^ 2) (psi q z) (psi' q z) := sol_fP (em_cpx hq) z

/-- Beyond the support `a(x,z) = 1`, and the tail `∫_x^∞ q a` vanishes. -/
theorem jostA_right (hq : IsPotential q) (z : ℂ) {x : ℝ} (hx : supportEnd q ≤ x) :
    jostA (cpx (ext0 q)) z x = 1 ∧ jostJ (cpx (ext0 q)) z x = 0 := by
  have h : ∀ᵐ y ∂volume.restrict (Ioi x), cpx (ext0 q) y = 0 := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 ((ext0_ae_eq_zero hq).mono fun y hy h => ?_)
    simp [cpx, hy (hx.trans_lt h)]
  constructor
  · rw [jostA_eq (em_cpx hq), volt, integral_eq_zero_of_ae, add_zero]
    filter_upwards [h] with y hy
    simp only [cpx] at hy
    simp [hy]
  · rw [jostJ, tail, integral_eq_zero_of_ae]
    filter_upwards [h] with y hy
    simp only [cpx] at hy
    simp [hy]

theorem psi_right (hq : IsPotential q) (z : ℂ) {x : ℝ} (hx : supportEnd q ≤ x) :
    psi q z x = cexp (I * z * x) ∧ psi' q z x = I * z * cexp (I * z * x) := by
  obtain ⟨h1, h2⟩ := jostA_right hq z hx
  simp only [psi, psi', fP, fP', h1, h2]
  constructor <;> ring

theorem isJostSolution_psi (hq : IsPotential q) (z : ℂ) :
    IsJostSolution q z (psi q z) (psi' q z) :=
  ⟨(sol_psi hq z).isSolution, supportEnd q, fun _ hx => (psi_right hq z hx).1⟩

/-- Uniqueness of the Jost solution on the half-line. -/
theorem IsJostSolution.unique (hq : IsPotential q) {z : ℂ} {f g f₁ g₁ : ℝ → ℂ}
    (h : IsJostSolution q z f g) (h₁ : IsJostSolution q z f₁ g₁) {x : ℝ} (hx : 0 ≤ x) :
    f x = f₁ x := by
  obtain ⟨hs, R, hR⟩ := h
  obtain ⟨hs₁, R₁, hR₁⟩ := h₁
  have hd := (hs.sol hq).sub (hs₁.sol hq)
  set X := max (max R R₁) 0
  have h0 : ∀ y, X ≤ y → (if 0 ≤ y then f y else f 0 + g 0 * y) -
      (if 0 ≤ y then f₁ y else f₁ 0 + g₁ 0 * y) = 0 := by
    intro y hy
    have h1 : 0 ≤ y := (le_max_right _ _).trans hy
    have h2 : R ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
    have h3 : R₁ ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
    simp [h1, hR y h2, hR₁ y h3]
  have hd' := hd.fst.hasDerivAt hd.snd.continuous (X + 1)
  have h1 := hd'.unique ((hasDerivAt_const (X + 1) (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds (by linarith : X < X + 1)] with y hy using h0 y (mem_Ioi.1 hy).le))
  have := hd.eq_zero (locallyIntegrable_glued hq _) (x₀ := X + 1) (h0 _ (by linarith)) h1 x
  simpa [hx, sub_eq_zero] using this

/-- The Jost function is `a(0,z)`. -/
theorem jostFunction_eq (hq : IsPotential q) :
    jostFunction q = fun z => jostA (cpx (ext0 q)) z 0 := by
  ext z
  have hex : ∃ c : ℂ, ∃ f g : ℝ → ℂ, IsJostSolution q z f g ∧ f 0 = c :=
    ⟨_, _, _, isJostSolution_psi hq z, rfl⟩
  obtain ⟨f, g, h, h0⟩ := Classical.epsilon_spec hex
  rw [jostFunction, ← h0, h.unique hq (isJostSolution_psi hq z) le_rfl]
  simp [psi, fP]

theorem psi_zero (hq : IsPotential q) (z : ℂ) : psi q z 0 = jostFunction q z := by
  rw [jostFunction_eq hq]; simp [psi, fP]

/-- `jostFunction_spec` of `Challenge.lean`. -/
theorem jostFunction_spec_main (q : ℝ → ℝ) (hq : IsPotential q) :
    Differentiable ℂ (jostFunction q) ∧ ∀ z : ℂ,
      (∃ f g : ℝ → ℂ, IsJostSolution q z f g ∧ f 0 = jostFunction q z) ∧
      ∀ f g : ℝ → ℂ, IsJostSolution q z f g → f 0 = jostFunction q z := by
  refine ⟨?_, fun z => ⟨⟨_, _, isJostSolution_psi hq z, psi_zero hq z⟩, fun f g h => ?_⟩⟩
  · rw [jostFunction_eq hq]; exact differentiable_jostA (em_cpx hq) 0
  · rw [h.unique hq (isJostSolution_psi hq z) le_rfl, psi_zero hq]

theorem differentiable_jost (hq : IsPotential q) : Differentiable ℂ (jostFunction q) :=
  (jostFunction_spec_main q hq).1

/-- The Jost function depends only on the class of the potential. -/
theorem jostFunction_congr {p : ℝ → ℝ} (hq : IsPotential q)
    (h : q =ᵐ[volume.restrict (Ioi 0)] p) : jostFunction q = jostFunction p := by
  ext z
  have hs : IsSolution p (z ^ 2) (psi q z) (psi' q z) := ?_
  · rw [← psi_zero hq]
    exact ((jostFunction_spec_main p (hq.congr h)).2 z).2 _ _ ⟨hs, (isJostSolution_psi hq z).2⟩
  obtain ⟨h1, h2, h3⟩ := (isJostSolution_psi hq z).1
  refine ⟨h1, h2, fun x hx => ⟨(h3 x hx).1, (h3 x hx).2.trans ?_⟩⟩
  congr 1
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h] with t ht
  rw [ht]

theorem jostFunction_zero : jostFunction 0 = fun _ => 1 := by
  rw [jostFunction_eq isPotential_zero]
  ext z
  exact (jostA_right isPotential_zero z supportEnd_zero.le).1

/-! ### Symmetry and the Wronskian -/

theorem jostA_conj_aux (z : ℂ) (s : ℝ) : kap (-conj z) s = conj (kap z s) := by
  rw [kap, kap, intervalIntegral, intervalIntegral, map_sub, ← integral_conj, ← integral_conj]
  congr 1 <;>
  · congr 1; ext v
    rw [← Complex.exp_conj]; congr 1; simp [conj_ofNat]

theorem voltIt_conj (V : ℝ → ℝ) (z : ℂ) (n : ℕ) (x : ℝ) :
    voltIt (cpx V) (-conj z) n x = conj (voltIt (cpx V) z n x) := by
  induction n generalizing x with
  | zero => simp [voltIt]
  | succ n ih =>
    rw [voltIt, voltIt, volt, volt, ← integral_conj]
    congr 1; ext y
    rw [jostA_conj_aux, ih]; simp

theorem jostA_conj (V : ℝ → ℝ) (z : ℂ) (x : ℝ) :
    jostA (cpx V) (-conj z) x = conj (jostA (cpx V) z x) := by
  rw [jostA, jostA, conj_tsum]
  exact tsum_congr fun n => voltIt_conj V z n x

theorem psi_conj (q : ℝ → ℝ) (z : ℂ) (x : ℝ) : psi q (-conj z) x = conj (psi q z x) := by
  simp only [psi, fP]
  rw [jostA_conj, map_mul, ← Complex.exp_conj]
  congr 2; simp

theorem jost_symm (hq : IsPotential q) (z : ℂ) :
    jostFunction q (-conj z) = conj (jostFunction q z) := by
  rw [← psi_zero hq, ← psi_zero hq, psi_conj]

/-- The Wronskian of `ψ(·,z)` and `ψ(·,-z)` at the point `0`. -/
theorem jost_wronskian (hq : IsPotential q) (z : ℂ) :
    jostFunction q z * psi' q (-z) 0 - psi' q z 0 * jostFunction q (-z) = -(2 * I * z) := by
  have := wr_fP (em_cpx hq) z 0
  rw [wr] at this
  rw [← psi_zero hq, ← psi_zero hq]
  exact this

theorem jost_ne_zero_real (hq : IsPotential q) {x : ℝ} (hx : x ≠ 0) : jostFunction q x ≠ 0 := by
  intro h
  have h1 := jost_symm hq x
  rw [h, conj_ofReal, map_zero] at h1
  have h2 := jost_wronskian hq x
  rw [h, h1] at h2
  simp [hx] at h2

theorem jost_deriv_zero (hq : IsPotential q) (h : jostFunction q 0 = 0) :
    deriv (jostFunction q) 0 ≠ 0 := by
  intro h'
  have hw := (differentiable_jost hq 0).hasDerivAt
  have hp : Differentiable ℂ fun z => psi' q z 0 := by
    have h1 := differentiable_jostA (em_cpx hq) 0
    have h2 := differentiable_jostJ (em_cpx hq) 0
    unfold psi' fP'
    fun_prop
  have e : (fun z => jostFunction q z * psi' q (-z) 0 - psi' q z 0 * jostFunction q (-z)) =
      fun z => -(2 * I * z) := funext (jost_wronskian hq)
  have hw' : HasDerivAt (fun z => jostFunction q (-z)) (-deriv (jostFunction q) 0) 0 := by
    have := (differentiable_jost hq (-0)).hasDerivAt.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    simpa [Function.comp_def] using this
  have hp1 := (hp 0).hasDerivAt
  have hp2 : DifferentiableAt ℂ (fun z => psi' q (-z) 0) 0 :=
    (hp.comp differentiable_neg) 0
  have d1 := (hw.mul hp2.hasDerivAt).sub (hp1.mul hw')
  have d2 : HasDerivAt (fun z : ℂ => -(2 * I * z)) (-(2 * I)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * I)).fun_neg
  have := (e ▸ (show HasDerivAt (fun z => jostFunction q z * psi' q (-z) 0 -
    psi' q z 0 * jostFunction q (-z)) _ 0 from d1)).unique d2
  simp [h, h'] at this

theorem jost_order_zero_le (hq : IsPotential q) : analyticOrderAt (jostFunction q) 0 ≤ 1 := by
  have ha := (differentiable_jost hq).analyticAt 0
  by_cases h : jostFunction q 0 = 0
  · have := (ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (jost_deriv_zero hq h)).le
    simpa [h] using this
  · rw [ha.analyticOrderAt_eq_zero.2 h]; exact zero_le_one

end HalfLine
