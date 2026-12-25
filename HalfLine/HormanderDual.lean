module

public import HalfLine.HormanderWeight

/-!
# Weak solutions of the inhomogeneous Cauchy-Riemann equation

The duality argument in Hörmander's method: the basic inequality for a weight `ψ` and the Riesz
representation theorem give a weak solution of `dbar u = v` with
`∫ |u|² e^{-ψ} ≤ ∫ |v|² κ⁻¹ e^{-ψ}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff ENNReal ComplexConjugate

namespace HalfLine

namespace Hormander

/-- The Riesz representation theorem on the range of a linear map. -/
theorem riesz_range {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : V →ₗ[ℂ] H) (l : V →ₗ[ℂ] ℂ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ b, ‖l b‖ ≤ C * ‖T b‖) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ b, inner ℂ w (T b) = l b := by
  have hker : LinearMap.ker T ≤ LinearMap.ker l := fun b hb => by
    have hb' : T b = 0 := hb
    have := h b
    rw [hb', norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let l' : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ l hker).comp T.quotKerEquivRange.symm.toLinearMap
  have hl' : ∀ b, l' ⟨T b, b, rfl⟩ = l b := fun b => by
    have : T.quotKerEquivRange.symm ⟨T b, b, rfl⟩ = (LinearMap.ker T).mkQ b := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [l', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
    simp
  have hb : ∀ x : LinearMap.range T, ‖l' x‖ ≤ C * ‖x‖ := by
    rintro ⟨_, b, rfl⟩
    rw [hl']; exact h b
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range T) (l'.mkContinuous C hb)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm g, ?_, fun b => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hgn]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · rw [InnerProductSpace.toDual_symm_apply]
    have := hg ⟨T b, b, rfl⟩
    rw [this]
    exact hl' b

/-- The space of test functions. -/
def testFun : Submodule ℂ (ℂ → ℂ) where
  carrier := {γ | ContDiff ℝ ∞ γ ∧ HasCompactSupport γ}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨contDiff_const.smul h.1, h.2.smul_left (f := fun _ => c)⟩

theorem dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dbar (f + g) z = dbar f z + dbar g z := by
  rw [dbar, fderiv_add hf hg]; simp [dbar]; ring

theorem dbar_smul {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    dbar (c • f) z = c * dbar f z := by
  rw [dbar, fderiv_const_smul hf]; simp [dbar]; ring

variable {ψ κ : ℂ → ℝ}

theorem memLp_test (hψ : Continuous ψ) (γ : testFun) :
    MemLp (fun z => dbar γ.1 z * (Real.exp (ψ z / 2) : ℂ)) 2 := by
  have := continuous_dbar γ.2.1
  refine Continuous.memLp_of_hasCompactSupport (by fun_prop)
    ((hasCompactSupport_dbar γ.2.2).mono fun z hz h => hz ?_)
  simp [h]

/-- The map `γ ↦ dbar γ e^{ψ/2}` into `L²`. -/
def testMap (hψ : Continuous ψ) : testFun →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun γ := (memLp_test hψ γ).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    congr 1
    ext z
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [dbar_add (f.2.1.differentiable (by simp) z) (g.2.1.differentiable (by simp) z)]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    ext z
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [dbar_smul (f.2.1.differentiable (by simp) z)]
    ring

/-- The functional `γ ↦ -∫ v γ`. -/
def testFunctional {v : ℂ → ℂ} (hv : Continuous v) : testFun →ₗ[ℂ] ℂ where
  toFun γ := -∫ z, v z * γ.1 z
  map_add' f g := by
    have h : ∀ f : testFun, Integrable fun z => v z * f.1 z := fun f => by
      have := f.2.1.continuous
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) f.2.2.mul_left
    rw [← neg_add, ← integral_add (h f) (h g)]
    simp [mul_add]
  map_smul' c f := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg]
    rw [← integral_const_mul]
    congr 2; ext z; ring

theorem norm_testMap_sq (hψ : Continuous ψ) (γ : testFun) :
    ‖testMap hψ γ‖ ^ 2 = ∫ z, ‖dbar γ.1 z‖ ^ 2 * Real.exp (ψ z) := by
  have h := (memLp_test hψ γ).coeFn_toLp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [show (testMap hψ γ : ℂ → ℂ) z = _ from hz, inner_self_eq_norm_sq, norm_mul, mul_pow,
    norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  congr 2; push_cast; ring

/-- The Cauchy-Schwarz inequality with the weights `κ e^ψ` and `κ⁻¹ e^{-ψ}`. -/
theorem norm_testFunctional_le (hw : HWeight ψ κ) {v : ℂ → ℂ} (hv : Continuous v) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * (κ z)⁻¹ * Real.exp (-ψ z)) ≤ ENNReal.ofReal M)
    (γ : testFun) : ‖testFunctional hv γ‖ ≤ √M * ‖testMap hw.cont γ‖ := by
  have hψ := hw.cont
  have hκ := hw.contκ
  have hκ0 := fun z => (hw.pos z).ne'
  have hγ := γ.2.1.continuous
  set a : ℂ → ℝ := fun z => ‖v z‖ ^ 2 * (κ z)⁻¹ * Real.exp (-ψ z)
  set b : ℂ → ℝ := fun z => κ z * ‖γ.1 z‖ ^ 2 * Real.exp (ψ z)
  have a0 : ∀ z, 0 ≤ a z := fun z => by have := (hw.pos z).le; positivity
  have b0 : ∀ z, 0 ≤ b z := fun z => by have := (hw.pos z).le; positivity
  have ca : Continuous a := by fun_prop (disch := exact hκ0 _)
  have cb : Continuous b := by fun_prop
  have ia : Integrable a := ⟨ca.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall a0)]; exact hM.trans_lt ENNReal.ofReal_lt_top⟩
  have ib : Integrable b := cb.integrable_of_hasCompactSupport
    (γ.2.2.mono fun z hz h => hz (by simp [b, h]))
  have hab : ∀ z, ‖v z * γ.1 z‖ = √(a z) * √(b z) := fun z => by
    rw [← Real.sqrt_mul (a0 z), eq_comm, Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (a0 z) (b0 z))
      (norm_nonneg _), norm_mul]
    have h1 : Real.exp (-ψ z) * Real.exp (ψ z) = 1 := by rw [← Real.exp_add]; simp
    have h2 : (κ z)⁻¹ * κ z = 1 := inv_mul_cancel₀ (hκ0 z)
    simp only [a, b]
    linear_combination ((‖v z‖ ^ 2 * ‖γ.1 z‖ ^ 2) * ((κ z)⁻¹ * κ z)) * h1 +
      (‖v z‖ ^ 2 * ‖γ.1 z‖ ^ 2) * h2
  have ha1 : ∫ z, a z ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall a0) ca.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 hM
  have hms : ∀ {c : ℂ → ℝ}, Continuous c → (∀ z, 0 ≤ c z) → Integrable c →
      MemLp (fun z => √(c z)) (ENNReal.ofReal 2) := fun hc h0 hi => by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [Real.sq_sqrt (h0 _)] using hi
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun z => Real.sqrt_nonneg (a z)) (.of_forall fun z => Real.sqrt_nonneg (b z))
    (hms ca a0 ia) (hms cb b0 ib)
  simp only [Real.rpow_two, Real.sq_sqrt (a0 _), Real.sq_sqrt (b0 _), ← Real.sqrt_eq_rpow] at hcs
  calc ‖testFunctional hv γ‖ = ‖∫ z, v z * γ.1 z‖ := norm_neg _
    _ ≤ ∫ z, ‖v z * γ.1 z‖ := norm_integral_le_integral_norm _
    _ = ∫ z, √(a z) * √(b z) := by simp_rw [hab]
    _ ≤ √(∫ z, a z) * √(∫ z, b z) := hcs
    _ ≤ √M * √(‖testMap hw.cont γ‖ ^ 2) := by
      gcongr
      rw [norm_testMap_sq]
      exact hw.ineq _ γ.2.1 γ.2.2
    _ = _ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- **Hörmander's estimate**, weak form. -/
theorem exists_weak_solution (hw : HWeight ψ κ) {v : ℂ → ℂ} (hv : Continuous v) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * (κ z)⁻¹ * Real.exp (-ψ z)) ≤ ENNReal.ofReal M) :
    ∃ u : ℂ → ℂ, AEStronglyMeasurable u ∧
      ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) ≤ ENNReal.ofReal M ∧
      ∀ γ : ℂ → ℂ, ContDiff ℝ ∞ γ → HasCompactSupport γ →
        ∫ z, u z * dbar γ z = -∫ z, v z * γ z := by
  obtain ⟨w, hwn, hw'⟩ := riesz_range (testMap hw.cont) (testFunctional hv) (Real.sqrt_nonneg M)
    (norm_testFunctional_le hw hv hM0 hM)
  have hψ := hw.cont
  refine ⟨fun z => conj (w z) * (Real.exp (ψ z / 2) : ℂ), ?_, ?_, fun γ h1 h2 => ?_⟩
  · exact (continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · have h : ∀ z, ‖conj (w z) * (Real.exp (ψ z / 2) : ℂ)‖ ^ 2 * Real.exp (-ψ z) = ‖w z‖ ^ 2 := by
      intro z
      rw [norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      push_cast
      rw [show 2 * (ψ z / 2) + -ψ z = 0 by ring, Real.exp_zero, mul_one]
    simp_rw [h]
    have hi : Integrable fun z => ‖w z‖ ^ 2 := by
      simpa using (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e : ∫ z, ‖w z‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      simp_rw [inner_self_eq_norm_sq]
    rw [e]
    calc ‖w‖ ^ 2 ≤ √M ^ 2 := by gcongr
      _ = M := Real.sq_sqrt hM0
  · have h := hw' ⟨γ, h1, h2⟩
    change _ = -∫ z, v z * γ z at h
    rw [← h, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_test hψ ⟨γ, h1, h2⟩).coeFn_toLp] with z hz
    rw [show (testMap hψ ⟨γ, h1, h2⟩ : ℂ → ℂ) z = _ from hz, RCLike.inner_apply]
    ring

end Hormander

end HalfLine
