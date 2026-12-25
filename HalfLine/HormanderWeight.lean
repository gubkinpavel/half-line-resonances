module

public import HalfLine.HormanderIdentity

/-!
# Weights for Hörmander's estimate

`dbar g = g_x + i g_y` is twice the Cauchy-Riemann operator `∂̄`. `HWeight ψ κ` says that `ψ` is a
continuous weight for which the basic inequality `∫ κ |γ|² e^ψ ≤ ∫ |dbar γ|² e^ψ` holds for all test
functions. `HWeight.of_sides` gives this property for the weights that are twice continuously
differentiable on both sides of the real line, have `Δψ ≥ κ` there and a nonnegative jump of the
normal derivative.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff

namespace HalfLine

/-- `dbar g = g_x + i g_y`, twice the Cauchy-Riemann operator. -/
def dbar (g : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ g z 1 + I * fderiv ℝ g z I

namespace Hormander

/-- The point `x + iy`. -/
def pt (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

theorem continuous_pt : Continuous pt := Complex.equivRealProdCLM.symm.continuous

theorem measurePreserving_pt : MeasurePreserving pt :=
  Complex.volume_preserving_equiv_real_prod.symm

theorem measurableEmbedding_pt : MeasurableEmbedding pt :=
  Complex.measurableEquivRealProd.symm.measurableEmbedding

theorem integral_pt (F : ℂ → ℝ) : ∫ p, F (pt p) = ∫ z, F z :=
  measurePreserving_pt.integral_comp measurableEmbedding_pt F

theorem hasDerivAt_pt_fst (x y : ℝ) : HasDerivAt (fun t : ℝ => pt (t, y)) 1 x := by
  have h : (fun t : ℝ => pt (t, y)) = fun t : ℝ => (t : ℂ) + y * I := by
    ext t; simp [pt, Complex.ext_iff]
  rw [h]
  exact (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _

theorem hasDerivAt_pt_snd (x y : ℝ) : HasDerivAt (fun t : ℝ => pt (x, t)) I y := by
  have h : (fun t : ℝ => pt (x, t)) = fun t : ℝ => (x : ℂ) + t * I := by
    ext t; simp [pt, Complex.ext_iff]
  rw [h]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E}

theorem hasDerivAt_slice_fst {x y : ℝ} (hu : DifferentiableAt ℝ u (pt (x, y))) :
    HasDerivAt (fun t => u (pt (t, y))) (fderiv ℝ u (pt (x, y)) 1) x :=
  hu.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pt_fst x y)

theorem hasDerivAt_slice_snd {x y : ℝ} (hu : DifferentiableAt ℝ u (pt (x, y))) :
    HasDerivAt (fun t => u (pt (x, t))) (fderiv ℝ u (pt (x, y)) I) y :=
  hu.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pt_snd x y)

end Slice

/-- The two mixed second derivatives coincide. -/
theorem fderiv_fderiv_symm {γ : ℂ → ℂ} (hγ : ContDiff ℝ ∞ γ) (z : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ γ w 1) z I = fderiv ℝ (fun w => fderiv ℝ γ w I) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ γ) z :=
    ((hγ.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero) z
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  have h : IsSymmSndFDerivAt ℝ γ z :=
    (hγ.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  simpa using h.eq I 1

theorem exists_box {γ : ℂ → ℂ} (hs : HasCompactSupport γ) :
    ∃ R : ℝ, ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → pt p ∉ tsupport γ := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.exists_norm_le
  refine ⟨R + 1, fun p hp h => ?_⟩
  have h1 := hR _ h
  have h2 := (abs_re_le_norm (pt p)).trans h1
  have h3 := (abs_im_le_norm (pt p)).trans h1
  simp only [pt] at h2 h3
  rcases hp with hp | hp <;> linarith

/-- The real part (for `L = re`) or the imaginary part of a test function, in real coordinates. -/
theorem boxC2_of_test {γ : ℂ → ℂ} (hγ : ContDiff ℝ ∞ γ) {R : ℝ}
    (hR : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → pt p ∉ tsupport γ) (L : ℂ →L[ℝ] ℝ) :
    BoxC2 R (fun p => L (γ (pt p))) (fun p => L (fderiv ℝ γ (pt p) 1))
      (fun p => L (fderiv ℝ γ (pt p) I))
      (fun p => L (fderiv ℝ (fun w => fderiv ℝ γ w 1) (pt p) 1))
      (fun p => L (fderiv ℝ (fun w => fderiv ℝ γ w 1) (pt p) I))
      (fun p => L (fderiv ℝ (fun w => fderiv ℝ γ w I) (pt p) I)) := by
  have h1 : ∀ v : ℂ, ContDiff ℝ ∞ fun w => fderiv ℝ γ w v := fun v =>
    (hγ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h2 : ∀ v v' : ℂ, Continuous fun w => fderiv ℝ (fun w => fderiv ℝ γ w v) w v' := fun v v' =>
    ((h1 v).continuous_fderiv (by simp)).clm_apply continuous_const
  have d0 : Differentiable ℝ γ := hγ.differentiable (by simp)
  have d1 : ∀ v : ℂ, Differentiable ℝ fun w => fderiv ℝ γ w v := fun v =>
    (h1 v).differentiable (by simp)
  have cpt := continuous_pt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact L.continuous.comp (hγ.continuous.comp cpt)
  · exact L.continuous.comp ((h1 1).continuous.comp cpt)
  · exact L.continuous.comp ((h1 I).continuous.comp cpt)
  · exact L.continuous.comp ((h2 1 1).comp cpt)
  · exact L.continuous.comp ((h2 1 I).comp cpt)
  · exact L.continuous.comp ((h2 I I).comp cpt)
  · intro p hp; simp [image_eq_zero_of_notMem_tsupport (hR p hp)]
  · intro p hp; simp [fderiv_of_notMem_tsupport ℝ (hR p hp)]
  · intro p hp; simp [fderiv_of_notMem_tsupport ℝ (hR p hp)]
  · intro x y; exact L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_slice_fst (d0 _))
  · intro x y; exact L.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_slice_snd (d0 _))
  · intro x y; exact L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_slice_fst (d1 1 _))
  · intro x y; exact L.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_slice_snd (d1 1 _))
  · intro x y
    rw [fderiv_fderiv_symm hγ]
    exact L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_slice_fst (d1 I _))
  · intro x y; exact L.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_slice_snd (d1 I _))

theorem norm_dbar_sq (γ : ℂ → ℂ) (z : ℂ) :
    ‖dbar γ z‖ ^ 2 = ((fderiv ℝ γ z 1).re - (fderiv ℝ γ z I).im) ^ 2 +
      ((fderiv ℝ γ z 1).im + (fderiv ℝ γ z I).re) ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, dbar]
  simp
  ring

theorem integral_split {F : ℝ × ℝ → ℝ} (hF : Integrable F) :
    ∫ p, F p = (∫ p in {p : ℝ × ℝ | 0 < p.2}, F p) + ∫ p in {p : ℝ × ℝ | p.2 < 0}, F p := by
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  rw [← integral_add_compl hm hF]
  congr 1
  refine setIntegral_congr_set ?_
  have h0 : (volume : Measure (ℝ × ℝ)) {p | p.2 = 0} = 0 := by
    have : {p : ℝ × ℝ | p.2 = 0} = univ ×ˢ {0} := by ext p; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
  have hp' : p.2 ≠ 0 := hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_le_of_ne (not_lt.1 h) hp'
  · exact not_lt.2 (le_of_lt h)

end Hormander

/-- A continuous weight with the basic inequality of Hörmander's method, `Δψ ≥ κ > 0`. -/
structure HWeight (ψ κ : ℂ → ℝ) : Prop where
  cont : Continuous ψ
  contκ : Continuous κ
  pos : ∀ z, 0 < κ z
  ineq : ∀ γ : ℂ → ℂ, ContDiff ℝ ∞ γ → HasCompactSupport γ →
    ∫ z, κ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) ≤ ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z)

theorem continuous_dbar {γ : ℂ → ℂ} (hγ : ContDiff ℝ ∞ γ) : Continuous (dbar γ) := by
  have h1 : ∀ v : ℂ, Continuous fun w => fderiv ℝ γ w v := fun v =>
    (hγ.continuous_fderiv (by simp)).clm_apply continuous_const
  unfold dbar
  exact (h1 1).add (continuous_const.mul (h1 I))

theorem hasCompactSupport_dbar {γ : ℂ → ℂ} (hs : HasCompactSupport γ) :
    HasCompactSupport (dbar γ) :=
  hs.mono' fun z hz => by
    by_contra h
    exact hz (by simp [dbar, fderiv_of_notMem_tsupport ℝ h])

open Hormander in
theorem HWeight.of_sides {ψ κ : ℂ → ℝ} (hc : Continuous ψ) (hκ : Continuous κ)
    (hpos : ∀ z, 0 < κ z) {φ φx φy φxx φyy φ' φx' φy' φxx' φyy' : ℝ × ℝ → ℝ}
    (hφ : SideWeight (Ici 0) φ φx φy φxx φyy) (hφ' : SideWeight (Iic 0) φ' φx' φy' φxx' φyy')
    (h1 : ∀ p : ℝ × ℝ, 0 ≤ p.2 → ψ (pt p) = φ p) (h2 : ∀ p : ℝ × ℝ, p.2 ≤ 0 → ψ (pt p) = φ' p)
    (hj : ∀ x, φy' (x, 0) ≤ φy (x, 0))
    (l1 : ∀ p : ℝ × ℝ, 0 < p.2 → κ (pt p) ≤ φxx p + φyy p)
    (l2 : ∀ p : ℝ × ℝ, p.2 < 0 → κ (pt p) ≤ φxx' p + φyy' p) : HWeight ψ κ := by
  refine ⟨hc, hκ, hpos, fun γ hγ hs => ?_⟩
  obtain ⟨R, hR⟩ := exists_box hs
  have hp := boxC2_of_test hγ hR reCLM
  have hq := boxC2_of_test hγ hR imCLM
  have key := defect_nonneg hφ hφ' (fun x => by rw [← h1 _ le_rfl, h2 _ le_rfl]) hj hp hq
  have i1 : Integrable fun z => κ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) := by
    have := hγ.continuous
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (hs.mono fun z hz h => hz ?_)
    simp [h]
  have i2 : Integrable fun z => ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) := by
    have := continuous_dbar hγ
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hasCompactSupport_dbar hs).mono fun z hz h => hz ?_)
    simp [h]
  have iF : Integrable fun p => ‖dbar γ (pt p)‖ ^ 2 * Real.exp (ψ (pt p)) -
      κ (pt p) * ‖γ (pt p)‖ ^ 2 * Real.exp (ψ (pt p)) :=
    (measurePreserving_pt.integrable_comp_emb measurableEmbedding_pt).2 (i2.sub i1)
  rw [← sub_nonneg, ← integral_sub i2 i1, ← integral_pt, integral_split iF]
  have hle : ∀ (p : ℝ × ℝ) {χ χxx χyy : ℝ × ℝ → ℝ}, ψ (pt p) = χ p → κ (pt p) ≤ χxx p + χyy p →
      defect χ χxx χyy (fun p => reCLM (γ (pt p))) (fun p => reCLM (fderiv ℝ γ (pt p) 1))
        (fun p => reCLM (fderiv ℝ γ (pt p) I)) (fun p => imCLM (γ (pt p)))
        (fun p => imCLM (fderiv ℝ γ (pt p) 1)) (fun p => imCLM (fderiv ℝ γ (pt p) I)) p ≤
      ‖dbar γ (pt p)‖ ^ 2 * Real.exp (ψ (pt p)) - κ (pt p) * ‖γ (pt p)‖ ^ 2 * Real.exp (ψ (pt p)) := by
    intro p χ χxx χyy e1 e2
    have hn : ‖γ (pt p)‖ ^ 2 = (γ (pt p)).re ^ 2 + (γ (pt p)).im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [norm_dbar_sq, defect, e1, hn]
    simp only [reCLM_apply, imCLM_apply]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2
      (by positivity : 0 ≤ (γ (pt p)).re ^ 2 + (γ (pt p)).im ^ 2)) (Real.exp_pos (χ p)).le
    linarith
  refine key.trans (add_le_add ?_ ?_)
  · refine setIntegral_mono_on (integrableOn_upper (continuousOn_fields hφ hp hq).2.2.2
      (boxSupp_fields φ φx φy φxx φyy hp hq).2.2.2.2) iF.integrableOn
      (measurableSet_lt measurable_const measurable_snd) fun p hp => ?_
    exact hle p (h1 p (le_of_lt hp)) (l1 p hp)
  · refine setIntegral_mono_on (integrableOn_lower (continuousOn_fields hφ' hp hq).2.2.2
      (boxSupp_fields φ' φx' φy' φxx' φyy' hp hq).2.2.2.2) iF.integrableOn
      (measurableSet_lt measurable_snd measurable_const) fun p hp => ?_
    exact hle p (h2 p (le_of_lt hp)) (l2 p hp)

end HalfLine
