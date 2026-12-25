module

public import HalfLine.InclNecessityScale

/-!
# Necessity in Theorem 1.2 (beginning of Section 4)
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℝ} {S : ℂ → ℕ}

/-! ### Monotonicity of the Poisson density -/

theorem poissonSup_mono {S R : ℂ → ℕ} (h : ∀ z, S z ≤ R z) : poissonSup S ≤ poissonSup R := by
  refine iSup_mono fun x => _root_.tsum_le_tsum fun z => ?_
  gcongr
  exact h z

/-! ### Zeros of the Jost function -/

theorem jost_order_ne_top (hq : IsPotential q) (z : ℂ) :
    analyticOrderAt (jostFunction q) z ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  have hd := (jostFunction_spec_main q hq).1
  have h1 := (hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (g := fun _ => 0) analyticOnNhd_const h
  refine jost_ne_zero_real hq one_ne_zero ?_
  exact congrFun h1 _

theorem resonanceMult_ne_zero_iff (hq : IsPotential q) (z : ℂ) :
    resonanceMult q z ≠ 0 ↔ z.im < 0 ∧ jostFunction q z = 0 := by
  unfold resonanceMult
  split_ifs with h
  · rw [((jostFunction_spec_main q hq).1.analyticAt z).analyticOrderAt_ne_zero]; simp [h]
  · simp [h]

/-- The full multiset of resonances with natural multiplicities. -/
def resNat (q : ℝ → ℝ) (z : ℂ) : ℕ := (resonanceMult q z).toNat

theorem hasResonanceSet_resNat (hq : IsPotential q) : HasResonanceSet q (resNat q) := fun z => by
  refine (ENat.natCast_toNat ?_).symm
  unfold resonanceMult
  split_ifs
  · exact jost_order_ne_top hq z
  · exact ENat.zero_ne_top

theorem le_resNat (hq : IsPotential q) (h : InResonanceSet S q) (z : ℂ) : S z ≤ resNat q z := by
  have := h z
  rw [hasResonanceSet_resNat hq z] at this
  exact_mod_cast this

/-- Boundedness of the Poisson density. If `w(0) = 0`, Lemma 3.1 is applied to (3.4). -/
theorem poissonSup_lt_top (hq : IsPotential q) (hE : NoEigenvalues q) (h : InResonanceSet S q) :
    poissonSup S < ⊤ := by
  have hR := hasResonanceSet_resNat hq
  refine (poissonSup_mono (le_resNat hq h)).trans_lt ?_
  by_cases h0 : jostFunction q 0 = 0
  · obtain ⟨q₁, h1, h2, -, h4, -, h6, -⟩ := exists_remove_zero hq hE h0 hR
    exact (poissonSup_mono fun z => Nat.le_add_right _ _).trans_lt
      (phase_derivative_main q₁ h1 h2 h4 _ h6).1
  · exact (phase_derivative_main q hq hE h0 _ hR).1

/-- The zeros of the Jost function in a compact set are finite in number. -/
theorem finite_zeros_ball (hq : IsPotential q) (r : ℝ) :
    {z : ℂ | jostFunction q z = 0 ∧ ‖z‖ ≤ r}.Finite := by
  by_contra hinf
  obtain ⟨z, -, hz⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact
    (isCompact_closedBall (0 : ℂ) r) fun z hz => by simpa using hz.2
  have hd := (jostFunction_spec_main q hq).1
  rw [accPt_iff_frequently_nhdsNE] at hz
  have h1 := (hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (g := fun _ => 0) analyticOnNhd_const (hz.mono fun w hw => hw.1)
  exact jost_ne_zero_real hq one_ne_zero (congrFun h1 _)

/-! ### The logarithmic strip -/

/-- A potential with `ℓ(q) = 0` has no resonances. -/
theorem jost_ne_zero_of_supportEnd (hq : IsPotential q) (h : supportEnd q = 0) {z : ℂ}
    (hz : z ≠ 0) : jostFunction q z ≠ 0 := by
  obtain ⟨g, -, hg⟩ := jost_pw hq
  simp only [h, mul_zero, intervalIntegral.integral_same] at hg
  have h1 := hg 0
  have h2 := hg z
  rw [zero_mul, zero_sub, neg_eq_zero] at h1
  rw [h1, sub_zero, mul_eq_zero, sub_eq_zero] at h2
  rw [h2.resolve_left hz]; exact one_ne_zero

theorem log_scale_le {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 ≤ s) :
    min 1 ℓ * Real.log (Real.exp 1 + s) ≤ Real.log (Real.exp 1 + ℓ * s) := by
  have he := Real.exp_pos 1
  have h1 : 0 ≤ Real.log (Real.exp 1 + s) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp 1])
  rcases le_total 1 ℓ with h | h
  · rw [min_eq_left h, one_mul]
    exact Real.log_le_log (by positivity) (by nlinarith)
  · rw [min_eq_right h]
    have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 he)
      (mem_Ioi.2 (by positivity : 0 < Real.exp 1 + s)) (sub_nonneg.2 h) hℓ.le (by ring)
    simp only [smul_eq_mul, Real.log_exp, mul_one] at h2
    rw [show (1 - ℓ) * Real.exp 1 + ℓ * (Real.exp 1 + s) = Real.exp 1 + ℓ * s by ring] at h2
    linarith

theorem log_e_add_le_two {r : ℝ} (hr : Real.exp 1 ≤ r) :
    Real.log (Real.exp 1 + r) ≤ 2 * Real.log r := by
  have he := Real.add_one_le_exp 1
  rw [show 2 * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by linarith) (by nlinarith)

/-- All but finitely many resonances are outside a logarithmic region, by (1.7) for the scaled
potential. -/
theorem finite_in_strip (hq : IsPotential q) (hℓ : 0 < supportEnd q) :
    {z : ℂ | resonanceMult q z ≠ 0 ∧ -z.im < min 1 (supportEnd q) / (4 * supportEnd q) *
      Real.log (Real.exp 1 + ‖z‖)}.Finite := by
  set ℓ := supportEnd q with hℓ'
  have hq' := isPotential_scalePot hq hℓ
  have h1 := strip_lower_main (scalePot ℓ q) hq' (supportEnd_scalePot hq hℓ) 0
  have hinj : InjOn (fun z : ℂ => (ℓ : ℂ) * z) univ :=
    (mul_right_injective₀ (ofReal_ne_zero.2 hℓ.ne')).injOn
  have h2 := h1.preimage (hinj.mono (subset_univ _))
  refine (h2.union (finite_zeros_ball hq (Real.exp 1 / ℓ))).subset ?_
  rintro z ⟨hz, hlt⟩
  obtain ⟨him, h0⟩ := (resonanceMult_ne_zero_iff hq z).1 hz
  by_cases hr : ‖z‖ ≤ Real.exp 1 / ℓ
  · exact Or.inr ⟨h0, hr⟩
  left
  push Not at hr
  rw [div_lt_iff₀' hℓ] at hr
  have hn : ‖(ℓ : ℂ) * z‖ = ℓ * ‖z‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hℓ.le]
  change resonanceMult (scalePot ℓ q) (ℓ * z) ≠ 0 ∧ _
  refine ⟨(resonanceMult_ne_zero_iff hq' _).2 ⟨?_, ?_⟩, ?_⟩
  · rw [im_ofReal_mul]; exact mul_neg_of_pos_of_neg hℓ him
  · rw [jostFunction_scalePot hq hℓ, h0]
  rw [hn, im_ofReal_mul]
  have h3 := log_scale_le hℓ (norm_nonneg z)
  have h4 := log_e_add_le_two hr.le
  have h5 : 1 ≤ Real.log (ℓ * ‖z‖) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr.le
  have h6 := Real.log_nonneg h5
  have h7 : ℓ * -z.im < 1 / 4 * (min 1 ℓ * Real.log (Real.exp 1 + ‖z‖)) := by
    have := mul_lt_mul_of_pos_left hlt hℓ
    refine this.trans_le (le_of_eq ?_)
    field_simp
  linarith

theorem exists_strip_of_finite {A : Set ℂ} (hA : A.Finite) (h : ∀ z ∈ A, z.im < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ A, c * Real.log (Real.exp 1 + ‖z‖) ≤ -z.im := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun z hz => hz.elim⟩
  | @insert a B _ _ ih =>
    obtain ⟨c, hc, h1⟩ := ih fun z hz => h z (mem_insert_of_mem _ hz)
    have ha := h a (mem_insert _ _)
    have hl : ∀ z : ℂ, 0 < Real.log (Real.exp 1 + ‖z‖) := fun z =>
      Real.log_pos (by linarith [Real.add_one_le_exp 1, norm_nonneg z])
    refine ⟨min c (-a.im / Real.log (Real.exp 1 + ‖a‖)), lt_min hc (div_pos (by linarith) (hl a)),
      fun z hz => ?_⟩
    rcases mem_insert_iff.1 hz with rfl | hz
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hl _).le).trans
        (div_mul_cancel₀ _ (hl _).ne').le
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hl z).le).trans (h1 z hz)

/-- The strip condition for the resonances. -/
theorem exists_outsideLogStrip (hq : IsPotential q) (h : InResonanceSet S q) :
    ∃ c : ℝ, 0 < c ∧ OutsideLogStrip S c := by
  have hres : ∀ z, S z ≠ 0 → resonanceMult q z ≠ 0 := fun z hz h0 => by
    have := h z
    rw [h0] at this
    exact hz (by exact_mod_cast le_antisymm this zero_le)
  rcases (supportEnd_nonneg q).eq_or_lt with h0 | hℓ
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := (resonanceMult_ne_zero_iff hq z).1 (hres z hz)
    refine absurd h2 (jost_ne_zero_of_supportEnd hq h0.symm ?_)
    rintro rfl; simp at h1
  · obtain ⟨c, hc, h1⟩ := exists_strip_of_finite (finite_in_strip hq hℓ)
      fun z hz => ((resonanceMult_ne_zero_iff hq z).1 hz.1).1
    set c₁ := min 1 (supportEnd q) / (4 * supportEnd q)
    have hc₁ : 0 < c₁ := div_pos (lt_min one_pos hℓ) (by positivity)
    refine ⟨min c c₁, lt_min hc hc₁, fun z hz => ?_⟩
    have hl : 0 < Real.log (Real.exp 1 + ‖z‖) :=
      Real.log_pos (by linarith [Real.add_one_le_exp 1, norm_nonneg z])
    by_cases hz' : -z.im < c₁ * Real.log (Real.exp 1 + ‖z‖)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hl.le).trans (h1 z ⟨hres z hz, hz'⟩)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le).trans (not_lt.1 hz')

end HalfLine
