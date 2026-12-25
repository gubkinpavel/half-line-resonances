module

public import HalfLine.MarchenkoExist
public import HalfLine.MarchenkoUnit

/-!
# Existence of the potential

If `F(z) = 1 + (ib + ĝ(z))/z` has the properties of a Jost function, then `F` is the Jost function of a
real potential from `L²` with support in `[0,ℓ]`, `L = 2ℓ`.
-/

@[expose] public section

noncomputable section

open scoped BoundedContinuousFunction ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {Y : ℝ} [hY : Fact (0 < Y)] {L ℓ : ℝ} {g : ℝ → ℂ} {K : Finset ℝ}

theorem inv_mem_KY {k : ℂ} (hk : Y ≤ k.im) : k⁻¹ ∈ KY Y := by
  have h0 := hY.out
  have hk0 : k ≠ 0 := fun h => by rw [h, zero_im] at hk; linarith
  have h1 : 0 < ‖k‖ ^ 2 := by positivity
  change Y * ‖k⁻¹‖ ^ 2 ≤ -(k⁻¹).im
  rw [inv_im, normSq_eq_norm_sq, neg_div, neg_neg, norm_inv, inv_pow, ← div_eq_mul_inv]
  gcongr

theorem al_eq {x : ℝ} (hU : IsUnit (1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y))) :
    al Y L g x = 1 + Tm (phi0 Y L g x) (al Y L g x) := by
  have h1 := congrArg (fun T : XY Y →L[ℂ] XY Y => T 1) (Ring.mul_inverse_cancel _ hU)
  have h2 : al Y L g x - Tm (phi0 Y L g x) (al Y L g x) = 1 := h1
  rw [← h2]; abel

theorem al_unique {x : ℝ} (hU : IsUnit (1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y))) {G : XY Y}
    (hG : G = 1 + Tm (phi0 Y L g x) G) : G = al Y L g x := by
  have h1 := congrArg (fun T : XY Y →L[ℂ] XY Y => T G) (Ring.inverse_mul_cancel _ hU)
  have h2 : RI Y L g x (G - Tm (phi0 Y L g x) G) = G := h1
  have h3 : G - Tm (phi0 Y L g x) G = 1 := by nth_rw 1 [hG]; abel
  rw [h3] at h2
  exact h2.symm

/-- The solution of the Marchenko equation is symmetric. -/
theorem star_al (h : Dat Y L g) (hs : ∀ k, hat L g (-conj k) = -conj (hat L g k)) {x : ℝ}
    (hFs : ∀ k, Fh L g (-conj k) = conj (Fh L g k))
    (hU : IsUnit (1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y))) :
    star' (al Y L g x) = al Y L g x := by
  refine al_unique hU ?_
  rw [h.Tm_star hs hFs]
  have h1 := congrArg star' (al_eq hU)
  refine h1.trans ?_
  ext z
  simp [star'_apply]

/-- A potential is real if the Jost solution at one point `iκ` is real and does not vanish. -/
theorem real_of_jostA {q : ℝ → ℂ} (hq : EM q) {κ : ℝ}
    (h1 : ∀ x ∈ Icc 0 ℓ, conj (jostA q (κ * I) x) = jostA q (κ * I) x)
    (h2 : ∀ x ∈ Icc 0 ℓ, jostA q (κ * I) x ≠ 0) : ∀ᵐ x, x ∈ Ioo 0 ℓ → conj (q x) = q x := by
  have s1 := sol_fP hq (κ * I)
  have c1 := s1.fst.conj
  have c2 := s1.snd.conj
  have hE : ∀ x : ℝ, cexp (I * (κ * I) * x) = (Real.exp (-κ * x) : ℂ) := fun x => by
    push_cast; congr 1; linear_combination (κ * x : ℂ) * I_sq
  have e1 : ∀ x ∈ Icc 0 ℓ, conj (fP q (κ * I) x) = fP q (κ * I) x := fun x hx => by
    rw [fP, hE, map_mul, h1 x hx, conj_ofReal]
  have e2 : ∀ x ∈ Ioo 0 ℓ, conj (fP' q (κ * I) x) = fP' q (κ * I) x := fun x hx => by
    refine (c1.hasDerivAt c2.continuous x).unique
      ((s1.fst.hasDerivAt s1.snd.continuous x).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using e1 y ⟨hy.1.le, hy.2.le⟩
  filter_upwards [s1.snd.ae_hasDerivAt, c2.ae_hasDerivAt] with x d1 d2 hx
  have h3 := d2.unique (d1.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using e2 y hy))
  have hx' : x ∈ Icc 0 ℓ := ⟨hx.1.le, hx.2.le⟩
  rw [map_mul, e1 x hx'] at h3
  have hf : fP q (κ * I) x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (h2 x hx')
  have h4 := mul_right_cancel₀ hf h3
  have h5 : conj ((κ * I : ℂ) ^ 2) = (κ * I) ^ 2 := by simp [mul_pow]
  rw [map_sub, h5] at h4
  exact sub_left_injective h4

theorem jostA_ne_zero_of_large {q : ℝ → ℂ} (hq : EM q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hκ' : 4 * wtail q 0 0 ≤ κ) {x : ℝ} (hx : 0 ≤ x) : jostA q (κ * I) x ≠ 0 := by
  have hκ0 : 0 < κ := by linarith
  have h1 := norm_jostA_sub_one_le hq (k := κ * I) (K := κ⁻¹) (c := 0) (fun s hs => by
    have := norm_kap_le_inv (k := κ * I) (by simp [hκ0.ne']) (c := 0) le_rfl
      (by simp; exact hκ0.le) hs
    simpa [abs_of_pos hκ0] using this) x
  have h2 : wtail q 0 x ≤ wtail q 0 0 :=
    tail_anti (fun y => by positivity) (hq.mul_exp 0) hx
  have h3 : κ⁻¹ * wtail q 0 x ≤ 1 / 4 := by
    rw [inv_mul_le_iff₀ hκ0]; linarith
  have h4 : 0 ≤ κ⁻¹ * wtail q 0 x := mul_nonneg (by positivity)
    (tail_nonneg (fun y => by positivity) x)
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1
  have h5 : Real.exp (κ⁻¹ * wtail q 0 x) ≤ 3 :=
    (Real.exp_le_exp.2 (by linarith : κ⁻¹ * wtail q 0 x ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9])
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at h1
  nlinarith [Real.exp_pos (κ⁻¹ * wtail q 0 x)]

theorem jostA_ae_congr {q q' : ℝ → ℂ} (h : q =ᵐ[volume] q') (k : ℂ) : jostA q k = jostA q' k := by
  have hv : ∀ f, volt q k f = volt q' k f := fun f => funext fun x =>
    integral_congr_ae ((ae_restrict_of_ae h).mono fun y hy => by simp only [hy])
  have hn : ∀ n, voltIt q k n = voltIt q' k n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [voltIt, voltIt, ih, hv]
  ext x
  simp only [jostA, hn]

omit hY in
/-- **Existence in Theorem A.** -/
theorem exists_potential (hL : 0 ≤ L) (hg : MemLp g 2 (volume.restrict (Icc 0 L)))
    (hF : JData (Fh L g) K) (hs : ∀ k, hat L g (-conj k) = -conj (hat L g k)) (hℓ : L ≤ 2 * ℓ) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ supportEnd q ≤ ℓ ∧ jostFunction q = Fh L g := by
  set Y := 4 * n1 L g + 1
  have h0 : 0 < Y := by have := n1_nonneg L g; positivity
  have : Fact (0 < Y) := ⟨h0⟩
  have hb : 4 * n1 L g < Y := by simp [Y]
  have h : Dat Y L g := ⟨hL, hg, hb.le⟩
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hU : ∀ x, 0 ≤ x → IsUnit (1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y)) := fun x hx =>
    h.isUnit hF hs hx
  obtain ⟨p, hp, hp0, hA⟩ := exists_jostA h hb hU hℓ
  have hem := em_of_memLp hp hp0
  -- the potential is real
  set κ := max Y (max 1 (4 * wtail p 0 0))
  have hκ1 : Y ≤ κ := le_max_left _ _
  have hκ2 : 1 ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hκ3 : 4 * wtail p 0 0 ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  have hκi : Y ≤ (κ * I : ℂ).im := by simpa using hκ1
  have hreal := real_of_jostA (ℓ := ℓ) hem (κ := κ) (fun x hx => by
    rw [hA _ hκi ⟨_, inv_mem_KY hκi⟩ rfl x hx]
    have h1 := congrArg (fun G : XY Y => G ⟨_, inv_mem_KY hκi⟩) (star_al h hs hF.symm (hU x hx.1))
    simp only [star'_apply] at h1
    have h2 : refl Y ⟨_, inv_mem_KY hκi⟩ = ⟨_, inv_mem_KY hκi⟩ := Subtype.ext (by simp [refl])
    rwa [h2] at h1) fun x hx => jostA_ne_zero_of_large hem hκ2 hκ3 hx.1
  set q : ℝ → ℝ := fun x => (p x).re
  have hqp : cpx (ext0 q) =ᵐ[volume] p := by
    filter_upwards [hreal, Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume ℓ] with x h1 h2 h3
    by_cases hx : x ∈ Ioo 0 ℓ
    · simp only [cpx, ext0_of_pos hx.1, q]
      exact conj_eq_iff_re.1 (h1 hx)
    · have h4 : p x = 0 := hp0 x fun h4 =>
        hx ⟨lt_of_le_of_ne h4.1 (Ne.symm h2), lt_of_le_of_ne h4.2 h3⟩
      rcases le_or_gt x 0 with h5 | h5
      · simp [cpx, ext0_of_nonpos h5, h4]
      · simp [cpx, ext0_of_pos h5, h4, q]
  have hq0 : ∀ᵐ x ∂volume.restrict (Ioi 0), ℓ ≤ x → q x = 0 := by
    refine ae_restrict_of_ae ((Measure.ae_ne volume ℓ).mono fun x h1 h2 => ?_)
    simp [q, hp0 x fun h3 => h1 (le_antisymm h3.2 h2)]
  have hq : IsPotential q := ⟨hp.re.restrict _, ℓ, hq0⟩
  refine ⟨q, hq, supportEnd_le hℓ0 hq0, ?_⟩
  -- the Jost function on the half-plane `Im k ≥ Y`
  have hw : ∀ k : ℂ, Y ≤ k.im → jostFunction q k = Fh L g k := fun k hk => by
    obtain ⟨G, hG, hG1⟩ := h.exists_Fh_fixed
    rw [jostFunction_eq hq]
    simp only
    rw [jostA_ae_congr hqp, hA k hk ⟨_, inv_mem_KY hk⟩ rfl 0 ⟨le_rfl, hℓ0⟩, ← al_unique (hU 0 le_rfl) hG]
    exact hG1 k hk _ rfl
  have a1 : AnalyticOnNhd ℂ (jostFunction q) univ := fun z _ =>
    (differentiable_jost hq).analyticAt z
  have a2 : AnalyticOnNhd ℂ (Fh L g) univ := fun z _ => (differentiable_Fh hL hg).analyticAt z
  refine a1.eq_of_eventuallyEq a2 (z₀ := ((Y + 1 : ℝ) : ℂ) * I) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds
    (show Y < (((Y + 1 : ℝ) : ℂ) * I).im by simp)] with k hk using hw k hk.le

end HalfLine
