module

public import HalfLine.MarchenkoSmooth

/-!
# Approximation of the Marchenko multiplier

Every `g ∈ L²(0,L)` is a limit of smooth densities `gₙ` with compact support in `(0,L)`, and the
multipliers of `gₙ` converge in `L¹(ℝ)` to the multiplier of `g`, uniformly in `x ≥ 0`. We also prove
the stability of inverses on a compact set.
-/

@[expose] public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- `n2` is the norm in `L²(0,L)`. -/
theorem n2_eq_toReal {L : ℝ} {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Icc 0 L))) :
    n2 L g = (eLpNorm g 2 (volume.restrict (Icc 0 L))).toReal := by
  have h := hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [h, ENNReal.toReal_ofReal (by positivity), n2, Real.sqrt_eq_rpow]
  simp

theorem n1_le_n2 {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Icc 0 L))) :
    n1 L g ≤ √L * n2 L g := by
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Icc 0 L)) :=
    memLp_const 1
  have := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Icc 0 L)) (f := fun _ : ℝ => (1 : ℝ))
    (g := fun t => ‖g t‖) Real.HolderConjugate.two_two h1 (by simpa using hg.norm)
  simp only [norm_norm, norm_one, one_mul, Real.rpow_ofNat, one_pow] at this
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at this
  simpa [n1, n2, hL] using this

theorem n2_sub_le {L : ℝ} {f g : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Icc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Icc 0 L))) : n2 L f ≤ n2 L g + n2 L (fun t => f t - g t) := by
  have hs : MemLp (fun t => f t - g t) 2 (volume.restrict (Icc 0 L)) := hf.sub hg
  rw [n2_eq_toReal hf, n2_eq_toReal hg, n2_eq_toReal hs, ← ENNReal.toReal_add hg.eLpNorm_ne_top
    hs.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hg.eLpNorm_ne_top, hs.eLpNorm_ne_top⟩) ?_
  have := eLpNorm_add_le (f := g) (g := fun t => f t - g t) (p := 2)
    (μ := volume.restrict (Icc 0 L)) (by norm_num)
  refine le_trans (le_of_eq ?_) this
  congr 1; ext t; simp

/-- Smooth cutoff functions that tend to `1` on `(0,L)`. -/
theorem exists_cutoff {L : ℝ} (hL : 0 < L) (n : ℕ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo 0 L ∧
    (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧ ∀ t ∈ Icc (L / (n + 3)) (L - L / (n + 3)), ψ t = 1 := by
  have hn : (0 : ℝ) < n + 3 := by positivity
  have h1 : 0 < L / (n + 3) := by positivity
  have h2 : L / (n + 3) ≤ L / 3 := by gcongr; linarith
  obtain ⟨ψ, p1, -, p3, p4, p5, -⟩ := Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo
    (a := 0) (b := L / (n + 3)) (c := L - L / (n + 3)) (d := L) h1 (by linarith) (by linarith)
  refine ⟨ψ, p1, p3, fun t => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · exact (indicator_nonneg (fun _ _ => zero_le_one) t).trans (p4 t)
  · refine (p5 t).trans ?_
    by_cases h : t ∈ Ioo 0 L <;> simp [h]
  · have q1 := p4 t
    have q2 := p5 t
    have ht' : t ∈ Ioo 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [indicator_of_mem ht] at q1
    rw [indicator_of_mem ht'] at q2
    exact le_antisymm q2 q1

/-- Smooth densities with compact support in `(0,L)` are dense in `L²(0,L)`. -/
theorem exists_sm_approx {L : ℝ} {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Icc 0 L))) {ε : ℝ}
    (hε : 0 < ε) : ∃ f, Sm L f ∧ n2 L (fun t => f t - g t) ≤ ε := by
  rcases le_or_gt L 0 with hL | hL
  · refine ⟨0, ⟨contDiff_const, by simp⟩, ?_⟩
    have : volume.restrict (Icc 0 L) = 0 := by simp [hL]
    simp [n2, this, hε.le]
  -- a smooth approximation on the whole line
  have hg' : MemLp ((Icc 0 L).indicator g) 2 := memLp_indicator_pw hg
  obtain ⟨f₁, hf₁c, hf₁s, hf₁⟩ := hg'.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top (by norm_num)
    (half_pos hε)
  have hf₁m : MemLp f₁ 2 := hf₁s.continuous.memLp_of_hasCompactSupport hf₁c
  choose ψ hψs hψt hψ1 hψe using exists_cutoff hL
  have hψc : ∀ n, Continuous fun t => (ψ n t : ℂ) := fun n =>
    continuous_ofReal.comp (hψs n).continuous
  have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  -- the truncation error tends to zero
  have hlim : Tendsto (fun n => ∫ t in Icc 0 L, ‖((ψ n t : ℂ) - 1) * g t‖ ^ 2) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n => ∫ t in Icc 0 L, ‖((ψ n t : ℂ) - 1) * g t‖ ^ 2) atTop
        (𝓝 (∫ _ in Icc 0 L, (0 : ℝ))) by simpa using h
    have hm : ∀ n, AEStronglyMeasurable (fun t => ‖((ψ n t : ℂ) - 1) * g t‖ ^ 2)
        (volume.restrict (Icc 0 L)) := fun n =>
      (((hψc n).sub continuous_const).aestronglyMeasurable.mul hg.aestronglyMeasurable).norm.pow 2
    refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖ ^ 2) hm hgi
      (fun n => Eventually.of_forall fun t => ?_) ?_
    · have h1 : ‖(ψ n t : ℂ) - 1‖ ≤ 1 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hψ1 n t).1, (hψ1 n t).2]
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h1) 2
    · rw [← restrict_Ioo_eq_restrict_Icc]
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      have h1 : Tendsto (fun n : ℕ => L / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1.eventually_lt_const ht.1,
        h1.eventually_lt_const (by linarith [ht.2] : 0 < L - t)] with n h2 h3
      rw [hψe n t ⟨h2.le, by linarith⟩]; simp
  obtain ⟨n, hn⟩ := ((hlim.eventually_lt_const (by positivity : 0 < (ε / 2) ^ 2)).exists)
  refine ⟨fun t => (ψ n t : ℂ) * f₁ t, ⟨?_, ?_⟩, ?_⟩
  · exact (ofRealCLM.contDiff.comp (hψs n)).mul hf₁s
  · refine (closure_mono fun t ht => ?_).trans (hψt n)
    intro h0
    exact ht (by simp [h0])
  · have hb : ∀ t, ‖(ψ n t : ℂ)‖ ≤ 1 := fun t => by
      rw [norm_real, Real.norm_of_nonneg (hψ1 n t).1]; exact (hψ1 n t).2
    have m1 : MemLp (fun t => (ψ n t : ℂ) * (f₁ t - g t)) 2 (volume.restrict (Icc 0 L)) :=
      ((hf₁m.restrict _).sub hg).of_le ((hψc n).aestronglyMeasurable.mul
        ((hf₁m.restrict _).sub hg).aestronglyMeasurable) (Eventually.of_forall fun t => by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb t))
    have m2 : MemLp (fun t => ((ψ n t : ℂ) - 1) * g t) 2 (volume.restrict (Icc 0 L)) := by
      refine hg.of_le (((hψc n).sub continuous_const).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hψ1 n t).1, (hψ1 n t).2]
    have e : (fun t => (ψ n t : ℂ) * f₁ t - g t) =
        fun t => (ψ n t : ℂ) * (f₁ t - g t) + ((ψ n t : ℂ) - 1) * g t := by ext t; ring
    have s1 := n2_sub_le (m1.add m2) m2
    have s2 : n2 L (fun t => ((ψ n t : ℂ) - 1) * g t) ≤ ε / 2 := by
      rw [n2, Real.sqrt_le_left (by positivity)]; exact hn.le
    have s3 : n2 L (fun t => (ψ n t : ℂ) * (f₁ t - g t)) ≤ ε / 2 := by
      rw [n2_eq_toReal m1]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hf₁)
      have t1 : eLpNorm (fun t => (ψ n t : ℂ) * (f₁ t - g t)) 2 (volume.restrict (Icc 0 L)) ≤
          eLpNorm ((Icc 0 L).indicator g - f₁) 2 (volume.restrict (Icc 0 L)) := by
        refine eLpNorm_mono_ae m1.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
        rw [Pi.sub_apply, indicator_of_mem ht, norm_mul, norm_sub_rev]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb t)
      exact t1.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [e]
    refine s1.trans ?_
    have e2 : (fun t => ((fun t => (ψ n t : ℂ) * (f₁ t - g t)) +
        fun t => ((ψ n t : ℂ) - 1) * g t) t - ((ψ n t : ℂ) - 1) * g t) =
        fun t => (ψ n t : ℂ) * (f₁ t - g t) := by ext t; simp
    rw [e2]; linarith

/-- The stability of inverses. -/
theorem inverse_stable {R : Type*} [NormedRing R] [CompleteSpace R] {S T : R} {M ε : ℝ}
    (hS : IsUnit S) (hM : ‖Ring.inverse S‖ ≤ M) (hT : ‖T - S‖ ≤ ε) (hε : ε * M ≤ 1 / 2) (hM0 : 0 < M) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ 2 * M ∧ ‖Ring.inverse T - Ring.inverse S‖ ≤ 2 * M ^ 2 * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hT
  have hT1 : IsUnit T := by
    rcases subsingleton_or_nontrivial R with h | h
    · exact isUnit_of_subsingleton T
    obtain ⟨U, rfl⟩ := hS
    rw [Ring.inverse_unit] at hM
    have h2 : 0 < ‖(↑U⁻¹ : R)‖ := Units.norm_pos _
    have h1 : ‖T - U‖ < ‖(↑U⁻¹ : R)‖⁻¹ := by
      rw [← one_div, lt_div_iff₀ h2]
      calc _ ≤ ε * M := by gcongr
        _ < 1 := by linarith
    exact ⟨Units.ofNearby U T h1, rfl⟩
  have e : Ring.inverse T - Ring.inverse S = Ring.inverse T * (S - T) * Ring.inverse S := by
    rw [mul_sub, sub_mul, Ring.inverse_mul_cancel _ hT1, one_mul, mul_assoc,
      Ring.mul_inverse_cancel _ hS, mul_one]
  have h1 : ‖Ring.inverse T - Ring.inverse S‖ ≤ ‖Ring.inverse T‖ * ε * M := by
    rw [e]
    refine (norm_mul_le _ _).trans ?_
    gcongr
    refine (norm_mul_le _ _).trans ?_
    gcongr
    rwa [norm_sub_rev]
  have h2 : ‖Ring.inverse T‖ ≤ 2 * M := by
    have h3 := norm_sub_norm_le (Ring.inverse T) (Ring.inverse S)
    have h4 : ‖Ring.inverse T‖ * ε * M ≤ ‖Ring.inverse T‖ * (1 / 2) := by
      rw [mul_assoc]; gcongr
    linarith
  refine ⟨hT1, h2, h1.trans ?_⟩
  calc _ ≤ 2 * M * ε * M := by gcongr
    _ = _ := by ring

variable {Y : ℝ} [hY : Fact (0 < Y)] {L : ℝ} {f g : ℝ → ℂ}

theorem hat_sub (hf : MemLp f 2 (volume.restrict (Icc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Icc 0 L))) (hL : 0 ≤ L) (z : ℂ) :
    hat L (fun t => f t - g t) z = hat L f z - hat L g z := by
  have hi : ∀ {f : ℝ → ℂ}, MemLp f 2 (volume.restrict (Icc 0 L)) →
      IntervalIntegrable (fun t => f t * cexp (I * t * z)) volume 0 L := fun {f} hf => by
    have h1 : IntervalIntegrable f volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL).2 (integrableOn_pw hf)
    exact h1.mul_continuousOn (by fun_prop)
  rw [hat, hat, hat, ← intervalIntegral.integral_sub (hi hf) (hi hg)]
  congr 1; ext t; ring

/-- The distance between two multipliers in `L¹(ℝ)`. -/
theorem norm_phi0_sub_le (hf : Dat Y L f) (hg : Dat Y L g) {x : ℝ} (hx : 0 ≤ x) :
    ‖phi0 Y L f x - phi0 Y L g x‖ ≤ √(Real.pi / Y) * (cY Y L *
      (n2 L (fun t => f t - g t) + 2 * n1 L (fun t => f t - g t) / Y * n2 L g)) := by
  have h0 := hY.out
  set d : ℝ → ℂ := fun t => f t - g t
  have hd : MemLp d 2 (volume.restrict (Icc 0 L)) := hf.mem.sub hg.mem
  have hn := n1_nonneg L d
  obtain ⟨a1, a2⟩ := integral_hat_inv_le (c := 0) hf.L0 hd h0 (by simp : Y ≤ Y + (0 : ℂ).im)
  obtain ⟨b1, b2⟩ := integral_hat_inv_le (c := 0) hg.L0 hg.mem h0 (by simp : Y ≤ Y + (0 : ℂ).im)
  have key : ∀ u, ‖mpl L f (ln Y u) - mpl L g (ln Y u)‖ ≤
      ‖(ln Y u + 0)⁻¹‖ * ‖hat L d (-ln Y u)‖ +
        2 * n1 L d / Y * (‖(ln Y u + 0)⁻¹‖ * ‖hat L g (-ln Y u)‖) := by
    intro u
    have hl : Y ≤ (ln Y u).im := by simp
    set l := ln Y u
    have hYl : Y ≤ ‖l‖ := hl.trans (im_le_norm l)
    have hl1 : 0 < ‖l‖ := by linarith
    have hl0 : l ≠ 0 := norm_pos_iff.1 hl1
    have f1 := hf.half_le hl
    have g1 := hg.half_le hl
    have hF : Fh L g l - Fh L f l = -((hat L d l - hat L d 0) / l) := by
      rw [Fh_eq hl0, Fh_eq hl0, hat_sub hf.mem hg.mem hf.L0, hat_sub hf.mem hg.mem hf.L0]; ring
    have hF1 : ‖Fh L g l - Fh L f l‖ ≤ 2 * n1 L d / Y := by
      rw [hF, norm_neg, norm_div]
      have e1 := norm_hat_le hf.L0 hd (z := l) (y := 0) le_rfl (by linarith)
      have e2 := norm_hat_le hf.L0 hd (z := 0) (y := 0) le_rfl (by simp)
      rw [mul_zero, Real.exp_zero, mul_one] at e1 e2
      have e3 := (norm_sub_le (hat L d l) (hat L d 0)).trans (add_le_add e1 e2)
      gcongr; linarith
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e : mpl L f l - mpl L g l = (2 * Real.pi * I)⁻¹ * (l⁻¹ * (hat L d (-l) * (Fh L f l)⁻¹ +
        hat L g (-l) * ((Fh L g l - Fh L f l) * ((Fh L f l)⁻¹ * (Fh L g l)⁻¹)))) := by
      have h1 := hf.Fh_ne hl
      have h2 := hg.Fh_ne hl
      rw [mpl, mpl, hat_sub hf.mem hg.mem hf.L0]
      field_simp; ring
    have i1 : ‖(Fh L f l)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ (by linarith [f1.1]) two_pos]; linarith [f1.1]
    have i2 : ‖(Fh L g l)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ (by linarith [g1.1]) two_pos]; linarith [g1.1]
    have i3 : ‖((2 * Real.pi * I)⁻¹ : ℂ)‖ ≤ 1 / 4 := by
      have : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [norm_inv, this, inv_le_comm₀ (by positivity) (by norm_num)]
      linarith [Real.pi_gt_three]
    rw [e, add_zero, norm_mul, norm_mul]
    calc _ ≤ 1 / 4 * (‖l⁻¹‖ * (‖hat L d (-l)‖ * 2 +
          ‖hat L g (-l)‖ * (2 * n1 L d / Y * (2 * 2)))) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul]
          gcongr
      _ = 1 / 2 * (‖l⁻¹‖ * ‖hat L d (-l)‖) + 2 * n1 L d / Y * (‖l⁻¹‖ * ‖hat L g (-l)‖) := by ring
      _ ≤ _ := by
          have : 0 ≤ ‖l⁻¹‖ * ‖hat L d (-l)‖ := by positivity
          linarith
  rw [L1.norm_eq_integral_norm]
  have hle : ∀ᵐ u, ‖(phi0 Y L f x - phi0 Y L g x : LO) u‖ ≤
      ‖(ln Y u + 0)⁻¹‖ * ‖hat L d (-ln Y u)‖ +
        2 * n1 L d / Y * (‖(ln Y u + 0)⁻¹‖ * ‖hat L g (-ln Y u)‖) := by
    filter_upwards [Lp.coeFn_sub (phi0 Y L f x) (phi0 Y L g x), coeFn_mkL (hf.integrable_line x),
      coeFn_mkL (hg.integrable_line x)] with u e1 e2 e3
    rw [e1, Pi.sub_apply, phi0, phi0, e2, e3, ← sub_mul, norm_mul, norm_exp_line]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans (key u)
    nlinarith [mul_nonneg h0.le hx]
  refine (integral_mono_ae (L1.integrable_coeFn _).norm (a1.add (b1.const_mul _)) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add a1 (b1.const_mul _), integral_const_mul]
  calc _ ≤ √(Real.pi / Y) * (cY Y L * n2 L d) +
        2 * n1 L d / Y * (√(Real.pi / Y) * (cY Y L * n2 L g)) := by gcongr
    _ = _ := by ring

end HalfLine
