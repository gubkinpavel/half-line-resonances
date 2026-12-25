module

public import HalfLine.LineBounds

/-!
# The Marchenko curve for smooth densities

If `g` is smooth with compact support in `(0,L)`, then `ĝ(-l)` decays on the line `Im l = Y` faster than
any power of `l`. Hence `x ↦ ψ e^{2ilx}` is twice differentiable as a map into `L¹(ℝ)`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

theorem norm_exp_sub_one_le' (w : ℂ) : ‖cexp w - 1‖ ≤ ‖w‖ * Real.exp |w.re| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => cexp (t * w))
    (f' := fun t => cexp (t * w) * w) (C := ‖w‖ * Real.exp |w.re|) (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) (1 * w) t :=
        ofRealCLM.hasDerivAt.mul_const w
      simpa using h1.cexp.hasDerivWithinAt) fun t ht => by
      rw [norm_mul, mul_comm, Complex.norm_exp, re_ofReal_mul]
      gcongr
      calc t * w.re ≤ |t * w.re| := le_abs_self _
        _ = t * |w.re| := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * |w.re| := by gcongr; exact ht.2.le
        _ = _ := one_mul _
  simpa using h

theorem norm_exp_sub_sub_le (w : ℂ) : ‖cexp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp |w.re| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => cexp (t * w) - t * w)
    (f' := fun t => cexp (t * w) * w - w) (C := ‖w‖ ^ 2 * Real.exp |w.re|) (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) (1 * w) t :=
        ofRealCLM.hasDerivAt.mul_const w
      simpa using (h1.cexp.fun_sub h1).hasDerivWithinAt) fun t ht => by
      have h2 := norm_exp_sub_one_le' (t * w)
      rw [show cexp (t * w) * w - w = (cexp (t * w) - 1) * w by ring, norm_mul]
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1, re_ofReal_mul, abs_mul,
        abs_of_nonneg ht.1] at h2
      calc _ ≤ t * ‖w‖ * Real.exp (t * |w.re|) * ‖w‖ := by gcongr
        _ ≤ 1 * ‖w‖ * Real.exp (1 * |w.re|) * ‖w‖ := by gcongr <;> exact ht.2.le
        _ = _ := by rw [one_mul, one_mul]; ring
  have e : cexp w - 1 - w = (cexp ((1 : ℝ) * w) - (1 : ℝ) * w) - (cexp ((0 : ℝ) * w) - (0 : ℝ) * w) := by
    simp; ring
  rw [e]; exact h

/-- The curve `x ↦ m(u) e^{2ilx}` in `L¹(ℝ)` is differentiable if `(1 + |l|²) m` is integrable. -/
theorem hasDerivAt_mkL {Y : ℝ} {m : ℝ → ℂ} (h0 : ∀ x : ℝ, Integrable fun u => m u * cexp (2 * I * ln Y u * x))
    (h1 : ∀ x : ℝ, Integrable fun u => 2 * I * ln Y u * m u * cexp (2 * I * ln Y u * x))
    (h2 : Integrable fun u => ‖ln Y u‖ ^ 2 * ‖m u‖) (x : ℝ) :
    HasDerivAt (fun x : ℝ => mkL fun u => m u * cexp (2 * I * ln Y u * x))
      (mkL fun u => 2 * I * ln Y u * m u * cexp (2 * I * ln Y u * x)) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set P : ℝ → LO := fun x => mkL fun u => m u * cexp (2 * I * ln Y u * x)
  set P' := mkL fun u => 2 * I * ln Y u * m u * cexp (2 * I * ln Y u * x)
  set M := 4 * Real.exp (-2 * Y * x) * Real.exp (2 * |Y|) * ∫ u, ‖ln Y u‖ ^ 2 * ‖m u‖
  have hb : ∀ t : ℝ, |t| ≤ 1 → ‖P (x + t) - P x - t • P'‖ ≤ M * |t| ^ 2 := by
    intro t ht
    have hle : ∀ᵐ u, ‖(P (x + t) - P x - t • P' : LO) u‖ ≤
        4 * Real.exp (-2 * Y * x) * Real.exp (2 * |Y|) * |t| ^ 2 * (‖ln Y u‖ ^ 2 * ‖m u‖) := by
      filter_upwards [Lp.coeFn_sub (P (x + t) - P x) (t • P'), Lp.coeFn_sub (P (x + t)) (P x),
        Lp.coeFn_smul t P', coeFn_mkL (h0 (x + t)), coeFn_mkL (h0 x), coeFn_mkL (h1 x)]
        with u e1 e2 e3 e4 e5 e6
      rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6]
      set v := 2 * I * ln Y u * t
      have e7 : cexp (2 * I * ln Y u * ((x + t : ℝ) : ℂ)) = cexp (2 * I * ln Y u * x) * cexp v := by
        rw [← Complex.exp_add]; congr 1; simp only [v]; push_cast; ring
      have e : m u * cexp (2 * I * ln Y u * ((x + t : ℝ) : ℂ)) - m u * cexp (2 * I * ln Y u * x) -
          t • (2 * I * ln Y u * m u * cexp (2 * I * ln Y u * x)) =
          m u * cexp (2 * I * ln Y u * x) * (cexp v - 1 - v) := by
        rw [e7, real_smul]; simp only [v]; ring
      have g1 := norm_exp_sub_sub_le v
      have g2 : ‖v‖ = 2 * ‖ln Y u‖ * |t| := by simp [v]
      have g3 : |v.re| ≤ 2 * |Y| := by
        have : v.re = -2 * Y * t := by simp [v, ln]
        rw [this, abs_mul, abs_mul]
        calc |(-2 : ℝ)| * |Y| * |t| ≤ |(-2 : ℝ)| * |Y| * 1 := by gcongr
          _ = _ := by norm_num
      rw [e, norm_mul, norm_mul, norm_exp_line]
      calc _ ≤ ‖m u‖ * Real.exp (-2 * Y * x) * ((2 * ‖ln Y u‖ * |t|) ^ 2 * Real.exp (2 * |Y|)) := by
            rw [← g2]; gcongr; exact g1.trans (by gcongr)
        _ = _ := by ring
    rw [L1.norm_eq_integral_norm]
    refine (integral_mono_ae (L1.integrable_coeFn _).norm (h2.const_mul _) hle).trans (le_of_eq ?_)
    rw [integral_const_mul]; simp only [M]; ring
  have h3 : (fun t : ℝ => P (x + t) - P x - t • P') =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [norm_pow, Real.norm_eq_abs]
    exact hb t (by simpa using ht)
  exact h3.trans_isLittleO (by
    simpa using (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) one_lt_two))

/-- Smooth densities with compact support in `(0,L)`. -/
structure Sm (L : ℝ) (g : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  supp : tsupport g ⊆ Ioo 0 L

namespace Sm

variable {L : ℝ} {g : ℝ → ℂ} (h : Sm L g)
include h

theorem deriv : Sm L (deriv g) :=
  ⟨h.smooth.deriv' , tsupport_deriv_subset.trans h.supp⟩

theorem zero_of_notMem {t : ℝ} (ht : t ∉ Ioo 0 L) : g t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => ht (h.supp hm)

theorem memLp : MemLp g 2 (volume.restrict (Icc 0 L)) := by
  have hc : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (h.supp.trans Ioo_subset_Icc_self)
  exact (h.smooth.continuous.memLp_of_hasCompactSupport hc).restrict _

/-- Integration by parts. -/
theorem hat_deriv (z : ℂ) : hat L (_root_.deriv g) z = -(I * z) * hat L g z := by
  have hd : ∀ t : ℝ, HasDerivAt g (_root_.deriv g t) t := fun t =>
    (h.smooth.differentiable (by simp) t).hasDerivAt
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (I * t * z)) (I * z * cexp (I * t * z)) t := by
    intro t
    have := (((hasDerivAt_id t).ofReal_comp.const_mul I).mul_const z).cexp
    refine this.congr_deriv ?_
    simp; ring
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (u := fun t : ℝ => cexp (I * t * z)) (v := g) (u' := fun t => I * z * cexp (I * t * z))
    (v' := _root_.deriv g) (fun t _ => hE t) (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => I * z * cexp (I * t * z)).intervalIntegrable _ _)
    (h.deriv.smooth.continuous.intervalIntegrable _ _)
  rw [h.zero_of_notMem (t := L) (by simp), h.zero_of_notMem (t := 0) (by simp)] at this
  rw [hat, hat, ← intervalIntegral.integral_const_mul]
  calc _ = ∫ t in (0 : ℝ)..L, cexp (I * t * z) * _root_.deriv g t := by
        congr 1; ext t; ring
    _ = -∫ t in (0 : ℝ)..L, I * z * cexp (I * t * z) * g t := by rw [this]; ring
    _ = _ := by rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring

theorem hat_deriv4 (z : ℂ) :
    hat L (_root_.deriv (_root_.deriv (_root_.deriv (_root_.deriv g)))) z = z ^ 4 * hat L g z := by
  rw [h.deriv.deriv.deriv.hat_deriv, h.deriv.deriv.hat_deriv, h.deriv.hat_deriv, h.hat_deriv]
  linear_combination (z ^ 4 * hat L g z) * I_pow_four

end Sm

variable {Y : ℝ} [hY : Fact (0 < Y)] {L : ℝ} {g : ℝ → ℂ}

/-- The multiplier of a smooth density decays rapidly. -/
theorem Dat.exists_decay (h : Dat Y L g) (hg : Sm L g) :
    ∃ C, ∀ u, ‖ln Y u‖ ^ 5 * ‖mpl L g (ln Y u)‖ ≤ C := by
  have hg4 := hg.deriv.deriv.deriv.deriv
  refine ⟨n1 L (deriv (deriv (deriv (deriv g)))) * Real.exp (L * Y), fun u => ?_⟩
  have h1 := h.norm_mpl_le (l := ln Y u) (by simp)
  have h2 := norm_hat_le h.L0 hg4.memLp (z := -ln Y u) hY.out.le (by simp)
  rw [hg.hat_deriv4, norm_mul, norm_pow, norm_neg] at h2
  have h3 : 0 < ‖ln Y u‖ := norm_pos_iff.2 (ln_ne_zero u)
  calc _ ≤ ‖ln Y u‖ ^ 5 * (‖hat L g (-ln Y u)‖ * ‖ln Y u‖⁻¹) := by gcongr
    _ = ‖ln Y u‖ ^ 4 * ‖hat L g (-ln Y u)‖ := by field_simp
    _ ≤ _ := h2

/-- The powers of `l` up to the third are integrable with the multiplier. -/
theorem Dat.integrable_pow (h : Dat Y L g) (hg : Sm L g) {j : ℕ} (hj : j ≤ 3) :
    Integrable fun u => ‖ln Y u‖ ^ j * ‖mpl L g (ln Y u)‖ := by
  obtain ⟨C, hC⟩ := h.exists_decay hg
  have hc : Continuous fun u => mpl L g (ln Y u) := by simpa using h.continuous_line 0
  have h0 := hY.out
  obtain ⟨i1, -⟩ := integral_inv_line_sq (Y := Y) (c := 0) (by simpa using h0)
  simp only [add_zero] at i1
  refine (i1.const_mul (C * (Y ^ (3 - j))⁻¹)).mono'
    (((continuous_ln Y).norm.pow j).mul hc.norm).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  have h3 : 0 < ‖ln Y u‖ := norm_pos_iff.2 (ln_ne_zero u)
  have h4 : Y ≤ ‖ln Y u‖ := by simpa using im_le_norm (ln Y u)
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ ‖ln Y u‖ ^ 5 * ‖mpl L g (ln Y u)‖).trans (hC u)
  rw [Real.norm_of_nonneg (by positivity)]
  have e : ‖ln Y u‖ ^ j * ‖mpl L g (ln Y u)‖ =
      ‖ln Y u‖ ^ 5 * ‖mpl L g (ln Y u)‖ * (‖ln Y u‖ ^ (3 - j))⁻¹ * (‖ln Y u‖ ^ 2)⁻¹ := by
    have : ‖ln Y u‖ ^ 5 = ‖ln Y u‖ ^ j * ‖ln Y u‖ ^ (3 - j) * ‖ln Y u‖ ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [e]
  gcongr
  exact hC u

/-- The integrability of the multipliers with a polynomial factor. -/
theorem Dat.integrable_line_pow (h : Dat Y L g) (hg : Sm L g) {j : ℕ} (hj : j ≤ 3) (x : ℝ) :
    Integrable fun u => (2 * I * ln Y u) ^ j * mpl L g (ln Y u) * cexp (2 * I * ln Y u * x) := by
  have hc := h.continuous_line x
  refine ((h.integrable_pow hg hj).const_mul (2 ^ j * Real.exp (-2 * Y * x))).mono' ?_
    (Eventually.of_forall fun u => ?_)
  · have h1 : Continuous fun u => (2 * I * ln Y u) ^ j := by have := continuous_ln Y; fun_prop
    refine (Continuous.congr (h1.mul hc) fun u => ?_).aestronglyMeasurable
    exact (mul_assoc _ _ _).symm
  · rw [norm_mul, norm_mul, norm_exp_line, norm_pow]
    have : ‖2 * I * ln Y u‖ = 2 * ‖ln Y u‖ := by simp
    rw [this, mul_pow]
    exact le_of_eq (by ring)

/-- The Marchenko curve of a smooth density. -/
def smCurve (h : Dat Y L g) (hg : Sm L g) : Curve Y where
  φ0 := phi0 Y L g
  φ1 x := mkL fun u => 2 * I * ln Y u * mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)
  φ2 x := mkL fun u => 2 * I * ln Y u * (2 * I * ln Y u * mpl L g (ln Y u)) *
    cexp (2 * I * ln Y u * x)
  d0 x := by
    refine hasDerivAt_mkL h.integrable_line (fun x => ?_) (h.integrable_pow hg (by norm_num)) x
    simpa using h.integrable_line_pow hg (j := 1) (by norm_num) x
  d1 x := by
    refine hasDerivAt_mkL (m := fun u => 2 * I * ln Y u * mpl L g (ln Y u)) (fun x => ?_)
      (fun x => ?_) ?_ x
    · simpa using h.integrable_line_pow hg (j := 1) (by norm_num) x
    · simpa [pow_two, mul_assoc] using h.integrable_line_pow hg (j := 2) (by norm_num) x
    · refine ((h.integrable_pow hg (j := 3) le_rfl).const_mul 2).congr
        (Eventually.of_forall fun u => ?_)
      simp; ring
  m1 x := by
    filter_upwards [coeFn_mkL (h.integrable_line x), coeFn_mkL (f := fun u =>
      2 * I * ln Y u * mpl L g (ln Y u) * cexp (2 * I * ln Y u * x))
      (by simpa using h.integrable_line_pow hg (j := 1) (by norm_num) x)] with u e1 e2
    rw [e2, phi0, e1]; ring
  m2 x := by
    filter_upwards [coeFn_mkL (f := fun u =>
      2 * I * ln Y u * mpl L g (ln Y u) * cexp (2 * I * ln Y u * x))
      (by simpa using h.integrable_line_pow hg (j := 1) (by norm_num) x), coeFn_mkL (f := fun u =>
      2 * I * ln Y u * (2 * I * ln Y u * mpl L g (ln Y u)) * cexp (2 * I * ln Y u * x))
      (by simpa [pow_two, mul_assoc] using h.integrable_line_pow hg (j := 2) (by norm_num) x)]
      with u e1 e2
    rw [e2, e1]; ring

end HalfLine
