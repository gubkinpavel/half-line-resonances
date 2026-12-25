module

public import HalfLine.MarchenkoLimit

/-!
# The potential for a square integrable density

The solutions of the Marchenko equation of `g ∈ L²(0,L)` are the normalized Jost solutions of a potential
from `L²` with support in `[0,L/2]`.
-/

@[expose] public section

noncomputable section

open scoped BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {Y : ℝ} [hY : Fact (0 < Y)] {L ℓ : ℝ} {g : ℝ → ℂ}

theorem norm_kap_le_Icc {k : ℂ} (hk : 0 ≤ k.im) {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ Icc x ℓ) :
    ‖kap k (y - x)‖ ≤ Real.exp ℓ := by
  have := norm_kap_le_exp hk (s := y - x) (by linarith [hy.1])
  rw [one_mul, one_mul] at this
  exact this.trans (Real.exp_le_exp.2 (by linarith [hy.2]))

theorem memLp_ind {x : ℝ} (hx : 0 ≤ x) {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 ℓ)) :
    MemLp ((Icc x ℓ).indicator u) 2 := by
  have hsub : Icc x ℓ ⊆ Icc 0 ℓ := Icc_subset_Icc_left hx
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hm : AEStronglyMeasurable u (volume.restrict (Icc x ℓ)) :=
    (hu.mono hsub).aestronglyMeasurable measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict (Icc x ℓ)) := ⟨by simp⟩
  exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 (MemLp.of_bound hm C
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hC y (hsub hy)))

theorem integral_Icc_ind {x : ℝ} (hx : x ∈ Icc 0 ℓ) (κ A : ℝ → ℂ) {V W : ℝ → ℂ}
    (hW : ∀ y ∈ Icc 0 ℓ, W y = V y) :
    ∫ y in x..ℓ, κ y * (V y * A y) =
      ∫ y, (Icc x ℓ).indicator (fun y => κ y * A y) y * W y := by
  rw [intervalIntegral.integral_of_le hx.2, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  congr 1; ext y
  by_cases hy : y ∈ Icc x ℓ
  · rw [indicator_of_mem hy, indicator_of_mem hy, hW y ⟨hx.1.trans hy.1, hy.2⟩]; ring
  · simp [hy]

/-- The Volterra equation for the solutions of the Marchenko equation. -/
theorem exists_volterra (h : Dat Y L g) (hb : 4 * n1 L g < Y)
    (hU : ∀ x, 0 ≤ x → IsUnit (1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y))) (hℓ : L ≤ 2 * ℓ) :
    ∃ q : ℝ → ℂ, MemLp q 2 ∧ (∀ y, y ∉ Icc 0 ℓ → q y = 0) ∧ ∀ k : ℂ, Y ≤ k.im → ∀ z : KY Y,
      (z : ℂ) = k⁻¹ → ∀ x ∈ Icc 0 ℓ, al Y L g x z =
        1 + ∫ y in x..ℓ, kap k (y - x) * (q y * al Y L g y z) := by
  have h0 := hY.out
  have hℓ0 : 0 ≤ ℓ := by linarith [h.L0]
  obtain ⟨f, hf, M, N, e, hN, he, hfe⟩ := exists_uniform h hb hU ℓ
  set C : ℕ → Curve Y := fun n => smCurve (hf n).1 (hf n).2
  have hCU : ∀ n, Icc 0 ℓ ⊆ (C n).U := fun n x hx => (hfe n x hx).1
  set F : ℕ → ℝ → ℂ := fun n => (Icc 0 ℓ).indicator (C n).Vc
  have hF : ∀ n, MemLp (F n) 2 ∧ ∫ x, ‖F n x‖ ^ 2 ≤ VB Y L ℓ M N := fun n => by
    obtain ⟨a1, a2⟩ := (hf n).1.integral_Vc_sq_le (hf n).2 hℓ0 (hN n) (hCU n)
      fun x hx => (hfe n x hx).2.1
    refine ⟨memLp_ind le_rfl fun x hx =>
      ((C n).continuousAt_Vc (hCU n hx)).continuousWithinAt, le_trans (le_of_eq ?_) a2⟩
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext x
    by_cases hx : x ∈ Icc 0 ℓ <;> simp [F, C, hx]
  obtain ⟨q, 𝒰, hq, h𝒰, hw⟩ := exists_weak_limit hF
  refine ⟨(Icc 0 ℓ).indicator q, hq.indicator measurableSet_Icc.nullMeasurableSet,
    fun y hy => indicator_of_notMem hy q, fun k hk z hz x hx => ?_⟩
  have hk0 : k ≠ 0 := fun h => by rw [h, zero_im] at hk; linarith
  have hk1 : -Y < k.im := by linarith
  -- the equations for the approximations
  have hn : ∀ n, al Y L (f n) x z = 1 +
      ∫ y, (Icc x ℓ).indicator (fun y => kap k (y - x) * al Y L (f n) y z) y * F n y := fun n => by
    have a1 := (C n).volterra hk1 (hCU n) (fun x hx => (hf n).1.Tm_phi0_one (by linarith))
      (fun x hx => (hf n).1.ellk_phi0_one (by linarith) hk1) hx
    rw [(C n).A_eq (hCU n hx) hk1 hz hk0] at a1
    rw [← integral_Icc_ind hx (fun y => kap k (y - x)) (fun y => al Y L (f n) y z)
      (V := (C n).Vc) (W := F n) fun y hy => indicator_of_mem hy _]
    refine a1.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.2] at hy
    rw [(C n).A_eq (hCU n ⟨hx.1.trans hy.1, hy.2⟩) hk1 hz hk0]; rfl
  have hkc : Continuous fun y : ℝ => kap k (y - x) := by
    have : Continuous (kap k) :=
      continuous_iff_continuousAt.2 fun s => (hasDerivAt_kap k s).continuousAt
    fun_prop
  have hac := (continuousOn_al h hb hU z).mono (fun x (hx : x ∈ Icc 0 ℓ) => hx.1)
  have hanc : ∀ n, ContinuousOn (fun x => al Y L (f n) x z) (Icc 0 ℓ) := fun n y hy =>
    ((continuous_eval_const z).continuousAt.comp
      ((C n).hasDerivAt_a (hCU n hy)).continuousAt).continuousWithinAt
  have hbd : ∀ n, ∀ y ∈ Icc 0 ℓ, ‖al Y L (f n) y z - al Y L g y z‖ ≤ e n := fun n y hy =>
    ((al Y L (f n) y - al Y L g y).norm_coe_le_norm z).trans (hfe n y hy).2.2
  have lim := tendsto_weak_strong hF h𝒰 hw
    (w := fun n => (Icc x ℓ).indicator (fun y => kap k (y - x) * al Y L (f n) y z))
    (v := (Icc x ℓ).indicator (fun y => kap k (y - x) * al Y L g y z))
    (χ := (Icc x ℓ).indicator fun _ => (Real.exp ℓ : ℂ))
    (fun n => memLp_ind hx.1 (hkc.continuousOn.mul (hanc n)))
    (memLp_ind hx.1 (hkc.continuousOn.mul hac))
    (memLp_ind hx.1 continuousOn_const) he (fun n y => by
      by_cases hy : y ∈ Icc x ℓ
      · have hy' : y ∈ Icc 0 ℓ := ⟨hx.1.trans hy.1, hy.2⟩
        rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy, ← mul_sub, norm_mul,
          norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        have := (norm_nonneg _).trans (hbd n y hy')
        exact mul_le_mul (hbd n y hy') (norm_kap_le_Icc (by linarith) hx.1 hy) (norm_nonneg _) this
      · simp [hy])
  have lim2 : Tendsto (fun n => al Y L (f n) x z) 𝒰 (𝓝 (al Y L g x z)) := by
    refine Tendsto.mono_left ?_ h𝒰
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => hbd n x hx) he)
  have lim3 := lim.const_add 1
  simp_rw [← hn] at lim3
  rw [tendsto_nhds_unique lim2 lim3,
    ← integral_Icc_ind hx (fun y => kap k (y - x)) (fun y => al Y L g y z)
      (V := (Icc 0 ℓ).indicator q) (W := q) fun y hy => (indicator_of_mem hy _).symm]

/-- A potential from `L²` with compact support has all exponential moments. -/
theorem em_of_memLp {q : ℝ → ℂ} (hq : MemLp q 2) (h0 : ∀ y, y ∉ Icc 0 ℓ → q y = 0) : EM q := by
  have h1 : IntegrableOn q (Icc 0 ℓ) := integrableOn_pw (hq.restrict _)
  refine ⟨hq.aestronglyMeasurable, fun b => ?_⟩
  have h2 : IntegrableOn (fun x => ‖q x‖ * Real.exp (b * |x|)) (Icc 0 ℓ) :=
    IntegrableOn.mul_continuousOn h1.norm (by fun_prop) isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h2
  by_contra h3
  exact hy (by simp [h0 y h3])

/-- The solutions of the Marchenko equation are the normalized Jost solutions. -/
theorem exists_jostA (h : Dat Y L g) (hb : 4 * n1 L g < Y)
    (hU : ∀ x, 0 ≤ x → IsUnit (1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y))) (hℓ : L ≤ 2 * ℓ) :
    ∃ q : ℝ → ℂ, MemLp q 2 ∧ (∀ y, y ∉ Icc 0 ℓ → q y = 0) ∧ ∀ k : ℂ, Y ≤ k.im → ∀ z : KY Y,
      (z : ℂ) = k⁻¹ → ∀ x ∈ Icc 0 ℓ, jostA q k x = al Y L g x z := by
  obtain ⟨q, hq, hq0, hv⟩ := exists_volterra h hb hU hℓ
  refine ⟨q, hq, hq0, fun k hk z hz x hx => ?_⟩
  have hem := em_of_memLp hq hq0
  set A : ℝ → ℂ := (Icc 0 ℓ).indicator fun y => al Y L g y z
  set b : ℝ → ℂ := fun x => 1 + volt q k A x
  have hac := (continuousOn_al h hb hU z).mono (fun x (hx : x ∈ Icc 0 ℓ) => hx.1)
  have hbA : ∀ y ∈ Icc 0 ℓ, b y = al Y L g y z := fun y hy => by
    rw [hv k hk z hz y hy]
    simp only [b, volt]
    congr 1
    rw [intervalIntegral.integral_of_le hy.2, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases h1 : t ∈ Ioc y ℓ
    · have h2 : t ∈ Icc 0 ℓ := ⟨hy.1.trans h1.1.le, h1.2⟩
      rw [indicator_of_mem h1, indicator_of_mem (mem_Ioi.2 h1.1)]
      simp only [A]; rw [indicator_of_mem h2]
    · rw [indicator_of_notMem h1]
      by_cases h2 : t ∈ Ioi y
      · have h3 : t ∉ Icc 0 ℓ := fun h3 => h1 ⟨h2, h3.2⟩
        rw [indicator_of_mem h2, hq0 t h3]; ring
      · rw [indicator_of_notMem h2]
  have hqb : (fun y => q y * b y) = fun y => q y * A y := by
    ext y
    by_cases hy : y ∈ Icc 0 ℓ
    · rw [hbA y hy]; simp only [A]; rw [indicator_of_mem hy]
    · rw [hq0 y hy]; ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
  have hemA : EM fun y => q y * A y := by
    refine hem.mul_bdd (C := max C 0) (a := 0)
      (memLp_ind le_rfl hac).aestronglyMeasurable fun y => ?_
    rw [zero_mul, Real.exp_zero, mul_one]
    by_cases hy : y ∈ Icc 0 ℓ
    · simp only [A]; rw [indicator_of_mem hy]; exact (hC y hy).trans (le_max_left _ _)
    · simp [A, hy]
  have hbe : ∀ x, b x = 1 + volt q k b x := fun x => by
    have : volt q k b x = volt q k A x := by
      simp only [volt]
      congr 1; ext y
      rw [congrFun hqb y]
    rw [this]
  have := volt_unique hem (ℓ := ℓ) (fun y hy => hq0 y fun h => not_le.2 hy h.2)
    (by rw [hqb]; exact hemA) hbe
  rw [← this]; exact hbA x hx

end HalfLine
