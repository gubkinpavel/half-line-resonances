module

public import HalfLine.WeakLimit
public import HalfLine.VolterraUnique
public import HalfLine.JostDecay

/-!
# The Marchenko equation for a square integrable density

If the operators `1 - T_x` of a density `g ∈ L²(0,L)` are invertible for `x ≥ 0`, the solutions of the
Marchenko equation satisfy the Volterra equation with a potential from `L²`. The potential is a weak
limit of the potentials of smooth densities.
-/

@[expose] public section

noncomputable section

open scoped BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {Y : ℝ} [hY : Fact (0 < Y)] {L ℓ : ℝ} {g : ℝ → ℂ}

/-- The inverse of `1 - T_x`. -/
def RI (Y L : ℝ) [hY : Fact (0 < Y)] (g : ℝ → ℂ) (x : ℝ) : XY Y →L[ℂ] XY Y :=
  Ring.inverse (1 - Tm (phi0 Y L g x))

/-- The solution `a_x` of the Marchenko equation. -/
def al (Y L : ℝ) [hY : Fact (0 < Y)] (g : ℝ → ℂ) (x : ℝ) : XY Y := RI Y L g x 1

theorem n1_sub_le {L : ℝ} {f g : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Icc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Icc 0 L))) : n1 L f ≤ n1 L g + n1 L (fun t => f t - g t) := by
  have i1 : IntegrableOn f (Icc 0 L) := integrableOn_pw hf
  have i2 : IntegrableOn g (Icc 0 L) := integrableOn_pw hg
  have i3 : IntegrableOn (fun t => ‖f t - g t‖) (Icc 0 L) := (i1.sub i2).norm
  rw [n1, n1, n1, ← integral_add i2.norm i3]
  refine integral_mono i1.norm (i2.norm.add i3) fun t => ?_
  have := norm_add_le (g t) (f t - g t)
  simpa using this

omit hY in
/-- Smooth approximations with a common line. -/
theorem Dat.exists_approx (h : Dat Y L g) (hb : 4 * n1 L g < Y) : ∃ f : ℕ → ℝ → ℂ,
    (∀ n, Dat Y L (f n) ∧ Sm L (f n)) ∧ (∀ n, n2 L (fun t => f n t - g t) ≤ 1) ∧
      Tendsto (fun n => n2 L (fun t => f n t - g t)) atTop (𝓝 0) := by
  set δ := min 1 ((Y - 4 * n1 L g) / (4 * (√L + 1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hc : ∀ n : ℕ, 0 < δ / (n + 1) := fun n => by positivity
  have hle : ∀ n : ℕ, δ / (n + 1) ≤ δ := fun n => div_le_self hδ.le (by simp)
  choose f hf hf2 using fun n : ℕ => exists_sm_approx h.mem (hc n)
  refine ⟨f, fun n => ⟨⟨h.L0, (hf n).memLp, ?_⟩, hf n⟩,
    fun n => (hf2 n).trans ((hle n).trans (min_le_left _ _)),
    squeeze_zero (fun n => n2_nonneg _ _) hf2 ?_⟩
  · have h1 := n1_sub_le (hf n).memLp h.mem
    have h2 := n1_le_n2 h.L0 ((hf n).memLp.sub h.mem)
    have h3 : n2 L (fun t => f n t - g t) ≤ (Y - 4 * n1 L g) / (4 * (√L + 1)) :=
      (hf2 n).trans ((hle n).trans (min_le_right _ _))
    have h4 : √L * n2 L (fun t => f n t - g t) ≤ (Y - 4 * n1 L g) / 4 := by
      calc _ ≤ (√L + 1) * ((Y - 4 * n1 L g) / (4 * (√L + 1))) := by
            gcongr
            · exact n2_nonneg _ _
            · linarith
        _ = _ := by field_simp
    have h5 : n1 L (f n - g) = n1 L (fun t => f n t - g t) := rfl
    have h6 : n2 L (f n - g) = n2 L (fun t => f n t - g t) := rfl
    rw [h5, h6] at h2
    linarith
  · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [div_eq_mul_inv] using this.const_mul δ

theorem norm_Tm_sub_le (φ φ' : LO) :
    ‖(1 - Tm φ : XY Y →L[ℂ] XY Y) - (1 - Tm φ')‖ ≤ (2 * Y)⁻¹ * ‖φ - φ'‖ := by
  have : (1 - Tm φ : XY Y →L[ℂ] XY Y) - (1 - Tm φ') = -Tm (φ - φ') := by rw [map_sub]; abel
  rw [this, norm_neg]
  exact norm_Tm_le _

/-- The uniform distance between the multipliers. -/
theorem norm_phi0_sub_le' {f : ℝ → ℂ} (hf : Dat Y L f) (h : Dat Y L g) {x : ℝ} (hx : 0 ≤ x) :
    ‖phi0 Y L f x - phi0 Y L g x‖ ≤ √(Real.pi / Y) * (cY Y L * (1 + 2 * √L / Y * n2 L g)) *
      n2 L (fun t => f t - g t) := by
  have h0 := hY.out
  refine (norm_phi0_sub_le hf h hx).trans ?_
  have h1 : n1 L (fun t => f t - g t) ≤ √L * n2 L (fun t => f t - g t) :=
    n1_le_n2 h.L0 (hf.mem.sub h.mem)
  have := n2_nonneg L g
  have := cY_nonneg Y L
  calc _ ≤ √(Real.pi / Y) * (cY Y L * (n2 L (fun t => f t - g t) +
        2 * (√L * n2 L (fun t => f t - g t)) / Y * n2 L g)) := by gcongr
    _ = _ := by ring

/-- The multiplier depends continuously on `x`. -/
theorem Dat.continuousOn_phi0 (h : Dat Y L g) (hb : 4 * n1 L g < Y) :
    ContinuousOn (phi0 Y L g) (Ici 0) := by
  obtain ⟨f, hf, -, hf0⟩ := h.exists_approx hb
  refine TendstoUniformlyOn.continuousOn (F := fun n => phi0 Y L (f n)) (p := atTop) ?_
    (Frequently.of_forall fun n => fun x _ =>
      ((smCurve (hf n).1 (hf n).2).d0 x).continuousAt.continuousWithinAt)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 := hf0.const_mul (√(Real.pi / Y) * (cY Y L * (1 + 2 * √L / Y * n2 L g)))
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const hε] with n hn x hx
  rw [dist_comm, dist_eq_norm]
  exact (norm_phi0_sub_le' (hf n).1 h hx).trans_lt hn

section

variable (h : Dat Y L g) (hb : 4 * n1 L g < Y)
  (hU : ∀ x, 0 ≤ x → IsUnit (1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y)))
include h hb hU

theorem continuousOn_RI : ContinuousOn (RI Y L g) (Ici 0) := fun x hx => by
  have h1 : ContinuousWithinAt (fun x => 1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y)) (Ici 0) x :=
    continuousWithinAt_const.sub (Tm.continuous.continuousAt.comp_continuousWithinAt
      (h.continuousOn_phi0 hb x hx))
  obtain ⟨u, hu⟩ := hU x hx
  have h2 := NormedRing.inverse_continuousAt (R := XY Y →L[ℂ] XY Y) u
  rw [hu] at h2
  exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
    (f := fun x => 1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y)) h2 h1

theorem continuousOn_al (z : KY Y) : ContinuousOn (fun x => al Y L g x z) (Ici 0) := by
  have h1 : ContinuousOn (al Y L g) (Ici 0) := (continuousOn_RI h hb hU).clm_apply continuousOn_const
  exact (continuous_eval_const z).comp_continuousOn h1

/-- Approximations with uniformly bounded inverses on `[0,ℓ]`. -/
theorem exists_uniform (ℓ : ℝ) : ∃ (f : ℕ → ℝ → ℂ) (hf : ∀ n, Dat Y L (f n) ∧ Sm L (f n)) (M N : ℝ)
    (e : ℕ → ℝ), (∀ n, n2 L (f n) ≤ N) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ n, ∀ x ∈ Icc 0 ℓ,
      x ∈ (smCurve (hf n).1 (hf n).2).U ∧ ‖RI Y L (f n) x‖ ≤ M ∧
        ‖al Y L (f n) x - al Y L g x‖ ≤ e n := by
  have h0 := hY.out
  obtain ⟨f, hf, hf1, hf0⟩ := h.exists_approx hb
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_RI h hb hU).mono (fun x (hx : x ∈ Icc 0 ℓ) => hx.1))
  set M := max M₀ 1
  have hMp : 0 < M := lt_max_of_lt_right one_pos
  set c := (2 * Y)⁻¹ * (√(Real.pi / Y) * (cY Y L * (1 + 2 * √L / Y * n2 L g)))
  set e : ℕ → ℝ := fun n => c * n2 L (fun t => f n t - g t)
  have he : Tendsto e atTop (𝓝 0) := by simpa using hf0.const_mul c
  have he1 : ∀ᶠ n in atTop, e n * M ≤ 1 / 2 := by
    have := he.mul_const M
    rw [zero_mul] at this
    exact (this.eventually_lt_const (by norm_num)).mono fun n hn => hn.le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 he1
  have key : ∀ n, ∀ x ∈ Icc 0 ℓ, ‖(1 - Tm (phi0 Y L (f n) x) : XY Y →L[ℂ] XY Y) -
      (1 - Tm (phi0 Y L g x))‖ ≤ e n := fun n x hx => by
    refine (norm_Tm_sub_le _ _).trans ?_
    simp only [e, c]
    rw [mul_assoc]
    gcongr
    exact norm_phi0_sub_le' (hf n).1 h hx.1
  refine ⟨fun n => f (n + n₀), fun n => hf _, 2 * M, n2 L g + 1, fun n => 2 * M ^ 2 * e (n + n₀),
    fun n => ?_, ?_, fun n x hx => ?_⟩
  · exact (n2_sub_le (hf _).1.mem h.mem).trans (by gcongr; exact hf1 _)
  · simpa using ((tendsto_add_atTop_iff_nat n₀).2 he).const_mul (2 * M ^ 2)
  · obtain ⟨a1, a2, a3⟩ := inverse_stable (R := XY Y →L[ℂ] XY Y) (hU x hx.1) ((hM₀ x hx).trans (le_max_left _ _))
      (key (n + n₀) x hx) (hn₀ (n + n₀) (by omega)) hMp
    refine ⟨a1, a2, ?_⟩
    have e1 : al Y L (f (n + n₀)) x - al Y L g x =
        (RI Y L (f (n + n₀)) x - RI Y L g x) 1 := rfl
    rw [e1]
    refine ((RI Y L (f (n + n₀)) x - RI Y L g x).le_opNorm 1).trans ?_
    calc _ ≤ 2 * M ^ 2 * e (n + n₀) * 1 := by
          gcongr
          · exact (norm_nonneg _).trans a3
          · exact a3
          · exact Curve.norm_one_XY_le
      _ = _ := mul_one _

end

/-- The value of `a_x` at `1/k`. -/
theorem Curve.A_eq (C : Curve Y) {x : ℝ} (hx : x ∈ C.U) {k : ℂ} (hk : -Y < k.im) {z : KY Y}
    (hz : (z : ℂ) = k⁻¹) (hk0 : k ≠ 0) : C.A x k hk = C.a x z := by
  have h1 : (z : ℂ) ≠ 0 := by rw [hz]; exact inv_ne_zero hk0
  have h2 : ker z = kerk Y k := funext fun u => by rw [(ker_inv h1).2 u, hz, inv_inv, kerk]
  have h3 := congrArg (fun G : XY Y => G z) (C.a_eq hx)
  simp only [add_apply, one_XY, Tm_apply, h2] at h3
  rw [h3]; rfl

end HalfLine
