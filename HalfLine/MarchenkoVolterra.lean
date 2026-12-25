module

public import HalfLine.MarchenkoODE
public import HalfLine.Volterra

/-!
# The Volterra equation for the solution of the Marchenko equation

If the solution of the Marchenko equation equals `1` for `x ≥ ℓ`, then on `[0,ℓ]` it satisfies the
integral equation of the Jost solution with the potential `V`. The second result is a bound for `V`
that depends only on the norms of the multipliers and of the inverse operators.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped BoundedContinuousFunction

namespace HalfLine

variable {Y : ℝ} [hY : Fact (0 < Y)]

theorem hasDerivAt_kap (k : ℂ) (s : ℝ) : HasDerivAt (fun s : ℝ => kap k s) (cexp (2 * I * k * s)) s :=
  (isPrim_kap k).hasDerivAt (by fun_prop) s

theorem kap_zero_right (k : ℂ) : kap k 0 = 0 := by simp [kap]

theorem two_I_mul_kap (k : ℂ) (s : ℝ) : 2 * I * k * kap k s = cexp (2 * I * k * s) - 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [kap_eq hk]; field_simp

namespace Curve

variable (C : Curve Y) {x ℓ : ℝ}

theorem a_eq_one (hx : x ∈ C.U) (h : Tm (C.φ0 x) (1 : XY Y) = 0) : C.a x = 1 := by
  refine (C.Ri_unique hx (g := 1) (f := 1) ?_).symm
  rw [h, add_zero]

/-- A function that is constant to the right of a point has zero derivative there. -/
theorem _root_.HasDerivAt.eq_zero_of_const_Ici {f : ℝ → ℂ} {f' c : ℂ} (h : HasDerivAt f f' ℓ)
    (hc : ∀ᶠ y in 𝓝 ℓ, ℓ ≤ y → f y = c) : f' = 0 := by
  have h1 := h.hasDerivWithinAt (s := Ici ℓ)
  have h2 : HasDerivWithinAt f 0 (Ici ℓ) ℓ := by
    refine (hasDerivWithinAt_const ℓ (Ici ℓ) c).congr_of_eventuallyEq ?_ (hc.self_of_nhds le_rfl)
    filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with y h3 h4 using h3 h4
  exact (uniqueDiffWithinAt_Ici ℓ).eq_deriv _ h1 h2

/-- The Volterra equation. -/
theorem volterra {k : ℂ} (hk : -Y < k.im) (hU : Icc 0 ℓ ⊆ C.U)
    (h1 : ∀ x, ℓ ≤ x → Tm (C.φ0 x) (1 : XY Y) = 0)
    (h2 : ∀ x, ℓ ≤ x → ellk Y k hk (C.φ0 x) 1 = 0) (hx : x ∈ Icc 0 ℓ) :
    C.A x k hk = 1 + ∫ y in x..ℓ, kap k (y - x) * (C.Vc y * C.A y k hk) := by
  have hℓ : ℓ ∈ C.U := hU ⟨hx.1.trans hx.2, le_rfl⟩
  have hA : ∀ y ∈ C.U, ℓ ≤ y → C.A y k hk = 1 := fun y hy hy' => by
    rw [A, C.a_eq_one hy (h1 y hy'), h2 y hy', add_zero]
  have hA1 : C.A1 ℓ k hk = 0 := (C.hasDerivAt_A hℓ k hk).eq_zero_of_const_Ici (c := 1) (by
    filter_upwards [C.isOpen_U.mem_nhds hℓ] with y hy hy' using hA y hy hy')
  have hsub : ∀ y ∈ uIcc x ℓ, y ∈ C.U := fun y hy => by
    rw [uIcc_of_le hx.2] at hy; exact hU ⟨hx.1.trans hy.1, hy.2⟩
  have hd : ∀ y ∈ uIcc x ℓ, HasDerivAt (fun y => kap k (y - x) * C.A1 y k hk - C.A y k hk)
      (kap k (y - x) * (C.Vc y * C.A y k hk)) y := by
    intro y hy
    have e1 : HasDerivAt (fun y : ℝ => kap k (y - x)) (cexp (2 * I * k * (y - x : ℝ))) y := by
      simpa using (hasDerivAt_kap k (y - x)).comp_sub_const y x
    refine ((e1.mul (C.hasDerivAt_A1 (hsub y hy) k hk)).sub
      (C.hasDerivAt_A (hsub y hy) k hk)).congr_deriv ?_
    linear_combination (-C.A1 y k hk) * two_I_mul_kap k (y - x)
  have hc : ContinuousOn (fun y => kap k (y - x) * (C.Vc y * C.A y k hk)) (uIcc x ℓ) := by
    intro y hy
    have e1 : ContinuousAt (fun y : ℝ => kap k (y - x)) y := by
      have := ((hasDerivAt_kap k (y - x)).comp_sub_const y x).continuousAt
      exact this
    exact (e1.mul ((C.continuousAt_Vc (hsub y hy)).mul
      (C.hasDerivAt_A (hsub y hy) k hk).continuousAt)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, hA1, hA ℓ hℓ le_rfl]
  simp [kap_zero_right]

theorem norm_Jf_le (φ : LO) (g : XY Y) : ‖Jf Y φ g‖ ≤ ‖φ‖ * ‖g‖ := by
  have := norm_pairInt_le (Y := Y) (κ := fun _ => 1) (M := 1) (by simp) φ g
  rwa [one_mul] at this

omit hY in
theorem norm_one_XY_le : ‖(1 : XY Y)‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun z => by simp

/-- A bound for the difference between the potential and its linear part. -/
theorem norm_Vc_sub_le (hx : x ∈ C.U) {M P Q : ℝ} (hM : ‖C.Ri x‖ ≤ M) (hP : ‖C.φ0 x‖ ≤ P)
    (hQ : ∀ z : KY Y, ∫ u, ‖ker z u‖ * ‖C.φ1 x u‖ ≤ Q) :
    ‖C.Vc x - 2 * I * Jf Y (C.φ1 x) 1‖ ≤ 2 * (P * ((2 * P + Q) * M) + P * (M * (Q * M))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hP0 : 0 ≤ P := (norm_nonneg _).trans hP
  have hQ0 : 0 ≤ Q := (integral_nonneg fun u => by positivity).trans (hQ (pt Y 0))
  have hT : ‖(Tm (C.φ1 x) : XY Y →L[ℂ] XY Y)‖ ≤ Q := norm_Tm_le_of _ hQ0 hQ
  have ha : ‖C.a x‖ ≤ M := by
    refine ((C.Ri x).le_opNorm 1).trans ?_
    calc _ ≤ M * 1 := by gcongr; exact norm_one_XY_le
      _ = M := mul_one _
  have ha1 : ‖C.a1 x‖ ≤ M * (Q * M) := by
    refine ((C.Ri x).le_opNorm _).trans ?_
    gcongr
    refine ((Tm (C.φ1 x)).le_opNorm _).trans ?_
    gcongr
  -- the bound `|2ik (a(k) - 1)| ≤ (2P + Q) M`
  have hk : ∀ v, ‖2 * I * ln Y v * (C.a x (pt Y v) - 1)‖ ≤ (2 * P + Q) * M := by
    intro v
    have e1 := congrArg (fun f : XY Y => f (pt Y v)) (C.a_eq hx)
    simp only [add_apply, one_XY, Tm_pt] at e1
    have e2 := ellk_mul (ln_im_gt v) (C.m1 x) (C.a x)
    have e3 : ‖ellk Y (ln Y v) (ln_im_gt v) (C.φ1 x) (C.a x)‖ ≤ Q * M := by
      rw [← Tm_pt]
      refine ((Tm (C.φ1 x) (C.a x)).norm_coe_le_norm _).trans
        (((Tm (C.φ1 x)).le_opNorm _).trans ?_)
      gcongr
    have e4 : ‖Jf Y (C.φ0 x) (C.a x)‖ ≤ P * M := (norm_Jf_le _ _).trans (by gcongr)
    rw [e1, add_sub_cancel_left, e2]
    refine (norm_sub_le _ _).trans ?_
    have : ‖2 * I * Jf Y (C.φ0 x) (C.a x)‖ = 2 * ‖Jf Y (C.φ0 x) (C.a x)‖ := by simp
    rw [this]; linarith
  have h1 : ‖Jf Y (C.φ1 x) (C.a x - 1)‖ ≤ P * ((2 * P + Q) * M) := by
    have e : Jf Y (C.φ1 x) (C.a x - 1) =
        ∫ u, C.φ0 x u * (2 * I * ln Y u * (C.a x (pt Y u) - 1)) := by
      rw [Jf, pairL_apply, pairInt]
      refine integral_congr_ae ((C.m1 x).mono fun u hu => ?_)
      simp only [hu, sub_apply, one_XY]; ring
    rw [e]
    refine (norm_integral_le_of_norm_le ((L1.integrable_coeFn (C.φ0 x)).norm.mul_const
      ((2 * P + Q) * M)) (Eventually.of_forall fun u => ?_)).trans ?_
    · rw [norm_mul]; gcongr; exact hk u
    · rw [integral_mul_const, ← L1.norm_eq_integral_norm]; gcongr
  have h2 : ‖Jf Y (C.φ0 x) (C.a1 x)‖ ≤ P * (M * (Q * M)) := (norm_Jf_le _ _).trans (by gcongr)
  have e : C.Vc x - 2 * I * Jf Y (C.φ1 x) 1 =
      2 * I * (Jf Y (C.φ1 x) (C.a x - 1) + Jf Y (C.φ0 x) (C.a1 x)) := by
    rw [Vc, map_sub]; ring
  rw [e, norm_mul]
  have : ‖(2 * I : ℂ)‖ = 2 := by simp
  rw [this]
  gcongr
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Curve

end HalfLine
