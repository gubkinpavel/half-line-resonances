module

public import HalfLine.MarchenkoPotential

/-!
# A weak limit of bounded potentials

A bounded sequence in `L²(ℝ)` has a weak limit along an ultrafilter.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

theorem exists_weak_limit {f : ℕ → ℝ → ℂ} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 ∧ ∫ x, ‖f n x‖ ^ 2 ≤ B) :
    ∃ (q : ℝ → ℂ) (𝒰 : Ultrafilter ℕ), MemLp q 2 ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      ∀ w : ℝ → ℂ, MemLp w 2 → Tendsto (fun n => ∫ x, w x * f n x) 𝒰 (𝓝 (∫ x, w x * q x)) := by
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hB : 0 ≤ B := (integral_nonneg fun x => by positivity).trans (hf 0).2
  have hc : ∀ n, MemLp (fun x => conj (f n x)) 2 := fun n => (hf n).1.star
  set v : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n => (hc n).toLp _
  have hv : ∀ n, ‖v n‖ ≤ √B := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖v n‖ ^ 2 = ∫ x, ‖f n x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ((hc n).coeFn_toLp.mono fun x hx => ?_)
      simp only [v]
      rw [hx, inner_self_eq_norm_sq, RCLike.norm_conj]
    rw [h1]; exact (hf n).2
  set φ : ℕ → WeakDual ℂ (Lp ℂ 2 (volume : Measure ℝ)) := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ _ (v n))
  have hK := WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := Lp ℂ 2 (volume : Measure ℝ)) 0 (√B)
  obtain ⟨ψ, -, hψ⟩ := hK.ultrafilter_le_nhds' (𝒰.map φ) (Ultrafilter.mem_map.2 (Eventually.of_forall fun n => by
    rw [mem_preimage, mem_closedBall_zero_iff]
    refine le_trans (le_of_eq ?_) (hv n)
    exact (InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure ℝ))).norm_map (v n)))
  set u : Lp ℂ 2 (volume : Measure ℝ) :=
    (InnerProductSpace.toDual ℂ _).symm (WeakDual.toStrongDual ψ)
  refine ⟨fun x => conj (u x), 𝒰, (Lp.memLp u).star, h𝒰, fun w hw => ?_⟩
  have h1 : Tendsto (fun n => φ n (hw.toLp w)) 𝒰 (𝓝 (ψ (hw.toLp w))) :=
    ((WeakDual.continuous_eval continuous_id (hw.toLp w)).tendsto ψ).comp hψ
  have e1 : ∀ n, φ n (hw.toLp w) = ∫ x, w x * f n x := fun n => by
    change ⟪v n, hw.toLp w⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hc n).coeFn_toLp, hw.coeFn_toLp] with x hx hx'
    simp only [v]
    rw [hx, hx', RCLike.inner_apply, conj_conj]
  have e2 : ψ (hw.toLp w) = ∫ x, w x * conj (u x) := by
    have : ψ (hw.toLp w) = ⟪u, hw.toLp w⟫_ℂ :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (y := WeakDual.toStrongDual ψ)).symm
    rw [this, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with x hx'
    rw [hx', RCLike.inner_apply]
  simp_rw [e1] at h1
  rwa [e2] at h1

/-- The pairing of a weakly convergent sequence with a sequence that converges in a dominated way. -/
theorem tendsto_weak_strong {f : ℕ → ℝ → ℂ} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 ∧ ∫ x, ‖f n x‖ ^ 2 ≤ B) {q : ℝ → ℂ} {l : Filter ℕ}
    (hl : l ≤ atTop) (hq : ∀ w : ℝ → ℂ, MemLp w 2 →
      Tendsto (fun n => ∫ x, w x * f n x) l (𝓝 (∫ x, w x * q x)))
    {w : ℕ → ℝ → ℂ} {v χ : ℝ → ℂ} (hw : ∀ n, MemLp (w n) 2) (hv : MemLp v 2) (hχ : MemLp χ 2)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hwe : ∀ n x, ‖w n x - v x‖ ≤ e n * ‖χ x‖) :
    Tendsto (fun n => ∫ x, w n x * f n x) l (𝓝 (∫ x, v x * q x)) := by
  have h1 : Tendsto (fun n => ∫ x, (w n x - v x) * f n x) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => |e n| * (√(∫ x, ‖χ x‖ ^ 2) * √B)) (fun n => ?_) ?_
    · obtain ⟨a1, a2⟩ := integral_norm_mul_norm_le hχ (hf n).1
      calc ‖∫ x, (w n x - v x) * f n x‖ ≤ ∫ x, |e n| * (‖χ x‖ * ‖f n x‖) := by
            refine norm_integral_le_of_norm_le (a1.const_mul _) (Eventually.of_forall fun x => ?_)
            rw [norm_mul, ← mul_assoc]
            gcongr
            exact (hwe n x).trans (by gcongr; exact le_abs_self _)
        _ = |e n| * ∫ x, ‖χ x‖ * ‖f n x‖ := integral_const_mul _ _
        _ ≤ _ := by
          gcongr
          refine a2.trans ?_
          gcongr
          exact (hf n).2
    · have := (he.abs.mono_left hl).mul_const (√(∫ x, ‖χ x‖ ^ 2) * √B)
      simpa using this
  have h2 := h1.add (hq v hv)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  have i1 : Integrable fun x => (w n x - v x) * f n x := ((hw n).sub hv).integrable_mul (hf n).1
  have i2 : Integrable fun x => v x * f n x := hv.integrable_mul (hf n).1
  rw [← integral_add i1 i2]
  congr 1; ext x; ring

end HalfLine
