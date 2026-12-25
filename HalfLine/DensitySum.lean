module

public import HalfLine.Density

/-!
# The estimates (4.5) and the identity (4.4)
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

namespace DeepSet

variable {ε ℓ : ℝ} {S : ℂ → ℕ}

theorem norm_cRho_sub_le (h : DeepSet ε S) {z : ℂ} (hz : z ∈ cOmega ε) :
    ‖cRho ε ℓ S z - ℓ / Real.pi‖ ≤ 6 * dsup S / Real.pi := by
  have e : cRho ε ℓ S z - ℓ / Real.pi = -(∑' l, rterm ε S l z) / Real.pi := by rw [cRho]; ring
  rw [e, norm_div, norm_neg, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have := h.norm_tsum_rterm_le hz
  have := Real.pi_pos
  gcongr

/-- (4.5), first part: `Re ρ ≥ ℓ/(2π)` in `Ω` as soon as `ℓ ≥ 12 D(Λ)`. -/
theorem re_cRho_ge (h : DeepSet ε S) (hℓ : 12 * dsup S ≤ ℓ) {z : ℂ} (hz : z ∈ cOmega ε) :
    ℓ / (2 * Real.pi) ≤ (cRho ε ℓ S z).re := by
  have h1 := (neg_abs_le _).trans'
    (neg_le_neg ((abs_re_le_norm _).trans (h.norm_cRho_sub_le (ℓ := ℓ) hz)))
  have h2 : ((ℓ : ℂ) / Real.pi).re = ℓ / Real.pi := by rw [← ofReal_div, ofReal_re]
  rw [sub_re, h2] at h1
  have hpi := Real.pi_pos
  have h3 : 6 * dsup S / Real.pi ≤ ℓ / (2 * Real.pi) := by
    rw [div_le_div_iff₀ hpi (by positivity)]; nlinarith
  have h4 : ℓ / Real.pi = 2 * (ℓ / (2 * Real.pi)) := by field_simp
  linarith

/-- (4.5), second part: `|ρ| ≤ ℓ/2` in `Ω`. -/
theorem norm_cRho_le (h : DeepSet ε S) (hℓ : 12 * dsup S ≤ ℓ) {z : ℂ} (hz : z ∈ cOmega ε) :
    ‖cRho ε ℓ S z‖ ≤ ℓ / 2 := by
  have h1 := h.norm_cRho_sub_le (ℓ := ℓ) hz
  have hpi := Real.pi_gt_three
  have h0 : 0 ≤ ℓ := by linarith [dsup_nonneg S]
  have h2 : ‖(ℓ : ℂ) / Real.pi‖ = ℓ / Real.pi := by
    rw [← ofReal_div, norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 := norm_le_norm_sub_add (cRho ε ℓ S z) (ℓ / Real.pi)
  rw [h2] at h3
  have h4 : 6 * dsup S / Real.pi + ℓ / Real.pi ≤ ℓ / 2 := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem rRho_ge (h : DeepSet ε S) (hℓ : 12 * dsup S ≤ ℓ) (t : ℝ) :
    ℓ / (2 * Real.pi) ≤ rRho ε ℓ S t := by
  have := h.re_cRho_ge hℓ (ofReal_mem_cOmega h.pos t)
  rwa [cRho_ofReal, ofReal_re] at this

theorem abs_rRho_le (h : DeepSet ε S) (hℓ : 12 * dsup S ≤ ℓ) (t : ℝ) :
    |rRho ε ℓ S t| ≤ ℓ / 2 := by
  have := h.norm_cRho_le hℓ (ofReal_mem_cOmega h.pos t)
  rwa [cRho_ofReal, norm_real] at this

theorem continuous_rRho (h : DeepSet ε S) (ℓ : ℝ) : Continuous (rRho ε ℓ S) := by
  have h1 : Continuous fun t : ℝ => cRho ε ℓ S t := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((h.differentiableOn_cRho ℓ).continuousOn.continuousAt ((isOpen_cOmega ε).mem_nhds
      (ofReal_mem_cOmega h.pos t))).comp continuous_ofReal.continuousAt
  have h2 : rRho ε ℓ S = fun t : ℝ => (cRho ε ℓ S t).re := by
    ext t; rw [cRho_ofReal, ofReal_re]
  rw [h2]; exact continuous_re.comp h1

/-- Summation of the first identity in (4.3) over `Λ`. -/
theorem hasSum_integral_term (h : DeepSet ε S) (x : ℝ) :
    ∫ t, cKr ε x t * ∑' l, S l * pker (cpre ε l) t = Real.pi * (poisson S x).toReal := by
  have h1 := hasSum_poisson h.low (h.poisson_ne_top x)
  set s : Set ℂ := {l | S l ≠ 0}
  have hc : Countable s := by
    have hs : s ⊆ Function.support fun l => S l * pker l x := by
      intro l hl
      exact mul_ne_zero (Nat.cast_ne_zero.2 hl) (pker_pos (h.low l hl) x).ne'
    exact (h1.summable.countable_support.mono hs).to_subtype
  have hsup : ∀ f : ℂ → ℝ, Function.support (fun l => S l * f l) ⊆ s := fun f l hl hl' => by
    simp [hl'] at hl
  have hb : ∀ l : s, Integrable (fun t => cKr ε x t * (S l * pker (cpre ε l) t)) ∧
      ∫ t, cKr ε x t * (S l * pker (cpre ε l) t) = Real.pi * (S l * pker l x) := fun l => by
    obtain ⟨h2, h3⟩ := balayage h.pos x (h.pre_im l.2)
    rw [(cpre_spec h.pos h.le (h.deep l l.2)).2] at h3
    have e : (fun t => cKr ε x t * (S l * pker (cpre ε l) t)) =
        fun t => (S l : ℝ) * (cKr ε x t * pker (cpre ε l) t) := by ext t; ring
    rw [e]
    exact ⟨h2.const_mul _, by rw [integral_const_mul, h3]; ring⟩
  have h2 : HasSum (fun l : s => Real.pi * (S l * pker l x)) (Real.pi * (poisson S x).toReal) :=
    ((hasSum_subtype_iff_of_support_subset (hsup fun l => pker l x)).2 h1).mul_left _
  have h3 := hasSum_integral_of_summable_integral_norm
    (F := fun (l : s) t => cKr ε x t * (S l * pker (cpre ε l) t)) (fun l => (hb l).1) (by
      refine h2.summable.congr fun l => ?_
      rw [← (hb l).2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (cKr_pos h.pos x t).le (h.term_nonneg l t))).symm)
  simp_rw [(hb _).2] at h3
  rw [h2.unique h3]
  congr 1 with t
  rw [tsum_mul_left, tsum_subtype_eq_of_support_subset (hsup fun l => pker (cpre ε l) t)]

/-- The identity (4.4), `∫ K_x(t) ρ(t) dt = ℓ - P_Λ(x)`. -/
theorem integral_cKr_mul_rRho (h : DeepSet ε S) (ℓ x : ℝ) :
    ∫ t, cKr ε x t * rRho ε ℓ S t = ℓ - (poisson S x).toReal := by
  have hi := integrable_cKr h.pos h.le x
  have hc : Continuous fun t => ∑' l, S l * pker (cpre ε l) t := by
    have : (fun t => ∑' l, S l * pker (cpre ε l) t) = fun t => ℓ - Real.pi * rRho ε ℓ S t := by
      ext t; rw [rRho]; have := Real.pi_ne_zero; field_simp; ring
    rw [this]; exact continuous_const.sub (continuous_const.mul (h.continuous_rRho ℓ))
  have h2 : Integrable fun t => cKr ε x t * ∑' l, S l * pker (cpre ε l) t :=
    hi.mul_bdd (c := 3 * dsup S) hc.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (h.tsum_term_nonneg t)]; exact h.tsum_term_le t)
  have e : (fun t => cKr ε x t * rRho ε ℓ S t) = fun t => ℓ / Real.pi * cKr ε x t -
      Real.pi⁻¹ * (cKr ε x t * ∑' l, S l * pker (cpre ε l) t) := by
    ext t; rw [rRho]; ring
  rw [e, integral_sub (hi.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_cKr h.pos h.le, h.hasSum_integral_term]
  have := Real.pi_ne_zero
  field_simp

/-- The density is even if `Λ` is symmetric. -/
theorem rRho_neg (h : DeepSet ε S) (hs : IsSymmetric S) (ℓ t : ℝ) :
    rRho ε ℓ S (-t) = rRho ε ℓ S t := by
  have hinv : Function.Involutive fun l : ℂ => -conj l := fun l => by simp
  rw [rRho, rRho, ← hinv.toPerm.tsum_eq]
  congr 2
  refine tsum_congr fun l => ?_
  change (S (-conj l) : ℝ) * pker (cpre ε (-conj l)) (-t) = _
  rw [hs]
  by_cases hl : S l = 0
  · simp [hl]
  · rw [cpre_neg_conj h.pos h.le (h.deep l hl), pker, pker, norm_sub_sq, norm_sub_sq]
    simp only [neg_im, neg_re, conj_im, conj_re, neg_neg]
    ring

end DeepSet

end HalfLine
