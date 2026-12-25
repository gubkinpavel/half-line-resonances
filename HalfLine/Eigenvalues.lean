module

public import HalfLine.JostDecay

/-!
# Eigenvalues and zeros of the Jost function

The zeros of `w` in the open upper half-plane lie on the imaginary axis, and `-κ²` is an eigenvalue
if and only if `w(iκ) = 0`. This proves `isEigenvalue_iff` and `noEigenvalues_iff`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℝ}

theorem psi_ne_zero_right (hq : IsPotential q) (z : ℂ) {x : ℝ} (hx : supportEnd q ≤ x) :
    psi q z x ≠ 0 := by
  rw [(psi_right hq z hx).1]; exact Complex.exp_ne_zero _

theorem integrableOn_psi_sq (hq : IsPotential q) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun x => ‖psi q z x‖ ^ 2) (Ioi 0) := by
  obtain ⟨C, hC⟩ := fP_decay (em_cpx hq) z
  have hc := (sol_psi hq z).fst.continuous
  refine (integrable_exp_Ioi (by linarith : 0 < 2 * z.im) (C ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖psi q z x‖ ^ 2 ≤ (C * Real.exp (-z.im * x)) ^ 2 := by
        gcongr; exact (hC x (mem_Ioi.1 hx).le).1
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf

/-- The Lagrange identity for `ψ` and its conjugate on `[0,x]`. -/
theorem lagrange_psi_conj (hq : IsPotential q) {z : ℂ} (h0 : jostFunction q z = 0) (x : ℝ) :
    wr (psi q z) (psi' q z) (fun x => conj (psi q z x)) (fun x => conj (psi' q z x)) x =
      (z ^ 2 - conj (z ^ 2)) * ((∫ t in (0 : ℝ)..x, ‖psi q z t‖ ^ 2 : ℝ) : ℂ) := by
  have hs := sol_psi hq z
  have h := (hs.lagrange hs.conj).eq 0 x
  have e0 : wr (psi q z) (psi' q z) (fun x => conj (psi q z x)) (fun x => conj (psi' q z x)) 0
      = 0 := by
    have : psi q z 0 = 0 := (psi_zero hq z).trans h0
    simp [wr, this]
  rw [e0, sub_zero, intervalIntegral.integral_const_mul] at h
  rw [h, ← intervalIntegral.integral_ofReal]
  congr 2; ext t
  rw [mul_conj, normSq_eq_norm_sq]

/-- The zeros of `w` in the open upper half-plane lie on the imaginary axis. -/
theorem jost_re_eq_zero (hq : IsPotential q) {z : ℂ} (hz : 0 < z.im)
    (h0 : jostFunction q z = 0) : z.re = 0 := by
  obtain ⟨C, hC⟩ := fP_decay (em_cpx hq) z
  have hc := (sol_psi hq z).fst.continuous
  set W := wr (psi q z) (psi' q z) (fun x => conj (psi q z x)) (fun x => conj (psi' q z x))
  have hW : Tendsto W atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => 2 * C ^ 2 * Real.exp (-(2 * z.im) * x)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => -(2 * z.im) * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (2 * C ^ 2)
    refine squeeze_zero_norm' ?_ he
    filter_upwards [eventually_ge_atTop 0] with x hx
    obtain ⟨h1, h2⟩ := hC x hx
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    have e : Real.exp (-(2 * z.im) * x) = Real.exp (-z.im * x) * Real.exp (-z.im * x) := by
      rw [← Real.exp_add]; ring_nf
    have h3 := (norm_nonneg _).trans h1
    calc _ ≤ (C * Real.exp (-z.im * x)) * (C * Real.exp (-z.im * x)) +
          (C * Real.exp (-z.im * x)) * (C * Real.exp (-z.im * x)) := by gcongr
      _ = _ := by rw [e]; ring
  set L := supportEnd q + 1
  have hL : 0 < L := by have := supportEnd_nonneg q; positivity
  have hpos : 0 < ∫ t in (0 : ℝ)..L, ‖psi q z t‖ ^ 2 := by
    refine intervalIntegral.integral_pos hL (hc.norm.pow 2).continuousOn
      (fun t _ => by positivity) ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
    have := norm_pos_iff.2 (psi_ne_zero_right hq z (x := L) (by simp [L]))
    positivity
  have hle : ∀ᶠ x in atTop, ‖z ^ 2 - conj (z ^ 2)‖ * (∫ t in (0 : ℝ)..L, ‖psi q z t‖ ^ 2) ≤
      ‖W x‖ := by
    filter_upwards [eventually_ge_atTop L] with x hx
    rw [show W x = _ from lagrange_psi_conj hq h0 x, norm_mul, norm_real]
    gcongr
    refine le_trans ?_ (le_abs_self _)
    refine intervalIntegral.integral_mono_interval le_rfl hL.le hx
      (Eventually.of_forall fun t => by positivity) ((hc.norm.pow 2).intervalIntegrable _ _)
  have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds hW.norm hle
  rw [norm_zero] at h1
  have h2 : ‖z ^ 2 - conj (z ^ 2)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left h1 hpos) (norm_nonneg _)
  have h3 := congrArg im (norm_eq_zero.1 h2)
  simp only [sub_im, conj_im, zero_im] at h3
  have h4 : z.re * z.im = 0 := by
    rw [sq, mul_im] at h3; linarith
  exact (mul_eq_zero.1 h4).resolve_right hz.ne'

/-- A nonzero square integrable solution with `f(0) = 0` at the energy `k²`, `Im k ≥ 0`, forces
`w(k) = 0`, and `k ≠ 0`. -/
theorem jost_eq_zero_of_eigenfunction (hq : IsPotential q) {k : ℂ} (hk : 0 ≤ k.im) {f g : ℝ → ℂ}
    (h : IsSolution q (k ^ 2) f g) (h0 : f 0 = 0) (hne : ∃ x : ℝ, 0 ≤ x ∧ f x ≠ 0)
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) : jostFunction q k = 0 ∧ k ≠ 0 := by
  have hs := h.sol hq
  have hp := (isJostSolution_psi hq k).1.sol hq
  have hloc := locallyIntegrable_glued hq (k ^ 2)
  have hi : IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioi 0) := hf.integrable_norm_pow two_ne_zero
  have hw := wr_eq_zero_of_integrableOn hs hp (C := ‖k‖ + 2) (by positivity) (by
    filter_upwards [fP_eventually_bdd (em_cpx hq) hk, eventually_ge_atTop 0] with x hx hx0
    simpa [hx0] using hx) (hi.congr_fun (fun x hx => by simp [(mem_Ioi.1 hx).le])
      measurableSet_Ioi)
  have hw' : g 0 * jostFunction q k = 0 := by
    have : f 0 * psi' q k 0 - g 0 * psi q k 0 = 0 := by simpa [wr] using hw
    rw [h0, psi_zero hq] at this
    linear_combination -this
  have hg0 : g 0 ≠ 0 := by
    intro hg
    obtain ⟨x, hx, hx'⟩ := hne
    have := hs.eq_zero hloc (x₀ := 0) (by simp [h0]) (by simp [hg]) x
    exact hx' (by simpa [hx] using this)
  refine ⟨(mul_eq_zero.1 hw').resolve_left hg0, ?_⟩
  rintro rfl
  have hR := supportEnd_nonneg q
  obtain ⟨c, hc⟩ := hs.eq_smul hloc hp hw ⟨supportEnd q, by
    simpa [hR] using psi_ne_zero_right hq 0 le_rfl⟩
  have hc' : ∀ x, supportEnd q ≤ x → f x = c := fun x hx => by
    have := hc x
    simpa [hR.trans hx, (psi_right hq 0 hx).1] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx, hx'⟩ := hne
    exact hx' (by simpa [hx] using hc x)
  have h5 := frequently_norm_le_one (f := fun x => (2 / c) * f x)
    (by simpa [IntegrableOn, mul_pow] using hi.const_mul (‖2 / c‖ ^ 2))
  obtain ⟨x, hx1, hx2⟩ := (h5.and_eventually (eventually_ge_atTop (supportEnd q))).exists
  rw [hc' x hx2, div_mul_cancel₀ _ hc0] at hx1
  norm_num at hx1

/-- `isEigenvalue_iff` of `Challenge.lean`. -/
theorem isEigenvalue_iff_main (q : ℝ → ℝ) (hq : IsPotential q) (E : ℝ) :
    IsEigenvalue q E ↔ ∃ κ : ℝ, 0 < κ ∧ E = -κ ^ 2 ∧ jostFunction q (κ * I) = 0 := by
  constructor
  · rintro ⟨f, g, h, h0, hne, hf⟩
    rcases lt_or_ge E 0 with hE | hE
    · refine ⟨√(-E), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring, ?_⟩
      have h1 : ((√(-E) : ℝ) * I : ℂ) ^ 2 = E := by
        rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]; simp
      rw [← h1] at h
      exact (jost_eq_zero_of_eigenfunction hq (by simp [Real.sqrt_nonneg]) h h0 hne hf).1
    · exfalso
      have h1 : ((√E : ℝ) : ℂ) ^ 2 = E := by rw [← ofReal_pow, Real.sq_sqrt hE]
      rw [← h1] at h
      obtain ⟨h2, h3⟩ := jost_eq_zero_of_eigenfunction hq (by simp) h h0 hne hf
      exact jost_ne_zero_real hq (by exact_mod_cast h3) h2
  · rintro ⟨κ, hκ, rfl, hw⟩
    have hs := (isJostSolution_psi hq (κ * I)).1
    rw [show (κ * I : ℂ) ^ 2 = ((-κ ^ 2 : ℝ) : ℂ) by rw [mul_pow, I_sq]; push_cast; ring] at hs
    refine ⟨_, _, hs, (psi_zero hq _).trans hw,
      ⟨supportEnd q, supportEnd_nonneg q, psi_ne_zero_right hq _ le_rfl⟩, ?_⟩
    rw [memLp_two_iff_integrable_sq_norm
      (sol_psi hq _).fst.continuous.aestronglyMeasurable]
    exact integrableOn_psi_sq hq (by simpa using hκ)

/-- `noEigenvalues_iff` of `Challenge.lean`. -/
theorem noEigenvalues_iff_main (q : ℝ → ℝ) (hq : IsPotential q) :
    NoEigenvalues q ↔ ∀ z : ℂ, 0 < z.im → jostFunction q z ≠ 0 := by
  constructor
  · intro h z hz hw
    have h1 := jost_re_eq_zero hq hz hw
    refine h (-z.im ^ 2) ((isEigenvalue_iff_main q hq _).2 ⟨z.im, hz, rfl, ?_⟩)
    rwa [show (z.im * I : ℂ) = z by apply Complex.ext <;> simp [h1]]
  · intro h E hE
    obtain ⟨κ, hκ, -, hw⟩ := (isEigenvalue_iff_main q hq E).1 hE
    exact h _ (by simpa using hκ) hw

end HalfLine
