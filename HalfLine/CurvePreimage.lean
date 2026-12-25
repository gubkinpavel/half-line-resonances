module

public import HalfLine.CurvePhi

/-!
# The preimages of the points of `Λ` (Section 4.1, formula (4.2))

A point `λ` outside the logarithmic region equals `φ(p)` for some `p = b - iv` in the lower
half-plane (a fixed point argument), and `|p - λ| ≤ y/3`, where `y = -Im λ`. This gives the
estimates (4.2) and the comparison of the Poisson kernels of `p` and `λ`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace HalfLine

local notation "𝕖" => eC

variable {ε : ℝ}

/-- The hypothesis on a point of `Λ`: it is outside the region (1.2) with `c = 40 ε`. -/
def Deep (ε : ℝ) (l : ℂ) : Prop := 40 * ε * Real.log (𝕖 + ‖l‖) ≤ -l.im

theorem one_le_log_e_add (l : ℂ) : 1 ≤ Real.log (𝕖 + ‖l‖) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (norm_nonneg l))

theorem Deep.im_pos (hε : 0 < ε) {l : ℂ} (hl : Deep ε l) : 0 < -l.im := by
  have := one_le_log_e_add l
  unfold Deep at hl; nlinarith

theorem im_le_of_mem_ball {l p : ℂ} (h : ‖p - l‖ ≤ -l.im / 3) : p.im ≤ 2 / 3 * l.im := by
  have := (abs_le.1 ((abs_im_le_norm (p - l)).trans h)).2
  rw [sub_im] at this; linarith

theorem log_e_add_le {l p : ℂ} (hl : l.im < 0) (h : ‖p - l‖ ≤ -l.im / 3) :
    Real.log (𝕖 + ‖p‖) ≤ 2 * Real.log (𝕖 + ‖l‖) := by
  have h1 : ‖p‖ ≤ 2 * ‖l‖ := by
    have h2 := norm_le_norm_add_norm_sub l p
    rw [norm_sub_rev] at h2
    have h3 := (neg_le_abs _).trans (abs_im_le_norm l)
    linarith [norm_nonneg l]
  have h0 := norm_nonneg l
  have h4 := norm_nonneg p
  rw [show 2 * Real.log (𝕖 + ‖l‖) = Real.log ((𝕖 + ‖l‖) ^ 2) by rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by linarith [e_pos]) ?_
  nlinarith [e_gt]

theorem norm_log_term_le (hε : 0 < ε) {l p : ℂ} (hl : Deep ε l) (h : ‖p - l‖ ≤ -l.im / 3) :
    ‖2 * I * (ε : ℂ) * log ((𝕖 : ℂ) + I * p)‖ ≤ -l.im / 3 := by
  have hl0 := hl.im_pos hε
  have hp : p.im ≤ 0 := (im_le_of_mem_ball h).trans (by linarith)
  have h1 : ‖log ((𝕖 : ℂ) + I * p)‖ ≤ 2 * Real.log (𝕖 + ‖l‖) + 3.15 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im]
    refine add_le_add ?_ ((abs_arg_le_pi _).trans Real.pi_lt_d2.le)
    have h2 : 1 ≤ Real.log ‖(𝕖 : ℂ) + I * p‖ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (one_le_norm_e_add hp)
    rw [abs_of_pos (by linarith)]
    refine le_trans (Real.log_le_log (by linarith [one_le_norm_e_add hp, e_pos]) ?_)
      (log_e_add_le (by linarith) h)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg e_pos.le]
  have h3 := one_le_log_e_add l
  unfold Deep at hl
  rw [norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat, norm_real, Real.norm_of_nonneg hε.le]
  nlinarith

/-- Every point outside the logarithmic region belongs to `φ(ℂ₋)`. -/
theorem exists_preimage (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {l : ℂ} (hl : Deep ε l) :
    ∃ p : ℂ, ‖p - l‖ ≤ -l.im / 3 ∧ cphi ε p = l := by
  have hl0 := hl.im_pos hε
  set f : ℂ → ℂ := fun p => l + 2 * I * ε * log ((𝕖 : ℂ) + I * p) with hf
  set s := Metric.closedBall l (-l.im / 3)
  have hmem : ∀ p, p ∈ s ↔ ‖p - l‖ ≤ -l.im / 3 := fun p => by
    simp only [s, Metric.mem_closedBall, dist_eq_norm]
  have hm : MapsTo f s s := fun p hp => by
    rw [hmem] at hp ⊢
    simpa [hf] using norm_log_term_le hε hl hp
  have hc : ContractingWith (1 / 2) (hm.restrict f s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    have hp : (p : ℂ).im ≤ 0 := (im_le_of_mem_ball ((hmem _).1 p.2)).trans (by linarith)
    have hq : (q : ℂ).im ≤ 0 := (im_le_of_mem_ball ((hmem _).1 q.2)).trans (by linarith)
    have := norm_cphi_sub_sub_le hε hε' hq hp
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [MapsTo.val_restrict_apply, hf, cphi] at this ⊢
    rw [norm_sub_rev (p : ℂ)]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by norm_num)))
    congr 1; ring
  obtain ⟨p, hp, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete)
    hm hc (Metric.mem_closedBall_self (by linarith)) (edist_ne_top _ _)
  refine ⟨p, (hmem p).1 hp, ?_⟩
  have : l + 2 * I * ε * log ((𝕖 : ℂ) + I * p) = p := hfix
  rw [cphi]; linear_combination -this

/-- The map `φ⁻¹` on `Λ`. -/
def cpre (ε : ℝ) (l : ℂ) : ℂ := Function.invFunOn (cphi ε) {z | z.im ≤ 0} l

theorem cpre_spec (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {l : ℂ} (hl : Deep ε l) :
    ‖cpre ε l - l‖ ≤ -l.im / 3 ∧ cphi ε (cpre ε l) = l := by
  obtain ⟨p, h1, h2⟩ := exists_preimage hε hε' hl
  have hp : p ∈ {z : ℂ | z.im ≤ 0} := (im_le_of_mem_ball h1).trans (by linarith [hl.im_pos hε])
  have : cpre ε l = p := by
    rw [cpre, ← h2]
    exact (cphi_injOn hε hε').leftInvOn_invFunOn hp
  rw [this]; exact ⟨h1, h2⟩

theorem cpre_im_neg (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {l : ℂ} (hl : Deep ε l) :
    (cpre ε l).im < 0 :=
  (im_le_of_mem_ball (cpre_spec hε hε' hl).1).trans_lt (by linarith [hl.im_pos hε])

theorem deep_neg_conj {l : ℂ} (hl : Deep ε l) : Deep ε (-conj l) := by
  simpa [Deep] using hl

theorem cpre_neg_conj (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {l : ℂ} (hl : Deep ε l) :
    cpre ε (-conj l) = -conj (cpre ε l) := by
  have h1 := cpre_im_neg hε hε' hl
  refine cphi_injOn hε hε' (cpre_im_neg hε hε' (deep_neg_conj hl)).le ?_ ?_
  · simpa using h1.le
  · rw [(cpre_spec hε hε' (deep_neg_conj hl)).2, cphi_neg_conj ε h1.le, (cpre_spec hε hε' hl).2]

/-- Part of (4.2): `h(b) ≤ (3/20) v`. -/
theorem ch_cpre_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {l : ℂ} (hl : Deep ε l) :
    ch ε (cpre ε l).re ≤ 3 / 20 * -(cpre ε l).im := by
  have h1 := (cpre_spec hε hε' hl).1
  have h2 := im_le_of_mem_ball h1
  have h0 := hl.im_pos hε
  have h3 := log_e_add_le (by linarith) h1
  have h4 : Real.log (𝕖 ^ 2 + (cpre ε l).re ^ 2) ≤ 2 * Real.log (𝕖 + ‖cpre ε l‖) := by
    rw [show 2 * Real.log (𝕖 + ‖cpre ε l‖) = Real.log ((𝕖 + ‖cpre ε l‖) ^ 2) by
      rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (esq_pos _) ?_
    have h5 := abs_re_le_norm (cpre ε l)
    have := sq_le_sq' (by linarith [neg_abs_le (cpre ε l).re, h5]) ((le_abs_self _).trans h5)
    nlinarith [norm_nonneg (cpre ε l), e_pos]
  unfold Deep at hl
  unfold ch
  nlinarith [one_le_log_e_add l]

/-- Comparison of the Poisson kernels of `p = φ⁻¹(λ)` and of `λ`. -/
theorem kernel_cpre_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {l : ℂ} (hl : Deep ε l) (t : ℝ) :
    -(cpre ε l).im / ‖(t : ℂ) - cpre ε l‖ ^ 2 ≤ 3 * (-l.im / ‖(t : ℂ) - l‖ ^ 2) := by
  set p := cpre ε l
  have h1 := (cpre_spec hε hε' hl).1
  have h2 := im_le_of_mem_ball h1
  have h0 := hl.im_pos hε
  have h3 := abs_im_le_norm ((t : ℂ) - p)
  have h4 := abs_im_le_norm ((t : ℂ) - l)
  have h6 := abs_im_le_norm (p - l)
  simp only [sub_im, ofReal_im, zero_sub, abs_neg] at h3 h4 h6
  have h5 : ‖(t : ℂ) - l‖ ≤ 3 / 2 * ‖(t : ℂ) - p‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (t : ℂ) p l
    have := neg_le_abs p.im
    linarith
  have h7 : 0 < ‖(t : ℂ) - l‖ := by linarith [neg_le_abs l.im]
  have h8 : 0 < ‖(t : ℂ) - p‖ := by linarith
  have h9 : -p.im ≤ 4 / 3 * -l.im := by linarith [neg_le_abs (p.im - l.im)]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h10 : ‖(t : ℂ) - l‖ ^ 2 ≤ 9 / 4 * ‖(t : ℂ) - p‖ ^ 2 := by nlinarith
  calc -p.im * ‖(t : ℂ) - l‖ ^ 2 ≤ (4 / 3 * -l.im) * (9 / 4 * ‖(t : ℂ) - p‖ ^ 2) :=
        mul_le_mul h9 h10 (by positivity) (by linarith)
    _ = 3 * -l.im * ‖(t : ℂ) - p‖ ^ 2 := by ring

end HalfLine
