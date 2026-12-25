module

public import HalfLine.Balayage

/-!
# The density on the curve (Sections 4.1 and 4.2)

`DeepSet ε S` collects the assumptions on `Λ = S`: the points are outside the logarithmic region and
`D(S) < ∞`. The density is `ρ = (ℓ - P_W)/π`, where `W = φ⁻¹(S)`. We prove its analytic
continuation to `Ω`, the estimates (4.5), and the identity (4.4), `∫ K_x ρ = ℓ - P_S(x)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- Assumptions of Section 4 on the multiset. -/
structure DeepSet (ε : ℝ) (S : ℂ → ℕ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1 / 4
  deep : ∀ l, S l ≠ 0 → Deep ε l
  fin : poissonSup S < ⊤

/-- `D(S)` as a real number. -/
def dsup (S : ℂ → ℕ) : ℝ := (poissonSup S).toReal

theorem dsup_nonneg (S : ℂ → ℕ) : 0 ≤ dsup S := ENNReal.toReal_nonneg

theorem poisson_term {S : ℂ → ℕ} (hS : InLowerHalfPlane S) (x : ℝ) (l : ℂ) :
    (S l : ℝ≥0∞) * ENNReal.ofReal (|l.im| / ‖(x : ℂ) - l‖ ^ 2) =
      ENNReal.ofReal (S l * pker l x) := by
  by_cases h : S l = 0
  · simp [h]
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, pker, abs_of_neg (hS l h)]

/-- The Poisson density as a sum of real numbers. -/
theorem hasSum_poisson {S : ℂ → ℕ} (hS : InLowerHalfPlane S) {x : ℝ} (h : poisson S x ≠ ⊤) :
    HasSum (fun l => S l * pker l x) (poisson S x).toReal := by
  have h0 : ∀ l, 0 ≤ S l * pker l x := fun l => by
    by_cases h : S l = 0
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (pker_pos (hS l h) x).le
  unfold poisson at h ⊢
  simp_rw [poisson_term hS] at h ⊢
  have h1 := (ENNReal.summable_toReal h).hasSum
  rw [← ENNReal.tsum_toReal_eq fun l => ENNReal.ofReal_ne_top] at h1
  simpa only [ENNReal.toReal_ofReal (h0 _)] using h1

/-- The terms of the density `P_W` in the complex domain. -/
def rterm (ε : ℝ) (S : ℂ → ℕ) (l z : ℂ) : ℂ :=
  S l * (-(cpre ε l).im / ((z - cpre ε l) * (z - conj (cpre ε l))))

/-- The density `ρ(z) = (ℓ - ∑ v/((z-b)² + v²))/π`. -/
def cRho (ε ℓ : ℝ) (S : ℂ → ℕ) (z : ℂ) : ℂ := (ℓ - ∑' l, rterm ε S l z) / Real.pi

/-- The density on the real line. -/
def rRho (ε ℓ : ℝ) (S : ℂ → ℕ) (t : ℝ) : ℝ := (ℓ - ∑' l, S l * pker (cpre ε l) t) / Real.pi

theorem rterm_ofReal (ε : ℝ) (S : ℂ → ℕ) (l : ℂ) (t : ℝ) :
    rterm ε S l t = ((S l * pker (cpre ε l) t : ℝ) : ℂ) := by
  rw [ofReal_mul, pker_ofReal, rterm]; simp

theorem cRho_ofReal (ε ℓ : ℝ) (S : ℂ → ℕ) (t : ℝ) : cRho ε ℓ S t = rRho ε ℓ S t := by
  simp only [cRho, rRho, rterm_ofReal]
  rw [← ofReal_tsum]; push_cast; rfl

namespace DeepSet

variable {ε : ℝ} {S : ℂ → ℕ}

theorem low (h : DeepSet ε S) : InLowerHalfPlane S := fun l hl => by
  linarith [(h.deep l hl).im_pos h.pos]

theorem poisson_ne_top (h : DeepSet ε S) (x : ℝ) : poisson S x ≠ ⊤ :=
  ((le_iSup _ x).trans_lt h.fin).ne

theorem poisson_le (h : DeepSet ε S) (x : ℝ) : (poisson S x).toReal ≤ dsup S :=
  ENNReal.toReal_mono h.fin.ne (le_iSup _ x)

theorem pre_im (h : DeepSet ε S) {l : ℂ} (hl : S l ≠ 0) : (cpre ε l).im < 0 :=
  cpre_im_neg h.pos h.le (h.deep l hl)

theorem term_nonneg (h : DeepSet ε S) (l : ℂ) (t : ℝ) : 0 ≤ S l * pker (cpre ε l) t := by
  by_cases hl : S l = 0
  · simp [hl]
  · exact mul_nonneg (Nat.cast_nonneg _) (pker_pos (h.pre_im hl) t).le

theorem term_le (h : DeepSet ε S) (l : ℂ) (t : ℝ) :
    S l * pker (cpre ε l) t ≤ 3 * (S l * pker l t) := by
  by_cases hl : S l = 0
  · simp [hl]
  · have := kernel_cpre_le h.pos h.le (h.deep l hl) t
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

theorem summable_term (h : DeepSet ε S) (t : ℝ) : Summable fun l => S l * pker (cpre ε l) t :=
  Summable.of_nonneg_of_le (h.term_nonneg · t) (h.term_le · t)
    ((hasSum_poisson h.low (h.poisson_ne_top t)).summable.mul_left 3)

/-- `P_W ≤ 3 P_Λ ≤ 3 D(Λ)`. -/
theorem tsum_term_le (h : DeepSet ε S) (t : ℝ) : ∑' l, S l * pker (cpre ε l) t ≤ 3 * dsup S := by
  have h1 := hasSum_poisson h.low (h.poisson_ne_top t)
  have h2 := (h.summable_term t).tsum_le_tsum (h.term_le · t) (h1.summable.mul_left 3)
  rw [tsum_mul_left, h1.tsum_eq] at h2
  linarith [h.poisson_le t]

theorem tsum_term_nonneg (h : DeepSet ε S) (t : ℝ) : 0 ≤ ∑' l, S l * pker (cpre ε l) t :=
  tsum_nonneg (h.term_nonneg · t)

/-- For `z ∈ Ω` the distances to `p` and to its conjugate are comparable with `|Re z - p|`. -/
theorem norm_sub_pre_ge (h : DeepSet ε S) {l z : ℂ} (hl : S l ≠ 0) (hz : z ∈ cOmega ε) :
    14 / 15 * ‖(z.re : ℂ) - cpre ε l‖ ≤ ‖z - cpre ε l‖ ∧
      14 / 15 * ‖(z.re : ℂ) - cpre ε l‖ ≤ ‖z - conj (cpre ε l)‖ := by
  set p := cpre ε l
  have h1 := ch_cpre_le h.pos h.le (h.deep l hl)
  have h2 := (abs_le.1 (abs_ch_sub_le h.pos z.re p.re)).2
  have h3 := abs_re_le_norm ((z.re : ℂ) - p)
  have h4 := abs_im_le_norm ((z.re : ℂ) - p)
  have h5 := neg_le_abs p.im
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, zero_sub, abs_neg] at h3 h4
  have hz' : |z.im| < ch ε z.re / 6 := hz
  have h6 : ε * |z.re - p.re| ≤ 1 / 4 * |z.re - p.re| :=
    mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
  have h7 : ‖(z.re : ℂ) - z‖ = |z.im| := by
    have : (z.re : ℂ) - z = -(z.im * I) := by linear_combination (re_add_im z)
    rw [this, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have h8 := norm_sub_le_norm_sub_add_norm_sub (z.re : ℂ) z p
  have h9 := norm_sub_le_norm_sub_add_norm_sub (z.re : ℂ) z (conj p)
  have h10 : ‖(z.re : ℂ) - conj p‖ = ‖(z.re : ℂ) - p‖ := by
    rw [← norm_conj, map_sub, conj_conj, conj_ofReal]
  rw [h7] at h8 h9
  rw [h10] at h9
  constructor <;> linarith

theorem norm_rterm_le (h : DeepSet ε S) {z : ℂ} (hz : z ∈ cOmega ε) (l : ℂ) :
    ‖rterm ε S l z‖ ≤ 2 * (S l * pker (cpre ε l) z.re) := by
  by_cases hl : S l = 0
  · simp [rterm, hl]
  obtain ⟨h1, h2⟩ := h.norm_sub_pre_ge hl hz
  have hp := h.pre_im hl
  have h3 := norm_sub_pos_of_im hp z.re
  rw [rterm, norm_mul, norm_natCast, norm_div, norm_mul, ← ofReal_neg, norm_real,
    Real.norm_of_nonneg (by linarith), mul_left_comm, pker]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  set r := ‖(z.re : ℂ) - cpre ε l‖
  have h4 := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  rw [← mul_div_assoc, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h4) (by positivity)]
  have hp' : 0 < -(cpre ε l).im := by linarith
  calc -(cpre ε l).im * r ^ 2 ≤ 2 * -(cpre ε l).im * (14 / 15 * r * (14 / 15 * r)) := by
        nlinarith [mul_pos hp' (pow_pos h3 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)

theorem summable_rterm (h : DeepSet ε S) {z : ℂ} (hz : z ∈ cOmega ε) :
    Summable fun l => rterm ε S l z :=
  Summable.of_norm_bounded ((h.summable_term z.re).mul_left 2) (h.norm_rterm_le hz)

theorem norm_tsum_rterm_le (h : DeepSet ε S) {z : ℂ} (hz : z ∈ cOmega ε) :
    ‖∑' l, rterm ε S l z‖ ≤ 6 * dsup S := by
  have h1 := tsum_of_norm_bounded ((h.summable_term z.re).mul_left 2).hasSum (h.norm_rterm_le hz)
  rw [tsum_mul_left] at h1
  linarith [h.tsum_term_le z.re]

/-- A Harnack type estimate which gives locally uniform convergence. -/
theorem harnack (h : DeepSet ε S) {R t : ℝ} (ht : |t| ≤ R) (l : ℂ) :
    S l * pker (cpre ε l) t ≤ (2 + 2 * R ^ 2 / ε ^ 2) * (S l * pker (cpre ε l) 0) := by
  by_cases hl : S l = 0
  · simp [hl]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  set p := cpre ε l
  have hp : p.im < 0 := h.pre_im hl
  have hε := h.pos
  have h1 := ch_cpre_le h.pos h.le (h.deep l hl)
  have h2 := le_ch hε p.re
  have h3 := norm_sub_pos_of_im hp t
  have h4 := norm_sub_pos_of_im hp 0
  have h5 : ε ≤ ‖(t : ℂ) - p‖ := by
    have := abs_im_le_norm ((t : ℂ) - p)
    simp only [sub_im, ofReal_im, zero_sub, abs_neg] at this
    linarith [neg_le_abs p.im]
  have h6 : ‖((0 : ℝ) : ℂ) - p‖ ^ 2 ≤ (2 + 2 * R ^ 2 / ε ^ 2) * ‖(t : ℂ) - p‖ ^ 2 := by
    have h7 : ‖((0 : ℝ) : ℂ) - p‖ ≤ |t| + ‖(t : ℂ) - p‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub ((0 : ℝ) : ℂ) t p
      rwa [← ofReal_sub, norm_real, zero_sub, norm_neg, Real.norm_eq_abs] at this
    have h8 : R ^ 2 ≤ R ^ 2 / ε ^ 2 * ‖(t : ℂ) - p‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h5 2) (sq_nonneg R)
    have h9 : |t| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc ‖((0 : ℝ) : ℂ) - p‖ ^ 2 ≤ (|t| + ‖(t : ℂ) - p‖) ^ 2 := by gcongr
      _ ≤ 2 * |t| ^ 2 + 2 * ‖(t : ℂ) - p‖ ^ 2 := by nlinarith [sq_nonneg (|t| - ‖(t : ℂ) - p‖)]
      _ ≤ 2 * (R ^ 2 / ε ^ 2 * ‖(t : ℂ) - p‖ ^ 2) + 2 * ‖(t : ℂ) - p‖ ^ 2 := by linarith
      _ = _ := by ring
  rw [pker, pker, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp' : 0 ≤ -p.im := by linarith
  calc _ ≤ -p.im * ((2 + 2 * R ^ 2 / ε ^ 2) * ‖(t : ℂ) - p‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- The density is analytic in `Ω`. -/
theorem differentiableOn_cRho (h : DeepSet ε S) (ℓ : ℝ) :
    DifferentiableOn ℂ (cRho ε ℓ S) (cOmega ε) := by
  have key : DifferentiableOn ℂ (fun z => ∑' l, rterm ε S l z) (cOmega ε) := by
    intro z hz
    set R := |z.re| + 1
    have hV : IsOpen (cOmega ε ∩ {w : ℂ | |w.re| < R}) :=
      (isOpen_cOmega ε).inter (isOpen_lt (by fun_prop) continuous_const)
    have hd := differentiableOn_tsum_of_summable_norm (F := rterm ε S)
      (((h.summable_term 0).mul_left (2 + 2 * R ^ 2 / ε ^ 2)).mul_left 2)
      (U := cOmega ε ∩ {w : ℂ | |w.re| < R}) (fun l => ?_) hV
      fun l w hw => (h.norm_rterm_le hw.1 l).trans
        (mul_le_mul_of_nonneg_left (h.harnack (le_of_lt hw.2) l) zero_le_two)
    · exact (hd.differentiableAt (hV.mem_nhds ⟨hz, by simp [R]⟩)).differentiableWithinAt
    · by_cases hl : S l = 0
      · rw [show rterm ε S l = fun _ => 0 by ext; simp [rterm, hl]]
        exact differentiableOn_const _
      · intro w hw
        obtain ⟨h1, h2⟩ := h.norm_sub_pre_ge hl hw.1
        have h3 := norm_sub_pos_of_im (h.pre_im hl) w.re
        have h4 : w - cpre ε l ≠ 0 := norm_pos_iff.1 (by linarith)
        have h5 : w - conj (cpre ε l) ≠ 0 := norm_pos_iff.1 (by linarith)
        have h6 : DifferentiableAt ℂ (fun z => (z - cpre ε l) * (z - conj (cpre ε l))) w := by
          fun_prop
        have h7 : DifferentiableAt ℂ (fun _ : ℂ => (-(cpre ε l).im : ℂ)) w := by fun_prop
        exact ((h7.div h6 (mul_ne_zero h4 h5)).const_mul (S l : ℂ)).differentiableWithinAt
  exact (key.const_sub _).div_const _

end DeepSet

end HalfLine
