module

public import HalfLine.WeightLog
public import HalfLine.WeightSet

/-!
# The weight of Section 5

For a multiset `V` in `{Im z ≤ -1}` with the Blaschke product `B` and a number `A ≥ 4 D(V)` the
weight is `Ψ(x-is) = 2 √(1+s²) + 1_{s>0} (2 log|B| + A s)`. It is the limit of the regularized
weights `Ψ_δ = 2 √(1+s²) + 1_{s>0} (log(|B|²+δ) - log(1+δ) + A s)`. The jump of the derivative of
`Ψ_δ` on the real line is `A - 4 P_V/(1+δ) ≥ 0` and `ΔΨ_δ ≥ 2 (1+s²)^{-3/2}`, so Hörmander's estimate
applies.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal

namespace HalfLine

namespace Hormander

/-- The lower bound `2 (1+s²)^{-3/2}` for the Laplacian of the weight. -/
def lapBound (z : ℂ) : ℝ := 2 / rt z.im ^ 3

/-- The regularized weight `Ψ_δ`. -/
def psiReg (V : ℂ → ℕ) (A δ : ℝ) (z : ℂ) : ℝ :=
  2 * rt z.im + if z.im < 0 then Real.log (‖blaschke V z‖ ^ 2 + δ) - Real.log (1 + δ) - A * z.im
    else 0

/-- The weight `Ψ`. -/
def psi (V : ℂ → ℕ) (A : ℝ) (z : ℂ) : ℝ :=
  2 * rt z.im + if z.im < 0 then Real.log (‖blaschke V z‖ ^ 2) - A * z.im else 0

variable {V : ℂ → ℕ} {A δ : ℝ}

theorem pt_re_im (z : ℂ) : pt (z.re, z.im) = z := rfl

theorem ne_conj_of_im (h1 : ∀ z, V z ≠ 0 → z.im ≤ -1) {z : ℂ} (hz : z.im < 1) (l : ℂ)
    (hl : V l ≠ 0) : z ≠ (starRingEnd ℂ) l := fun h => by
  have := congrArg im h
  rw [conj_im] at this
  linarith [h1 l hl]

theorem differentiableOn_blaschke_strip (hV : BlaschkeSet V) (h1 : ∀ z, V z ≠ 0 → z.im ≤ -1) :
    DifferentiableOn ℂ (blaschke V) {z | z.im < 1} := fun _ hz =>
  (differentiableAt_blaschke hV (ne_conj_of_im h1 hz)).differentiableWithinAt

theorem isOpen_im_lt_one : IsOpen {z : ℂ | z.im < 1} := isOpen_lt continuous_im continuous_const

theorem lw_pt (p : ℝ × ℝ) : lw (blaschke V) A δ p =
    2 * rt p.2 + (Real.log (‖blaschke V (pt p)‖ ^ 2 + δ) - Real.log (1 + δ) - A * p.2) := by
  rw [lw, nd, ← normSq_eq_norm_sq, normSq_apply]; congr 4; ring

theorem psiReg_upper (p : ℝ × ℝ) (hp : 0 ≤ p.2) : psiReg V A δ (pt p) = 2 * rt p.2 := by
  have : ¬ (pt p).im < 0 := not_lt.2 hp
  rw [psiReg, ite_eq_right this, add_zero]; rfl

theorem psiReg_lower (hV : BlaschkeSet V) (p : ℝ × ℝ) (hp : p.2 ≤ 0) :
    psiReg V A δ (pt p) = lw (blaschke V) A δ p := by
  rw [lw_pt]
  rcases hp.lt_or_eq with h | h
  · rw [psiReg, ite_eq_left (show (pt p).im < 0 from h)]; rfl
  · rw [psiReg_upper p h.ge, h]
    have h2 : pt p = ((p.1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [pt, h]
    rw [h2, norm_blaschke_real hV]
    simp

theorem continuous_psiReg (hV : BlaschkeSet V) (h1 : ∀ z, V z ≠ 0 → z.im ≤ -1) (hδ : 0 < δ) :
    Continuous (psiReg V A δ) := by
  have hc : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le continuous_im continuous_const
  have hc' : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
  have hr := continuous_rt
  have c1 : ContinuousOn (psiReg V A δ) {z | z.im ≤ 0} := by
    have hb : ContinuousOn (blaschke V) {z | z.im ≤ 0} :=
      (differentiableOn_blaschke_strip hV h1).continuousOn.mono fun z hz =>
        show z.im < 1 from lt_of_le_of_lt hz one_pos
    have h2 : ContinuousOn (fun z : ℂ => 2 * rt z.im + (Real.log (‖blaschke V z‖ ^ 2 + δ) -
        Real.log (1 + δ) - A * z.im)) {z | z.im ≤ 0} := by
      refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) (((ContinuousOn.log
        ((hb.norm.pow 2).add continuousOn_const) fun z _ =>
          (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ).ne').sub
          continuousOn_const).sub (Continuous.continuousOn (by fun_prop)))
    refine h2.congr fun z hz => ?_
    have := psiReg_lower (A := A) (δ := δ) hV (z.re, z.im) hz
    rw [lw_pt] at this
    exact this
  have c2 : ContinuousOn (psiReg V A δ) {z | 0 ≤ z.im} := by
    have h2 : ContinuousOn (fun z : ℂ => 2 * rt z.im) {z | 0 ≤ z.im} :=
      Continuous.continuousOn (by fun_prop)
    exact h2.congr fun z hz => psiReg_upper (V := V) (A := A) (δ := δ) (z.re, z.im) hz
  rw [← continuousOn_univ]
  refine (c1.union_of_isClosed c2 hc hc').mono fun z _ => ?_
  exact le_total z.im 0

/-- The basic inequality for the regularized weight. The jump of its derivative on the real line
is `A - 4 P_V/(1+δ)`. -/
theorem hWeight_psiReg (hV : BlaschkeSet V) (h1 : ∀ z, V z ≠ 0 → z.im ≤ -1)
    (hA : ∀ x, 4 * (poisson V x).toReal ≤ A) (hδ : 0 < δ) :
    HWeight (psiReg V A δ) lapBound := by
  have hb := differentiableOn_blaschke_strip hV h1
  have hb1 := hb.deriv isOpen_im_lt_one
  have hb2 := hb1.deriv isOpen_im_lt_one
  have hm : ∀ {z : ℂ}, z.im ≤ 0 → {z : ℂ | z.im < 1} ∈ 𝓝 z := fun hz =>
    isOpen_im_lt_one.mem_nhds (lt_of_le_of_lt hz one_pos)
  have hlow := sideWeight_lower (b := blaschke V) (b₁ := deriv (blaschke V))
    (b₂ := deriv (deriv (blaschke V))) (A := A) hδ
    (fun z hz => (hb.differentiableAt (hm hz)).hasDerivAt)
    (fun z hz => (hb1.differentiableAt (hm hz)).hasDerivAt)
    (hb2.continuousOn.mono fun z hz => show z.im < 1 from lt_of_le_of_lt hz one_pos)
  have hκ : Continuous lapBound := continuous_two_div_rt.comp continuous_im
  refine HWeight.of_sides (continuous_psiReg hV h1 hδ) hκ
    (fun z => div_pos two_pos (pow_pos (rt_pos _) 3)) sideWeight_upper hlow
    psiReg_upper (psiReg_lower hV) (fun x => ?_) (fun p _ => ?_) (fun p _ => ?_)
  · have e1 : pt (x, 0) = (x : ℂ) := rfl
    have e2 : ny (blaschke V) (deriv (blaschke V)) (x, 0) = 4 * (poisson V x).toReal := by
      have hn : (blaschke V x).re ^ 2 + (blaschke V x).im ^ 2 = 1 := by
        have := norm_blaschke_real hV x
        rw [← one_pow 2, ← this, ← normSq_eq_norm_sq, normSq_apply]; ring
      rw [ny, e1, (hasDerivAt_blaschke_real hV x).deriv]
      simp
      linear_combination (4 * (poisson V x).toReal) * hn
    have e3 : nd (blaschke V) δ (x, 0) = 1 + δ := by
      have := norm_blaschke_real hV x
      rw [nd, e1, ← one_pow 2, ← this, ← normSq_eq_norm_sq, normSq_apply]; ring
    have hP : 0 ≤ (poisson V x).toReal := ENNReal.toReal_nonneg
    simp only [lwy, e2, e3, zero_div, mul_zero, zero_add, sub_nonpos]
    refine le_trans ?_ (hA x)
    exact div_le_self (by positivity) (by linarith)
  · simp only [zero_add]; exact le_rfl
  · exact le_laplacian_lw hδ p

theorem rt_le (y : ℝ) : rt y ≤ 1 + |y| := by
  rw [rt, Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg y, sq_abs y]

/-- `Ψ_δ ≤ 2 + (A+2)|s|`, because `|B| ≤ 1` in the lower half-plane. -/
theorem psiReg_le (hV : BlaschkeSet V) (hA : 0 ≤ A) (hδ : 0 < δ) (z : ℂ) :
    psiReg V A δ z ≤ 2 + (A + 2) * |z.im| := by
  have h1 := rt_le z.im
  have h2 := abs_nonneg z.im
  have h2' := mul_nonneg hA h2
  rw [psiReg]
  split_ifs with h
  · have h3 : Real.log (‖blaschke V z‖ ^ 2 + δ) ≤ Real.log (1 + δ) := by
      apply Real.log_le_log (by positivity)
      have := pow_le_one₀ (n := 2) (norm_nonneg _) (norm_blaschke_le_one hV h.le)
      linarith
    have h4 : |z.im| = -z.im := abs_of_neg h
    rw [h4] at h1 ⊢
    linarith
  · linarith

theorem psi_le (hV : BlaschkeSet V) (hA : 0 ≤ A) {z : ℂ} (hz : blaschke V z ≠ 0 ∨ 0 ≤ z.im) :
    psi V A z ≤ 2 + (A + 2) * |z.im| := by
  have h1 := rt_le z.im
  have h2 := abs_nonneg z.im
  have h2' := mul_nonneg hA h2
  rw [psi]
  split_ifs with h
  · have h0 : blaschke V z ≠ 0 := hz.resolve_right (not_le.2 h)
    have h3 : Real.log (‖blaschke V z‖ ^ 2) ≤ 0 :=
      Real.log_nonpos (by positivity) (pow_le_one₀ (norm_nonneg _) (norm_blaschke_le_one hV h.le))
    have h4 : |z.im| = -z.im := abs_of_neg h
    rw [h4] at h1 ⊢
    linarith
  · linarith

theorem countable_support (hV : BlaschkeSet V) : {z | V z ≠ 0}.Countable := by
  have : {z | V z ≠ 0} = ⋃ n : ℕ, {z | V z ≠ 0 ∧ ‖z‖ ≤ n} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨⌈‖z‖⌉₊, h, Nat.le_ceil _⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]
  exact countable_iUnion fun n => (hV.fin n).countable

/-- The Blaschke product vanishes only on a null set. -/
theorem ae_blaschke_ne_zero (hV : BlaschkeSet V) (h1 : ∀ z, V z ≠ 0 → z.im ≤ -1) :
    ∀ᵐ z : ℂ, blaschke V z ≠ 0 ∨ 0 ≤ z.im := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_support hV).measure_zero volume)]
    with z hz
  by_cases h : 0 ≤ z.im
  · exact Or.inr h
  · refine Or.inl (blaschke_ne_zero hV (ne_conj_of_im h1 (by linarith)) ?_)
    by_contra h2
    exact hz h2

theorem tendsto_psiReg {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) {z : ℂ}
    (hz : blaschke V z ≠ 0 ∨ 0 ≤ z.im) :
    Tendsto (fun n => psiReg V A (u n) z) atTop (𝓝 (psi V A z)) := by
  simp only [psiReg, psi]
  split_ifs with h
  · have h0 : ‖blaschke V z‖ ^ 2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.2 (hz.resolve_right (not_le.2 h)))
    have h2 : Tendsto (fun n => Real.log (‖blaschke V z‖ ^ 2 + u n)) atTop
        (𝓝 (Real.log (‖blaschke V z‖ ^ 2))) := by
      refine (Real.continuousAt_log h0).tendsto.comp ?_
      simpa using tendsto_const_nhds.add hu
    have h3 : Tendsto (fun n => Real.log (1 + u n)) atTop (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (show Tendsto (fun n => 1 + u n) atTop (𝓝 1) by simpa using tendsto_const_nhds.add hu)
      simpa [Function.comp_def] using this
    have h4 := ((h2.sub h3).sub_const (A * z.im)).const_add (2 * rt z.im)
    simpa using h4
  · exact tendsto_const_nhds

/-- In the lower half-plane `e^{-Ψ_δ} ≤ 2 |B|^{-2}` for `0 < δ ≤ 1`. -/
theorem exp_neg_psiReg_le (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {z : ℂ} (hz : z.im < 0)
    {m : ℝ} (hm : 0 < m) (hb : m ≤ ‖blaschke V z‖) :
    Real.exp (-psiReg V A δ z) ≤ 2 * (m ^ 2)⁻¹ := by
  have h1 : m ^ 2 ≤ ‖blaschke V z‖ ^ 2 := by gcongr
  have h2 : Real.log (m ^ 2) ≤ Real.log (‖blaschke V z‖ ^ 2 + δ) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log (1 + δ) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
  have h4 := rt_pos z.im
  have h5 : 0 ≤ A * -z.im := mul_nonneg hA (by linarith)
  have h6 : 2 * (m ^ 2)⁻¹ = Real.exp (Real.log 2 - Real.log (m ^ 2)) := by
    rw [Real.exp_sub, Real.exp_log two_pos, Real.exp_log (by positivity), div_eq_mul_inv]
  rw [h6, psiReg, ite_eq_left hz]
  gcongr
  linarith

end Hormander

end HalfLine
