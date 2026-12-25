module

public import HalfLine.InnerBound
public import HalfLine.EntireLinear

/-!
# Factorization of the inner function of a Jost function

`I(z) = e^{-iLz} F(z) / F(-z)` equals `e^{-iaz} B(z)` with `a ≥ 0`, where `B` is the Blaschke product
with the zeros of `F`. This replaces the canonical factorization of inner functions, which the
manuscript cites from Garnett's book: the quotient `h = I/B` is an entire function without zeros,
`|h| ≤ 1` in the lower half-plane and `h(z) conj h(conj z) = 1`, so `h = e^g` and `g` is linear.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex

namespace HalfLine

/-- The order of a Blaschke product at every point, poles included. -/
theorem meromorphicOrderAt_blaschke {S : ℂ → ℕ} (h : BlaschkeSet S) (z : ℂ) :
    MeromorphicAt (blaschke S) z ∧
      meromorphicOrderAt (blaschke S) z = ((S z : ℤ) - (S (conj z) : ℤ) : ℤ) := by
  by_cases hz : S (conj z) = 0
  · have h1 : ∀ l, S l ≠ 0 → z ≠ conj l := by rintro l hl rfl; simp at hz; exact hl hz
    have h2 : AnalyticAt ℂ (blaschke S) z :=
      (differentiableOn_blaschke h).analyticAt (h.isOpen_compl.mem_nhds h1)
    refine ⟨h2.meromorphicAt, ?_⟩
    rw [h2.meromorphicOrderAt_eq, analyticOrderAt_blaschke h h1, hz]; simp
  · set l := conj z
    set T : ℂ → ℕ := fun w => if w = l then 0 else S w
    have hT : BlaschkeSet T := h.mono fun w => by simp only [T]; split_ifs <;> simp
    have hzl : z = conj l := by simp [l]
    have hl0 := h.low l hz
    have hl : l ≠ 0 := h.ne_zero hz
    have hTz : ∀ w, T w ≠ 0 → z ≠ conj w := fun w hw e => hw (by simp [T, l, e])
    have hSz : S z = 0 := by
      by_contra h0
      have := h.low z h0
      simp only [l, conj_im] at hl0; linarith
    have h2 : AnalyticAt ℂ (blaschke T) z :=
      (differentiableOn_blaschke hT).analyticAt (hT.isOpen_compl.mem_nhds hTz)
    have hTl : T z = 0 := by simp only [T]; split_ifs <;> simp [hSz]
    set g : ℂ → ℂ := fun w => (conj l / l * (w - l)) ^ S l * blaschke T w
    have hg : AnalyticAt ℂ g z := by fun_prop
    have hg0 : g z ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (div_ne_zero ((map_ne_zero _).2 hl) hl)
        (sub_ne_zero.2 fun e => ?_))) (blaschke_ne_zero hT hTz hTl)
      rw [e] at hSz; exact hz hSz
    have h3 : ∀ᶠ w in 𝓝[≠] z, blaschke S w = (w - z) ^ (-(S l : ℤ)) • g w := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hT.isOpen_compl.mem_nhds hTz)]
        with w hw hw'
      have h4 : ∀ m, S m ≠ 0 → w ≠ conj m := fun m hm => by
        by_cases hml : m = l
        · rw [hml, ← hzl]; exact hw
        · exact hw' m (by simp only [T, hml, ite_false]; exact hm)
      rw [blaschke_split h l h4, zpow_neg, zpow_natCast, smul_eq_mul, blFactor, ← hzl]
      simp only [g]
      rw [← hzl, ← mul_assoc, ← inv_pow, ← mul_pow]
      congr 2; ring
    have h5 : MeromorphicAt (blaschke S) z := by
      have h6 : MeromorphicAt (fun w => (w - z) ^ (-(S l : ℤ)) • g w) z := by fun_prop
      exact h6.congr (h3.mono fun w hw => hw.symm)
    refine ⟨h5, ?_⟩
    rw [hSz, Nat.cast_zero, zero_sub]
    exact (meromorphicOrderAt_eq_int_iff h5).2 ⟨g, hg, hg0, h3⟩

namespace InnerData

variable {F : ℂ → ℂ} {L : ℝ} {S : ℂ → ℕ}

theorem mult_symm (h : InnerData F L S) : IsSymmetric S := fun z => by
  have := analyticOrderAt_neg_conj h.diff h.symm z
  rw [h.order, h.order] at this; exact_mod_cast this

/-- The quotient of the inner function and the Blaschke product is entire without zeros. -/
theorem exists_entire_quot (h : InnerData F L S) : ∃ k : ℂ → ℂ, Differentiable ℂ k ∧
    (∀ z, k z ≠ 0) ∧ ∀ z : ℂ, z.im ≤ 0 →
      k z * blaschke S z * F (-z) = cexp (-I * L * z) * F z := by
  have hB := h.blaschkeSet
  set N : ℂ → ℂ := fun z => cexp (-I * L * z) * F z * ((F (-z))⁻¹ * (blaschke S z)⁻¹)
  have dF' : Differentiable ℂ fun z => F (-z) := h.diff.comp (by fun_prop)
  have m1 : ∀ z, MeromorphicAt F z := fun z => (h.diff.analyticAt z).meromorphicAt
  have m2 : ∀ z, MeromorphicAt (fun z => F (-z)) z := fun z => (dF'.analyticAt z).meromorphicAt
  have m3 : ∀ z, MeromorphicAt (blaschke S) z := fun z => (meromorphicOrderAt_blaschke hB z).1
  have m4 : ∀ z, AnalyticAt ℂ (fun z => cexp (-I * L * z)) z := fun z => by fun_prop
  have hm : ∀ z, MeromorphicAt N z := fun z =>
    ((m4 z).meromorphicAt.mul (m1 z)).mul ((m2 z).inv.mul (m3 z).inv)
  have ho : ∀ z, meromorphicOrderAt N z = 0 := fun z => by
    have e1 : meromorphicOrderAt F z = ((S z : ℤ) : WithTop ℤ) := by
      rw [(h.diff.analyticAt z).meromorphicOrderAt_eq, h.order]; rfl
    have e2 : meromorphicOrderAt (fun z => F (-z)) z = ((S (conj z) : ℤ) : WithTop ℤ) := by
      rw [(dF'.analyticAt z).meromorphicOrderAt_eq, analyticOrderAt_comp_neg_eq, h.order]
      have := h.mult_symm (conj z)
      rw [conj_conj] at this
      rw [this]; rfl
    have e3 : meromorphicOrderAt (fun z => cexp (-I * L * z)) z = 0 := by
      rw [(m4 z).meromorphicOrderAt_eq, (m4 z).analyticOrderAt_eq_zero.2 (exp_ne_zero _)]; rfl
    have e4 : N = (fun z => cexp (-I * L * z)) * F * ((fun z => F (-z))⁻¹ * (blaschke S)⁻¹) := rfl
    rw [e4, meromorphicOrderAt_mul ((m4 z).meromorphicAt.mul (m1 z))
      ((m2 z).inv.mul (m3 z).inv), meromorphicOrderAt_mul (m4 z).meromorphicAt (m1 z),
      meromorphicOrderAt_mul (m2 z).inv (m3 z).inv, meromorphicOrderAt_inv, meromorphicOrderAt_inv,
      e1, e2, e3, (meromorphicOrderAt_blaschke hB z).2]
    norm_cast
    rw [Int.subNatNat_eq_coe]; omega
  obtain ⟨k, dk, hk0, hk⟩ := exists_entire_of_order_zero hm ho
  refine ⟨k, dk, hk0, fun z hz => ?_⟩
  have hz1 := hB.ne_conj hz
  have h1 : F (-z) ≠ 0 := h.ne _ (by simpa using hz)
  have cF := h.diff.continuous
  refine eq_of_eventuallyEq_punctured (f := fun z => k z * blaschke S z * F (-z))
    (g := fun z => cexp (-I * L * z) * F z) ?_ (by fun_prop) ?_
  · exact ((dk.continuous.continuousAt).mul
      (differentiableAt_blaschke hB hz1).continuousAt).mul (by fun_prop)
  · filter_upwards [hk z, nhdsWithin_le_nhds (hB.isOpen_compl.mem_nhds hz1),
      nhdsWithin_le_nhds ((dF'.continuous.continuousAt (x := z)).eventually_ne h1)] with w h2 h3 h4
    rw [h2]
    by_cases h5 : S w = 0
    · have := blaschke_ne_zero hB h3 h5
      simp only [N]; field_simp
    · have h6 : blaschke S w = 0 := by
        have h7 := (differentiableOn_blaschke hB).analyticAt (hB.isOpen_compl.mem_nhds h3)
        by_contra h8
        have h9 := h7.analyticOrderAt_eq_zero.2 h8
        rw [analyticOrderAt_blaschke hB h3] at h9
        exact h5 (by exact_mod_cast h9)
      rw [(h.apply_eq_zero_iff w).2 h5, h6]; simp

/-- The reflection `k(z) conj k(conj z) = 1`. -/
private theorem reflect (h : InnerData F L S) {k : ℂ → ℂ} (dk : Differentiable ℂ k)
    (hk : ∀ z : ℂ, z.im ≤ 0 → k z * blaschke S z * F (-z) = cexp (-I * L * z) * F z) (z : ℂ) :
    k z * conj (k (conj z)) = 1 := by
  have h1 : Differentiable ℂ fun z => k z * conj (k (conj z)) :=
    dk.mul fun z => by simpa [Function.comp_def] using (dk (conj z)).conj_conj
  refine congrFun (eq_of_eq_on_real h1 (differentiable_const 1) fun x => ?_) z
  have h2 := congrArg norm (hk x (by simp))
  rw [norm_mul, norm_mul, norm_blaschke_real h.blaschkeSet, h.norm_neg_real, norm_mul, norm_exp,
    show (-I * L * x : ℂ).re = 0 by simp, Real.exp_zero, mul_one] at h2
  have h3 := mul_right_cancel₀ (norm_ne_zero_iff.2 (h.ne x (by simp))) h2
  rw [conj_ofReal, mul_conj', h3]; simp

/-- The factorization `I = e^{-iaz} B`. -/
theorem exists_factor (h : InnerData F L S) : ∃ a : ℝ, 0 ≤ a ∧ ∀ z : ℂ, z.im ≤ 0 →
    F z = cexp (I * (L - a) * z) * blaschke S z * F (-z) := by
  obtain ⟨k, dk, hk0, hk⟩ := h.exists_entire_quot
  have hB := h.blaschkeSet
  -- `|k| ≤ 1` in the lower half-plane
  have h1 : ∀ z : ℂ, z.im ≤ 0 → blaschke S z ≠ 0 → ‖k z‖ ≤ 1 := fun z hz h0 => by
    have h2 : F (-z) ≠ 0 := h.ne _ (by simpa using hz)
    have h3 := h.norm_innerQuot_le_blaschke hz
    rw [innerQuot, ← hk z hz, mul_div_cancel_right₀ _ h2, norm_mul] at h3
    have h4 : 0 < ‖blaschke S z‖ := norm_pos_iff.2 h0
    exact le_of_mul_le_mul_right (by rwa [one_mul]) h4
  have hlow : ∀ z : ℂ, z.im < 0 → ‖k z‖ ≤ 1 := fun z hz => by
    have h2 := (differentiableOn_blaschke hB).analyticAt
      (hB.isOpen_compl.mem_nhds (hB.ne_conj hz.le))
    rcases h2.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
    · have := analyticOrderAt_eq_top.2 h3
      rw [analyticOrderAt_blaschke hB (hB.ne_conj hz.le)] at this
      simp at this
    · refine le_of_tendsto (dk.continuous.norm.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
      filter_upwards [h3, nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_im).mem_nhds hz)]
        with w hw hw' using h1 w (le_of_lt hw') hw
  obtain ⟨g, dg, hg⟩ := exists_entire_log dk hk0
  have hre : ∀ z, ‖k z‖ = Real.exp (g z).re := fun z => by rw [hg, norm_exp]
  obtain ⟨a, t, ha, hgl⟩ := linear_of_half_planes dg (fun z hz => by
      have h2 := hlow (conj z) (by simpa using hz)
      have h3 := congrArg norm (h.reflect dk hk z)
      rw [norm_mul, norm_conj, norm_one] at h3
      rw [← Real.one_le_exp_iff, ← hre]
      nlinarith [norm_nonneg (k z)])
    (fun z hz => by rw [← Real.exp_le_one_iff, ← hre]; exact hlow z hz)
  have h0 : k 0 = 1 := by
    have h2 := hk 0 (by simp)
    rw [blaschke_zero hB, neg_zero, mul_zero, exp_zero, mul_one] at h2
    exact mul_right_cancel₀ (h.ne 0 (by simp)) h2
  have hk1 : ∀ z, k z = cexp (-I * a * z) := fun z => by
    have h2 : cexp (I * t) = 1 := by rw [← h0, hg 0, hgl]; simp
    rw [hg, hgl, sub_eq_add_neg, exp_add, h2, one_mul]; congr 1; ring
  refine ⟨a, ha, fun z hz => ?_⟩
  have h2 := hk z hz
  rw [hk1] at h2
  have h3 : cexp (I * L * z) * cexp (-I * L * z) = 1 := by rw [← exp_add]; simp
  calc F z = cexp (I * L * z) * (cexp (-I * L * z) * F z) := by rw [← mul_assoc, h3, one_mul]
    _ = (cexp (I * L * z) * cexp (-I * a * z)) * blaschke S z * F (-z) := by rw [← h2]; ring
    _ = _ := by rw [← exp_add]; congr 3; ring

end InnerData

end HalfLine
