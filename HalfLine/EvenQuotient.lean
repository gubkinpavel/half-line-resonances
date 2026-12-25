module

public import HalfLine.Pairing

/-!
# The even quotient

If `h` is holomorphic near the closed upper half-plane, `F(x) h(-x) = F(-x) h(x)` on the real line,
`h` vanishes at the zeros of `F` in the upper half-plane and `h = O(1/|k|)`, then `h = 0`. Indeed,
`h/F` extends to an even entire function that tends to zero at infinity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- An even extension of a function that is holomorphic near the closed upper half-plane and even on
the real line is entire. -/
theorem exists_even_extension {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hG : DifferentiableOn ℂ G U)
    (hU0 : ∀ k : ℂ, 0 ≤ k.im → k ∈ U) (hev : ∀ x : ℝ, x ≠ 0 → G (-x) = G x) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ k : ℂ, (0 ≤ k.im → f k = G k) ∧ (k.im ≤ 0 → f k = G (-k)) := by
  classical
  have hev' : ∀ x : ℝ, G (-x) = G x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact hev x hx
  set f : ℂ → ℂ := fun k => if 0 ≤ k.im then G k else G (-k)
  have f1 : ∀ k : ℂ, 0 ≤ k.im → f k = G k := fun k hk => by simp [f, hk]
  have f2 : ∀ k : ℂ, k.im ≤ 0 → f k = G (-k) := fun k hk => by
    rcases hk.lt_or_eq with h | h
    · simp [f, h]
    · have e : k = (k.re : ℂ) := by apply Complex.ext <;> simp [h]
      rw [f1 k h.ge, e]; exact (hev' _).symm
  refine ⟨f, fun k => ?_, fun k => ⟨f1 k, f2 k⟩⟩
  have hGd : ∀ k : ℂ, 0 ≤ k.im → DifferentiableAt ℂ G k := fun k hk =>
    hG.differentiableAt (hU.mem_nhds (hU0 k hk))
  have hGn : ∀ k : ℂ, k.im ≤ 0 → DifferentiableAt ℂ (fun k => G (-k)) k := fun k hk =>
    (hGd (-k) (by simpa using hk)).comp k differentiable_neg.differentiableAt
  rcases lt_trichotomy k.im 0 with hk | hk | hk
  · refine (hGn k hk.le).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hk] with z hz
      using f2 z (le_of_lt hz)
  · -- at a real point the two functions coincide
    have e : k = (k.re : ℂ) := by apply Complex.ext <;> simp [hk]
    have hn : (-k) ∈ U := hU0 _ (by simp [hk])
    have a1 : AnalyticAt ℂ G k := hG.analyticAt (hU.mem_nhds (hU0 k hk.ge))
    have a2 : AnalyticAt ℂ (fun k => G (-k)) k := by
      have : DifferentiableOn ℂ (fun k => G (-k)) ((fun k => -k) ⁻¹' U) :=
        hG.comp differentiable_neg.differentiableOn fun _ h => h
      exact this.analyticAt ((hU.preimage continuous_neg).mem_nhds hn)
    have h1 : ∃ᶠ z in 𝓝[≠] k, G (-z) = G z := by
      have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] k.re) (𝓝[≠] k) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (continuous_ofReal.tendsto k.re).mono_left (nhdsWithin_le_nhds (s := {k.re}ᶜ))
          rwa [← e] at this
        · filter_upwards [self_mem_nhdsWithin] with x hx hx'
          exact hx (by simpa using congrArg re hx')
      exact ht.frequently (Eventually.of_forall hev').frequently
    have h2 : ∀ᶠ z in 𝓝 k, G (-z) = G z := (a2.frequently_eq_iff_eventually_eq a1).1 h1
    refine (hGd k hk.ge).congr_of_eventuallyEq ?_
    filter_upwards [h2] with z hz
    rcases le_total 0 z.im with h | h
    · exact f1 z h
    · exact (f2 z h).trans hz
  · refine (hGd k hk.le).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hk] with z hz
      using f1 z (le_of_lt hz)

/-- An entire function that is `O(1/|k|)` vanishes. -/
theorem eq_zero_of_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R C : ℝ}
    (hb : ∀ k : ℂ, R ≤ ‖k‖ → ‖f k‖ ≤ C / ‖k‖) (k : ℂ) : f k = 0 := by
  refine hf.apply_eq_of_tendsto_cocompact k ?_
  have h1 : Tendsto (fun k : ℂ => C / ‖k‖) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R] with k hk using hb k hk

namespace JData

variable {F : ℂ → ℂ} {K : Finset ℝ}

theorem ne_of_notMem (hF : JData F K) {k : ℂ} (hk : 0 ≤ k.im) (h : k ∉ poles K) : F k ≠ 0 :=
  hF.ne_zero hk (fun e => h (mem_poles.2 (.inl e))) fun κ hκ e =>
    h (mem_poles.2 (.inr ⟨κ, hκ, e.symm⟩))

theorem eventually_ne (hF : JData F K) (k : ℂ) : ∀ᶠ z in 𝓝[≠] k, F z ≠ 0 :=
  (hF.diff.analyticAt k).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h =>
    hF.order_ne_top k (analyticOrderAt_eq_top.2 h)

/-- `(z - c) N(z) / F(z) → N(c) / F'(c)` at a simple zero. -/
theorem tendsto_simple (hF : JData F K) {N : ℂ → ℂ} {c : ℂ} (hN : ContinuousAt N c) (h0 : F c = 0)
    (h1 : deriv F c ≠ 0) :
    Tendsto (fun z => (z - c) * (N z / F z)) (𝓝[≠] c) (𝓝 (N c / deriv F c)) := by
  have h2 := (hF.diff c).hasDerivAt.tendsto_slope
  refine ((hN.tendsto.mono_left nhdsWithin_le_nhds).div h2 h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hF.eventually_ne c] with z hz hz'
  have : z - c ≠ 0 := sub_ne_zero.2 hz
  rw [Pi.div_apply, slope_def_field, h0, sub_zero]
  field_simp

/-- `z N(z) / F(z) → 0` at zero, if `N(0) = 0` in the case `F(0) = 0`. -/
theorem tendsto_zero (hF : JData F K) {N : ℂ → ℂ} (hN : ContinuousAt N 0) (h : F 0 = 0 → N 0 = 0) :
    Tendsto (fun z => z * (N z / F z)) (𝓝[≠] 0) (𝓝 0) := by
  by_cases h0 : F 0 = 0
  · have := hF.tendsto_simple hN h0 (hF.zero h0)
    simpa [h h0] using this
  · have h1 : ContinuousAt (fun z => z * (N z / F z)) 0 :=
      continuousAt_id.mul (hN.div (hF.diff 0).continuousAt h0)
    have h2 := h1.tendsto
    rw [zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds

/-- The even quotient vanishes. -/
theorem eq_zero_of_even_local (hF : JData F K) {h : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ k : ℂ, -δ < k.im → DifferentiableAt ℂ h k)
    (hE : ∀ x : ℝ, F x * h (-x) = F (-x) * h x) (hK : ∀ κ ∈ K, h (κ * I) = 0) {R C : ℝ}
    (bh : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖h k‖ ≤ C / ‖k‖) {k : ℂ} (hk : 0 ≤ k.im)
    (hkK : k ∉ poles K) : h k = 0 := by
  have hh0 : ∀ k : ℂ, 0 ≤ k.im → DifferentiableAt ℂ h k := fun k hk => hh k (by linarith)
  -- `h(0) = 0` if `F(0) = 0`
  have h00 : F 0 = 0 → h 0 = 0 := fun h0 => by
    have d1 : HasDerivAt (fun x : ℝ => F x) (deriv F 0) 0 := by
      have := (hF.diff ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal
      simpa using this
    have d2 : HasDerivAt (fun x : ℝ => h x) (deriv h 0) 0 := by
      have := (hh0 ((0 : ℝ) : ℂ) (by simp)).hasDerivAt.comp_ofReal
      simpa using this
    have hneg : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' 0 →
        HasDerivAt (fun x : ℝ => f (-x)) (-f') 0 := fun {f f'} hf => by
      have := HasDerivAt.scomp (0 : ℝ) (h := fun x : ℝ => -x) (by simpa using hf)
        (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using this
    have d1' : HasDerivAt (fun x : ℝ => F (-x)) (-deriv F 0) 0 := by simpa using hneg d1
    have d2' : HasDerivAt (fun x : ℝ => h (-x)) (-deriv h 0) 0 := by simpa using hneg d2
    have e1 := d1.fun_mul d2'
    rw [funext hE] at e1
    have e := e1.unique (d1'.fun_mul d2)
    simp only [ofReal_zero, neg_zero, h0, zero_mul, add_zero] at e
    have : deriv F 0 * (2 * h 0) = 0 := by linear_combination e
    simpa [hF.zero h0] using this
  set U : Set ℂ := interior {z | z ∈ poles K ∨ DifferentiableAt ℂ (fun z => h z / F z) z}
  have hU0 : ∀ k : ℂ, 0 ≤ k.im → k ∈ U := by
    intro k hk
    have h1 : ∀ᶠ z in 𝓝 k, -δ < z.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
        simp only [mem_ofPred_eq]; linarith)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [h1, eventually_nhdsWithin_iff.1 (hF.eventually_ne k)] with z hz hz'
    by_cases e : z = k
    · subst e
      by_cases hm : z ∈ poles K
      · exact .inl hm
      · exact .inr ((hh z hz).div (hF.diff z) (hF.ne_of_notMem hk hm))
    · exact .inr ((hh z hz).div (hF.diff z) (hz' e))
  obtain ⟨G, hG, hGe⟩ := exists_removable (F := fun z => h z / F z) (U := U) isOpen_interior
    (poles K) (fun k hk hkZ => (interior_subset hk).resolve_left hkZ) (fun c hc => by
      rcases mem_poles.1 hc with rfl | ⟨κ, hκ, rfl⟩
      · simpa using hF.tendsto_zero (hh0 0 (by simp)).continuousAt h00
      · have := hF.tendsto_simple (hh0 (κ * I) (by simpa using (hF.pos κ hκ).le)).continuousAt
          (hF.eig κ hκ).1 (hF.deriv_ne hκ)
        rwa [hK κ hκ, zero_div] at this)
  have hreal : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∉ poles K := fun x hx hm => by
    rcases mem_poles.1 hm with h | ⟨κ, hκ, h⟩
    · exact hx (by exact_mod_cast h)
    · have := congrArg im h; simp at this; exact (hF.pos κ hκ).ne' this
  obtain ⟨f, hf, hfG⟩ := exists_even_extension isOpen_interior hG hU0 fun x hx => by
    have h1 := hF.real_ne x hx
    have h2 := hF.real_ne (-x) (neg_ne_zero.2 hx)
    have h3 := hreal (-x) (neg_ne_zero.2 hx)
    push_cast at h2 h3
    rw [hGe _ (hreal x hx), hGe _ h3, div_eq_div_iff h2 h1]
    linear_combination hE x
  obtain ⟨R₀, hR₀, hlow⟩ := hF.norm_ge
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ k : ℂ, R₁ ≤ ‖k‖ → k ∉ poles K := by
    obtain ⟨M, hM⟩ := (poles K).finite_toSet.isBounded.exists_norm_le
    exact ⟨M + 1, fun k hk hm => by linarith [hM k hm]⟩
  have hup : ∀ k : ℂ, 0 ≤ k.im → max (max R R₀) R₁ ≤ ‖k‖ → ‖G k‖ ≤ 2 * C / ‖k‖ := by
    intro k hk hR
    have h1 := bh k hk ((le_max_left _ _).trans ((le_max_left _ _).trans hR))
    have h2 := hlow k hk ((le_max_right _ _).trans ((le_max_left _ _).trans hR))
    rw [hGe k (hR₁ k ((le_max_right _ _).trans hR)), norm_div, div_le_iff₀ (by linarith)]
    have h3 : 0 ≤ C / ‖k‖ := (norm_nonneg _).trans h1
    calc _ ≤ C / ‖k‖ := h1
      _ ≤ 2 * (C / ‖k‖) * ‖F k‖ := by nlinarith
      _ = _ := by ring
  have hf0 := eq_zero_of_bound hf (R := max (max R R₀) R₁) (C := 2 * C) (fun k hR => by
    rcases le_total 0 k.im with hk | hk
    · rw [(hfG k).1 hk]; exact hup k hk hR
    · rw [(hfG k).2 hk]
      simpa using hup (-k) (by simpa using hk) (by simpa using hR)) k
  rw [(hfG k).1 hk, hGe k hkK, div_eq_zero_iff] at hf0
  exact hf0.resolve_right (hF.ne_of_notMem hk hkK)

end JData

end HalfLine
