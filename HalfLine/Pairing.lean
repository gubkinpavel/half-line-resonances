module

public import HalfLine.Removable
public import HalfLine.Divide

/-!
# The pairing lemma

Let `F` have the analytic properties of a Jost function and let `h` be an entire function with
`h(-k̄) = conj h(k)`. If `h` and `E(k) = F(k) h(-k) - F(-k) h(k)` satisfy suitable bounds in the
upper half-plane, then `h = 0`. This gives the injectivity of the Marchenko operator and the
uniqueness of the potential. The proof integrates `E h / F` along the real line: the real part of
the integrand is nonnegative there, and by the sign condition the residues have nonpositive sum.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The analytic properties of a Jost function whose zeros in the upper half-plane are `iκ`,
`κ ∈ K`. -/
structure JData (F : ℂ → ℂ) (K : Finset ℝ) : Prop where
  diff : Differentiable ℂ F
  symm : ∀ k, F (-conj k) = conj (F k)
  pos : ∀ κ ∈ K, 0 < κ
  zeros : ∀ k : ℂ, 0 < k.im → F k = 0 → ∃ κ ∈ K, k = κ * I
  eig : ∀ κ ∈ K, F (κ * I) = 0 ∧ F (-(κ * I)) ≠ 0 ∧
    ∃ N : ℝ, 0 < N ∧ I * deriv F (κ * I) = -(N * F (-(κ * I)))
  real_ne : ∀ x : ℝ, x ≠ 0 → F x ≠ 0
  zero : F 0 = 0 → deriv F 0 ≠ 0
  asym : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → 1 ≤ ‖k‖ → ‖F k - 1‖ ≤ C / ‖k‖

/-- Entire functions that agree on `ℝ ∖ {0}` are equal. -/
theorem eq_of_eq_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hfg : ∀ u : ℝ, u ≠ 0 → f u = g u) : f = g := by
  refine (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq (z₀ := 0)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) ?_
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using hu
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu using hfg u hu

/-- A quotient of entire functions is entire if the zeros of the denominator cancel. -/
theorem exists_quotient {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg0 : ∀ z, analyticOrderAt g z ≠ ⊤) (h : ∀ z, analyticOrderAt g z ≤ analyticOrderAt f z) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ z, f z = g z * u z := by
  have hm : MeromorphicOn (f / g) univ := fun z _ =>
    (hf.analyticAt z).meromorphicAt.div (hg.analyticAt z).meromorphicAt
  set u := toMeromorphicNFOn (f / g) univ
  have hu : ∀ z, AnalyticAt ℂ u z := fun z => by
    have hn : MeromorphicNFAt u z := meromorphicNFOn_toMeromorphicNFOn _ _ (mem_univ z)
    refine hn.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hm (mem_univ z),
      meromorphicOrderAt_div (hf.analyticAt z).meromorphicAt (hg.analyticAt z).meromorphicAt,
      (hf.analyticAt z).meromorphicOrderAt_eq, (hg.analyticAt z).meromorphicOrderAt_eq]
    have h1 := h z
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hg0 z)
    rw [← hn] at h1 ⊢
    rcases eq_or_ne (analyticOrderAt f z) ⊤ with h2 | h2
    · rw [h2]; simp
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2
      rw [← hm] at h1 ⊢
      have h3 : n ≤ m := by exact_mod_cast h1
      simp only [ENat.map_natCast]
      norm_cast
      omega
  refine ⟨u, fun z => (hu z).differentiableAt, ?_⟩
  have hud : Differentiable ℂ u := fun z => (hu z).differentiableAt
  intro z
  have h1 : ∀ᶠ y in 𝓝[≠] z, f y = g y * u y := by
    have h2 := toMeromorphicNFOn_eqOn_codiscrete hm
    have h3 : ∀ᶠ y in 𝓝[≠] z, (f / g) y = u y := by
      have := mem_codiscreteWithin.1 h2 z (mem_univ z)
      exact Filter.mem_of_superset (disjoint_principal_right.1 this) fun y hy => by simpa using hy
    have h5 : ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
      (hg.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h6 =>
        hg0 z (analyticOrderAt_eq_top.2 h6)
    filter_upwards [h3, h5] with y h6 h7
    rw [← h6, Pi.div_apply]; field_simp
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf.continuous.tendsto z).mono_left nhdsWithin_le_nhds)
    (((hg.continuous.mul hud.continuous).tendsto z).mono_left nhdsWithin_le_nhds) h1

namespace JData

variable {F : ℂ → ℂ} {K : Finset ℝ}

theorem deriv_ne (hF : JData F K) {κ : ℝ} (hκ : κ ∈ K) : deriv F (κ * I) ≠ 0 := by
  obtain ⟨-, h1, N, hN, h2⟩ := hF.eig κ hκ
  intro h
  rw [h, mul_zero, zero_eq_neg, mul_eq_zero] at h2
  exact h2.elim (by exact_mod_cast hN.ne') h1

theorem ne_zero (hF : JData F K) {k : ℂ} (hk : 0 ≤ k.im) (hk0 : k ≠ 0)
    (hK : ∀ κ ∈ K, k ≠ κ * I) : F k ≠ 0 := by
  rcases hk.lt_or_eq with h | h
  · exact fun h0 => by
      obtain ⟨κ, hκ, e⟩ := hF.zeros k h h0
      exact hK κ hκ e
  · have : k = (k.re : ℂ) := by apply Complex.ext <;> simp [← h]
    rw [this]
    exact hF.real_ne _ fun h1 => hk0 (by rw [this, h1]; simp)

theorem order_ne_top (hF : JData F K) (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  intro h
  have h1 : EqOn F 0 univ := (hF.diff.differentiableOn.analyticOnNhd isOpen_univ)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
      (analyticOrderAt_eq_top.1 h)
  exact hF.real_ne 1 one_ne_zero (h1 (mem_univ _))

theorem norm_ge (hF : JData F K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → 1 / 2 ≤ ‖F k‖ := by
  obtain ⟨C, hC⟩ := hF.asym
  refine ⟨max 1 (2 * C), le_max_left _ _, fun k hk hR => ?_⟩
  have h1 : 1 ≤ ‖k‖ := (le_max_left _ _).trans hR
  have h2 := hC k hk h1
  have h3 : C / ‖k‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith [(le_max_right 1 (2 * C)).trans hR]
  have h4 := norm_sub_norm_le (1 : ℂ) (F k)
  rw [norm_one, norm_sub_rev] at h4
  linarith

theorem norm_neg_real (hF : JData F K) (u : ℝ) : ‖F (-u)‖ = ‖F u‖ := by
  have := hF.symm u
  rw [conj_ofReal] at this
  rw [this, RCLike.norm_conj]

/-- The residues of `E h / F` have nonpositive real part. -/
theorem residue_nonpos (hF : JData F K) {h : ℂ → ℂ} (hs : ∀ k, h (-conj k) = conj (h k)) {κ : ℝ}
    (hκ : κ ∈ K) : (2 * Real.pi * I * ((F (κ * I) * h (-(κ * I)) - F (-(κ * I)) * h (κ * I)) *
      h (κ * I) / deriv F (κ * I))).re ≤ 0 := by
  obtain ⟨h0, h1, N, hN, h2⟩ := hF.eig κ hκ
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : deriv F (κ * I) = I * N * F (-(κ * I)) := by
    linear_combination -I * h2 + deriv F (κ * I) * I_sq
  have e2 : h (κ * I) = ((h (κ * I)).re : ℂ) := by
    have := hs (κ * I)
    rw [show -conj (κ * I : ℂ) = κ * I by simp] at this
    exact (conj_eq_iff_re.1 this.symm).symm
  rw [h0, e1, e2]
  generalize (h (κ * I)).re = a
  generalize F (-(κ * I)) = B at h1 ⊢
  have : 2 * Real.pi * I * ((0 * h (-(κ * I)) - B * (a : ℂ)) * a /
      (I * N * B)) = ((-(2 * Real.pi * a ^ 2 / N) : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [this, ofReal_re]
  have := Real.pi_pos
  have : 0 ≤ 2 * Real.pi * a ^ 2 / N := by positivity
  linarith

/-- The case `E = 0` of the pairing lemma. -/
theorem eq_zero_of_even (hF : JData F K) {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hE : ∀ k, F k * h (-k) = F (-k) * h k) {R C : ℝ}
    (bh : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖h k‖ ≤ C / ‖k‖) : h = 0 := by
  have hFn : Differentiable ℂ fun k => F (-k) := hF.diff.comp differentiable_neg
  have hhn : Differentiable ℂ fun k => h (-k) := hh.comp differentiable_neg
  have hord : ∀ z, analyticOrderAt F z ≤ analyticOrderAt h z := by
    intro z
    by_cases h0 : F z = 0
    swap
    · rw [(hF.diff.analyticAt z).analyticOrderAt_eq_zero.2 h0]; exact bot_le
    have simple : deriv F z ≠ 0 → h z = 0 → analyticOrderAt F z ≤ analyticOrderAt h z := by
      intro h1 h2
      have h3 := (hF.diff.analyticAt z).analyticOrderAt_sub_eq_one_of_deriv_ne_zero h1
      simp only [h0, sub_zero] at h3
      rw [h3]
      exact Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 <| (hh.analyticAt z).analyticOrderAt_ne_zero.2 h2)
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · have h1 : F (-z) ≠ 0 := by
        intro h1
        obtain ⟨κ, hκ, e⟩ := hF.zeros (-z) (by simpa using hz) h1
        exact (hF.eig κ hκ).2.1 (by rw [← e, neg_neg]; exact h0)
      have h2 : analyticOrderAt (fun k => F k * h (-k)) z = analyticOrderAt (fun k => F (-k) * h k) z :=
        by rw [funext hE]
      have h3 := analyticOrderAt_mul (hF.diff.analyticAt z) (hhn.analyticAt z)
      have h4 := analyticOrderAt_mul (hFn.analyticAt z) (hh.analyticAt z)
      rw [(hFn.analyticAt z).analyticOrderAt_eq_zero.2 h1, zero_add] at h4
      rw [← h4]
      refine le_trans ?_ ((h3.symm.trans h2).le)
      exact le_self_add
    · have hz0 : z = 0 := by
        by_contra hne
        exact hF.ne_zero hz.ge hne (fun κ hκ e => by
          have := hF.pos κ hκ
          rw [e] at hz; simp at hz; linarith) h0
      subst hz0
      refine simple (hF.zero h0) ?_
      have d1 := ((hF.diff 0).hasDerivAt.fun_mul (hhn 0).hasDerivAt)
      have d2 := ((hFn 0).hasDerivAt.fun_mul (hh 0).hasDerivAt)
      rw [funext hE] at d1
      have e := d1.unique d2
      have e3 : deriv (fun k => F (-k)) 0 = -deriv F 0 := by
        have := deriv_comp_neg F (0 : ℂ); simpa using this
      simp only [neg_zero, h0, e3, zero_mul, add_zero] at e
      have : deriv F 0 * (2 * h 0) = 0 := by linear_combination e
      simpa [hF.zero h0] using this
    · obtain ⟨κ, hκ, rfl⟩ := hF.zeros z hz h0
      refine simple (hF.deriv_ne hκ) ?_
      have := hE (κ * I)
      rw [h0, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hF.eig κ hκ).2.1
  obtain ⟨u, hu, hFu⟩ := exists_quotient hh hF.diff hF.order_ne_top hord
  have hev : (fun k => u (-k)) = u := by
    refine eq_of_eq_real (hu.comp differentiable_neg) hu fun x hx => ?_
    have h1 := hF.real_ne x hx
    have h2 := hF.real_ne (-x) (neg_ne_zero.2 hx)
    push_cast at h2
    have h3 := hE x
    rw [hFu, hFu] at h3
    exact mul_left_cancel₀ (mul_ne_zero h1 h2) (by linear_combination h3)
  obtain ⟨R₀, hR₀, hlow⟩ := hF.norm_ge
  have hbd : ∀ k : ℂ, max R R₀ ≤ ‖k‖ → ‖u k‖ ≤ 2 * C / ‖k‖ := by
    have : ∀ k : ℂ, 0 ≤ k.im → max R R₀ ≤ ‖k‖ → ‖u k‖ ≤ 2 * C / ‖k‖ := by
      intro k hk hR
      have h1 := bh k hk ((le_max_left _ _).trans hR)
      have h2 := hlow k hk ((le_max_right _ _).trans hR)
      rw [hFu, norm_mul] at h1
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (u k))
      rw [mul_div_assoc]; linarith
    intro k hR
    rcases le_total 0 k.im with hk | hk
    · exact this k hk hR
    · have := this (-k) (by simpa using hk) (by simpa using hR)
      rwa [congrFun hev k, norm_neg] at this
  have hlim : Tendsto u (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℂ => 2 * C / ‖k‖) (cocompact ℂ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max R R₀)] with k hk
      using hbd k hk
  have hu0 : ∀ k, u k = 0 := fun k => hu.apply_eq_of_tendsto_cocompact k hlim
  ext k
  rw [hFu, hu0]; simp

/-- **The pairing lemma.** -/
theorem pairing (hF : JData F K) {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hs : ∀ k, h (-conj k) = conj (h k)) {R C : ℝ}
    (bh : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖h k‖ ≤ C / ‖k‖)
    (bN : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ →
      ‖(F k * h (-k) - F (-k) * h k) * h k‖ ≤ C / ‖k‖ ^ 2) : h = 0 := by
  have hFn : Differentiable ℂ fun k => F (-k) := hF.diff.comp differentiable_neg
  have hhn : Differentiable ℂ fun k => h (-k) := hh.comp differentiable_neg
  set E : ℂ → ℂ := fun k => F k * h (-k) - F (-k) * h k
  have hEd : Differentiable ℂ E := (hF.diff.mul hhn).sub (hFn.mul hh)
  have hE0 : E 0 = 0 := by simp [E]
  have hN : Differentiable ℂ fun k => E k * h k := hEd.mul hh
  have h0 : Tendsto (fun z => z * (E z * h z / F z)) (𝓝[≠] 0) (𝓝 0) := by
    by_cases hz : F 0 = 0
    · have h1 := (hF.diff 0).hasDerivAt.tendsto_slope
      have h2 := ((hN.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).div h1
        (hF.zero hz)
      rw [hE0, zero_mul, zero_div] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz'
      have : z ≠ 0 := hz'
      rw [Pi.div_apply, slope_def_field, hz, sub_zero, sub_zero]
      field_simp
    · have h1 : ContinuousAt (fun z => z * (E z * h z / F z)) 0 :=
        continuousAt_id.mul (hN.continuous.continuousAt.div hF.diff.continuous.continuousAt hz)
      have h2 := h1.tendsto
      rw [zero_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨R₀, hR₀, hlow⟩ := hF.norm_ge
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (bh ((max R 1 : ℝ) : ℂ) (by simp) (by
      rw [norm_real]; exact (le_max_left _ _).trans (le_abs_self _)))
    have h2 : 0 < ‖((max R 1 : ℝ) : ℂ)‖ := by
      rw [norm_real, Real.norm_eq_abs, abs_pos]
      exact (lt_of_lt_of_le one_pos (le_max_right R 1)).ne'
    by_contra h3
    exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h3) h2))
  have hb : ∀ k : ℂ, 0 ≤ k.im → max R R₀ ≤ ‖k‖ → ‖E k * h k / F k‖ ≤ 4 * C / (1 + ‖k‖ ^ 2) := by
    intro k hk hR
    have h1 := bN k hk ((le_max_left _ _).trans hR)
    have h2 := hlow k hk ((le_max_right _ _).trans hR)
    have h3 : 1 ≤ ‖k‖ := hR₀.trans ((le_max_right _ _).trans hR)
    rw [norm_div]
    calc _ ≤ C / ‖k‖ ^ 2 / (1 / 2) := by gcongr
      _ = 2 * C / ‖k‖ ^ 2 := by ring
      _ ≤ _ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hC (sub_nonneg.2 (one_le_pow₀ h3 : 1 ≤ ‖k‖ ^ 2))]
  obtain ⟨hi, hint⟩ := integral_quotient hN hF.diff hF.pos
    (fun k hk hk0 hK => hF.ne_zero hk hk0 hK) (fun κ hκ => ⟨(hF.eig κ hκ).1, hF.deriv_ne hκ⟩) h0 hb
  have hle : (∫ u : ℝ, E u * h u / F u).re ≤ 0 := by
    rw [hint, re_sum]
    exact Finset.sum_nonpos fun κ hκ => hF.residue_nonpos hs hκ
  have hform : ∀ u : ℝ, u ≠ 0 → E u * h u / F u =
      ((‖h u‖ ^ 2 : ℝ) : ℂ) - F (-u) / F u * h u ^ 2 := by
    intro u hu
    have h1 := hF.real_ne u hu
    have h2 := hs u
    rw [conj_ofReal] at h2
    simp only [E]
    rw [← normSq_eq_norm_sq, ← mul_conj, ← h2]
    field_simp
  have hnorm : ∀ u : ℝ, u ≠ 0 → ‖F (-u) / F u * h u ^ 2‖ = ‖h u‖ ^ 2 := fun u hu => by
    rw [norm_mul, norm_div, hF.norm_neg_real, div_self (norm_ne_zero_iff.2 (hF.real_ne u hu)),
      one_mul, norm_pow]
  have hae : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
  have hnn : 0 ≤ᵐ[volume] fun u : ℝ => (E u * h u / F u).re := hae.mono fun u hu => by
    have := re_le_norm (F (-u) / F u * h u ^ 2)
    rw [hnorm u hu] at this
    simp only [Pi.zero_apply]
    rw [hform u hu, sub_re, ofReal_re]; linarith
  have hre : ∫ u : ℝ, (E u * h u / F u).re = (∫ u : ℝ, E u * h u / F u).re := by
    have := integral_re hi
    simpa only [RCLike.re_eq_complex_re] using this
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi.re).1
    (le_antisymm (hre.le.trans hle) (integral_nonneg_of_ae hnn))
  have hN0 : ∀ᵐ u : ℝ, E u * h u = 0 := by
    filter_upwards [hz, hae] with u hu hu0
    have h1 := hF.real_ne u hu0
    have h2 : (F (-u) / F u * h u ^ 2).re = ‖F (-u) / F u * h u ^ 2‖ := by
      rw [hnorm u hu0]
      have h3 : (E u * h u / F u).re = 0 := hu
      rw [hform u hu0, sub_re, ofReal_re] at h3
      linarith
    have h3 : E u * h u / F u = 0 := by
      rw [hform u hu0, ← hnorm u hu0, ← h2, sub_eq_zero]
      exact (Complex.re_eq_norm.1 h2 |> fun h4 => by
        apply Complex.ext <;> simp [(Complex.nonneg_iff.1 h4).2.symm])
    exact (div_eq_zero_iff.1 h3).resolve_right h1
  have hN1 : (fun k => E k * h k) = 0 := by
    have : (fun u : ℝ => E u * h u) = 0 :=
      (Continuous.ae_eq_iff_eq volume (hN.continuous.comp continuous_ofReal) continuous_zero).1 hN0
    exact eq_of_eq_real hN (differentiable_const 0) fun u _ => congrFun this u
  -- one of the two factors vanishes
  have hEA := hEd.differentiableOn.analyticOnNhd isOpen_univ
  have hhA := hh.differentiableOn.analyticOnNhd isOpen_univ
  rcases hEA.eq_zero_or_eq_zero_of_mul_eq_zero hhA (fun z _ => congrFun hN1 z)
    isPreconnected_univ with h1 | h1
  · refine hF.eq_zero_of_even hh (fun k => ?_) bh
    exact sub_eq_zero.1 (h1 k (mem_univ k))
  · ext k; exact h1 k (mem_univ k)

end JData

end HalfLine
