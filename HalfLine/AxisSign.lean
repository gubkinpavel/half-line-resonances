module

public import HalfLine.Pairing
public import HalfLine.SignParity

/-!
# The sign condition (A.1) and the derivative at the eigenvalues

If `F` is real on the imaginary axis, positive far away on it and has the simple zeros `iκ`, `κ ∈ K`, in the
upper half-plane, then the sign of `iF'(iκ)` is `(-1)^j`, where `j` is the number of points of `K` in
`[κ,∞)`. Hence condition (A.1) means that `iF'(iκ) = -N F(-iκ)` with `N > 0`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace HalfLine

variable {F : ℂ → ℂ} {K : Finset ℝ}

theorem hasDerivAt_axis (dF : Differentiable ℂ F) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F (t * I)) (I * deriv F (t * I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t * I : ℂ)) I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const I
  exact ((dF (t * I)).hasDerivAt.comp t h1).congr_deriv (mul_comm _ _)

/-- `iF'(it)` is real. -/
theorem ofReal_re_deriv (dF : Differentiable ℂ F) (hs : ∀ k, F (-conj k) = conj (F k)) (t : ℝ) :
    ((I * deriv F (t * I)).re : ℂ) = I * deriv F (t * I) := by
  have h1 := hasDerivAt_axis dF t
  have h2 : HasDerivAt (fun t : ℝ => conj (F (t * I))) (conj (I * deriv F (t * I))) t := h1.star
  refine conj_eq_iff_re.1 (h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)))
  have h3 := ofReal_re_axis hs s
  exact conj_eq_iff_re.2 h3

theorem order_eq_one (dF : Differentiable ℂ F) {z : ℂ} (h0 : F z = 0) (h1 : deriv F z ≠ 0) :
    analyticOrderAt F z = 1 := (dF.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 h1

theorem deriv_ne_of_order (dF : Differentiable ℂ F) {z : ℂ} (h0 : F z = 0)
    (h1 : analyticOrderAt F z ≤ 1) : deriv F z ≠ 0 := by
  have h2 := (dF.analyticAt z).analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero] at h2
  have h3 : analyticOrderAt (deriv F) z = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine (ENat.add_le_add_iff_right ENat.one_ne_top).1 ?_
    rw [h2, zero_add]; exact h1
  exact (dF.deriv.analyticAt z).analyticOrderAt_eq_zero.1 h3

/-- The sign of `iF'(iκ)`. -/
theorem deriv_sign (dF : Differentiable ℂ F) (hs : ∀ k, F (-conj k) = conj (F k))
    (hK : ∀ κ ∈ K, 0 < κ) (up : ∀ k : ℂ, 0 < k.im → F k = 0 → ∃ κ ∈ K, k = κ * I)
    (hz : ∀ κ ∈ K, F (κ * I) = 0 ∧ deriv F (κ * I) ≠ 0)
    (asym : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → 1 ≤ ‖k‖ → ‖F k - 1‖ ≤ C / ‖k‖) {κ : ℝ} (hκ : κ ∈ K) :
    (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (I * deriv F (κ * I)).re < 0 := by
  classical
  -- a point far away
  obtain ⟨C, hC⟩ := asym
  obtain ⟨m, hm⟩ := K.exists_le
  set Y := max (max 1 (|C| + 1)) (m + 1)
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans (le_max_left _ _)
  have hY2 : |C| + 1 ≤ Y := (le_max_right _ _).trans (le_max_left _ _)
  have hY3 : ∀ t ∈ K, t < Y := fun t ht => by
    have := hm t ht; have : m + 1 ≤ Y := le_max_right _ _; linarith
  have hY0 : 0 < Y := by linarith
  have hFY : 0 < (F (Y * I)).re := by
    have hn : ‖(Y * I : ℂ)‖ = Y := by simp [abs_of_pos hY0]
    have h1 := hC (Y * I) (by simpa using hY0.le) (by rw [hn]; exact hY1)
    rw [hn] at h1
    have h2 : C / Y < 1 := by rw [div_lt_one hY0]; linarith [le_abs_self C]
    have h3 := (abs_le.1 (abs_re_le_norm (F (Y * I) - 1))).1
    rw [sub_re, one_re] at h3
    linarith
  have hF0 : F ≠ 0 := fun h => by rw [h] at hFY; simp at hFY
  have hord : ∀ z, analyticOrderAt F z ≠ ⊤ := fun z h =>
    hF0 ((dF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq (g := 0)
      (fun _ _ => analyticAt_const) (z₀ := z) (analyticOrderAt_eq_top.1 h))
  set n := (K.filter (κ < ·)).card
  have hcard : (K.filter (κ ≤ ·)).card = n + 1 := by
    have : K.filter (κ ≤ ·) = insert κ (K.filter (κ < ·)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h2.eq_or_lt with h | h
        · exact .inl h.symm
        · exact .inr ⟨h1, h⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hκ, le_rfl⟩
        · exact ⟨h1, h2.le⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  have hκ0 := hK κ hκ
  -- the sign to the right of `κ`
  have hnear : ∀ᶠ y : ℝ in 𝓝[>] κ, ∀ t ∈ K, κ < t → y < t := by
    rw [Filter.eventually_all_finset]
    intro t _
    by_cases h : κ < t
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h' => absurd h' h
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] κ, 0 < (-1 : ℝ) ^ n * (F (y * I)).re := by
    filter_upwards [hnear, self_mem_nhdsWithin,
      (eventually_lt_nhds (hY3 κ hκ)).filter_mono nhdsWithin_le_nhds] with y h1 h2 h3
    have h2' : κ < y := h2
    have hy0 : F (y * I) ≠ 0 := fun h => by
      obtain ⟨t, ht, e⟩ := up (y * I) (by simpa using hκ0.trans h2') h
      have e' : y = t := by simpa using e
      have := h1 t ht (by rw [← e']; exact h2')
      linarith
    have hY' : F (Y * I) ≠ 0 := fun h => by rw [h] at hFY; simp at hFY
    have h4 := sign_axis dF hs hord K h3.le (fun t ht h => by
      obtain ⟨t', ht', e⟩ := up (t * I) (by simpa using (hκ0.trans h2').trans_le ht.1) h
      have e' : t = t' := by simpa using e
      rwa [e']) hy0 hY'
    have h5 : ∑ t ∈ K with t ∈ Ioo y Y, (analyticOrderAt F (t * I)).toNat = n := by
      have h6 : K.filter (· ∈ Ioo y Y) = K.filter (κ < ·) := by
        refine Finset.filter_congr fun t ht => ⟨fun h => h2'.trans h.1, fun h => ⟨h1 t ht h, hY3 t ht⟩⟩
      rw [h6, Finset.sum_congr rfl (g := fun _ => 1) fun t ht => ?_]
      · simp [n]
      · obtain ⟨g1, g2⟩ := hz t (Finset.mem_filter.1 ht).1
        rw [order_eq_one dF g1 g2]; rfl
    rw [h5, ← mul_assoc] at h4
    exact pos_of_mul_pos_left h4 hFY.le
  -- the derivative
  have hd : HasDerivAt (fun t : ℝ => (F (t * I)).re) (I * deriv F (κ * I)).re κ :=
    reCLM.hasFDerivAt.comp_hasDerivAt κ (hasDerivAt_axis dF κ)
  have hsl := (hd.tendsto_slope.mono_left (nhdsWithin_mono κ
    (fun y (hy : y ∈ Ioi κ) => (ne_of_gt hy : y ≠ κ)))).const_mul ((-1 : ℝ) ^ n)
  have hge : 0 ≤ (-1 : ℝ) ^ n * (I * deriv F (κ * I)).re := by
    refine ge_of_tendsto hsl ?_
    filter_upwards [hpos, self_mem_nhdsWithin] with y h1 h2
    have h2' : κ < y := h2
    rw [slope_def_field, (hz κ hκ).1, zero_re, sub_zero, ← mul_div_assoc]
    exact div_nonneg h1.le (by linarith)
  have hne : (I * deriv F (κ * I)).re ≠ 0 := fun h => by
    have h1 := ofReal_re_deriv dF hs κ
    rw [h, ofReal_zero] at h1
    exact (mul_ne_zero I_ne_zero (hz κ hκ).2) h1.symm
  have hgt := lt_of_le_of_ne hge (mul_ne_zero (pow_ne_zero _ (by norm_num)) hne).symm
  rw [hcard, pow_succ]
  linarith

/-- Condition (A.1) for the function `F` with the listed zeros. -/
theorem JData.sign (h : JData F K) {κ : ℝ} (hκ : κ ∈ K) :
    0 < (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (F (-(κ * I))).re := by
  have hd : ∀ κ ∈ K, deriv F (κ * I) ≠ 0 := fun κ hκ h0 => by
    obtain ⟨-, h1, N, hN, h2⟩ := h.eig κ hκ
    rw [h0, mul_zero] at h2
    exact mul_ne_zero (ofReal_ne_zero.2 hN.ne') h1 (neg_eq_zero.1 h2.symm)
  have h1 := deriv_sign h.diff h.symm h.pos h.zeros (fun κ hκ => ⟨(h.eig κ hκ).1, hd κ hκ⟩) h.asym hκ
  obtain ⟨-, -, N, hN, h2⟩ := h.eig κ hκ
  rw [h2, neg_re, re_ofReal_mul] at h1
  have h3 : 0 < N * ((-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (F (-(κ * I))).re) := by linarith
  exact pos_of_mul_pos_right h3 hN.le

/-- The conditions of Theorem A with eigenvalues give `JData`. -/
theorem jdata_of_sign (dF : Differentiable ℂ F) (hs : ∀ k, F (-conj k) = conj (F k))
    (hK : ∀ κ ∈ K, 0 < κ) (hz : ∀ z : ℂ, 0 < z.im → (F z = 0 ↔ ∃ κ ∈ K, z = κ * I))
    (ho : ∀ κ ∈ K, analyticOrderAt F (κ * I) = 1)
    (hsg : ∀ κ ∈ K, 0 < (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (F (-(κ * I))).re)
    (hr : ∀ x : ℝ, x ≠ 0 → F x ≠ 0) (h0 : analyticOrderAt F 0 ≤ 1)
    (asym : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → 1 ≤ ‖k‖ → ‖F k - 1‖ ≤ C / ‖k‖) : JData F K := by
  have hzK : ∀ κ ∈ K, F (κ * I) = 0 := fun κ hκ => (hz _ (by simpa using hK κ hκ)).2 ⟨κ, hκ, rfl⟩
  have hd : ∀ κ ∈ K, F (κ * I) = 0 ∧ deriv F (κ * I) ≠ 0 := fun κ hκ =>
    ⟨hzK κ hκ, deriv_ne_of_order dF (hzK κ hκ) (ho κ hκ).le⟩
  refine ⟨dF, hs, hK, fun k hk h => (hz k hk).1 h, fun κ hκ => ⟨hzK κ hκ, fun h => ?_, ?_⟩, hr,
    fun h => deriv_ne_of_order dF h h0, asym⟩
  · have := hsg κ hκ
    rw [h, zero_re, mul_zero] at this
    exact lt_irrefl _ this
  · have h1 := deriv_sign dF hs hK (fun k hk h => (hz k hk).1 h) hd asym hκ
    have h2 := hsg κ hκ
    set s := (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card
    set A := (I * deriv F (κ * I)).re
    set B := (F (-(κ * I))).re
    have hB : B ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact lt_irrefl _ h2
    refine ⟨-(s * A) / (s * B), div_pos (by linarith) h2, ?_⟩
    have e1 : (A : ℂ) = I * deriv F (κ * I) := ofReal_re_deriv dF hs κ
    have e2 : (B : ℂ) = F (-(κ * I)) := by
      have := ofReal_re_axis hs (-κ)
      simpa [B] using this
    rw [← e1, ← e2]
    have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
    push_cast
    field_simp

end HalfLine
