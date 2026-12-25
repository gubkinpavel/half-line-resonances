module

public import HalfLine.Jost

/-!
# Decay of the Jost solutions

Bounds for the Jost solution in the upper half-plane, the Wronskian of the Jost solutions for two
different spectral parameters, and a lemma on square integrable solutions.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℂ}

theorem norm_expIk_le {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖cexp (I * k * x)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  simp; positivity

theorem fP_eventually_bdd (hq : EM q) {k : ℂ} (hk : 0 ≤ k.im) :
    ∀ᶠ x in atTop, ‖fP q k x‖ ≤ ‖k‖ + 2 ∧ ‖fP' q k x‖ ≤ ‖k‖ + 2 := by
  have h1 := (tendsto_jostA hq k).norm.eventually_le_const
    (show ‖(1 : ℂ)‖ < ‖k‖ + 2 by rw [norm_one]; linarith [norm_nonneg k])
  have h2 := (tendsto_wr_aux hq k).norm.eventually_le_const
    (show ‖I * k‖ < ‖k‖ + 2 by simp)
  filter_upwards [h1, h2, eventually_ge_atTop 0] with x hx1 hx2 hx
  have := norm_expIk_le hk hx
  rw [fP, fP', norm_mul, norm_mul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) this).trans hx1,
    (mul_le_of_le_one_left (norm_nonneg _) this).trans hx2⟩

theorem frequently_norm_le_one {f : ℝ → ℂ} (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioi 0)) :
    ∃ᶠ x in atTop, ‖f x‖ ≤ 1 := by
  intro h
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi (max X 0)) := by
    refine (hf.mono_set (Ioi_subset_Ioi (le_max_right X 0))).mono' aestronglyMeasurable_const
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    have := not_le.1 (hX x ((le_max_left X 0).trans (mem_Ioi.1 hx).le))
    rw [norm_one]; nlinarith
  rw [integrableOn_const_iff (by simp)] at h1
  simp at h1

/-- The Wronskian of a square integrable solution and a bounded solution vanishes. -/
theorem wr_eq_zero_of_integrableOn {E : ℂ} {f f' g g' : ℝ → ℂ} (h : Sol q E f f')
    (hs : Sol q E g g') {C : ℝ} (hC : 0 < C)
    (hg : ∀ᶠ x in atTop, ‖g x‖ ≤ C ∧ ‖g' x‖ ≤ C)
    (hi : IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioi 0)) : wr f f' g g' 0 = 0 := by
  set c := wr f f' g g' 0
  set M := ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2
  by_contra hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hg.and (eventually_ge_atTop 0))
  have hX0 : 0 ≤ X := (hX X le_rfl).2
  replace hX := fun x hx => (hX x hx).1
  set ε := ‖c‖ / (4 * C)
  have hε : 0 < ε := by positivity
  have hfc := h.fst.continuous
  have hP := hs.fst.continuous
  have hP' := hs.snd.continuous
  have key : ∀ x, X ≤ x → ‖f x‖ ≤ 1 →
      ‖c‖ * (x - X) ≤ 2 * (C * (ε * (x - X) + M / ε)) + C + C * ‖f X‖ := by
    intro x hx hfx
    have e1 := (h.fst.mul hs.fst).eq X x
    have e2 : ∫ t in X..x, f' t * g t + f t * g' t =
        2 * (∫ t in X..x, f t * g' t) - c * (x - X) := by
      have : ∀ t, f' t * g t + f t * g' t = 2 * (f t * g' t) - c := fun t => by
        have := h.wr_const hs t 0
        rw [wr] at this
        linear_combination -this
      simp_rw [this]
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t =>
        2 * (f t * g' t)).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [mul_comm]
    have e3 : ‖∫ t in X..x, f t * g' t‖ ≤ C * (ε * (x - X) + M / ε) := by
      have b1 : ‖∫ t in X..x, f t * g' t‖ ≤ ∫ t in X..x, C * (ε + ‖f t‖ ^ 2 / ε) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hx
          (Eventually.of_forall fun t ht => ?_)
          ((by fun_prop : Continuous fun t => C * (ε + ‖f t‖ ^ 2 / ε)).intervalIntegrable _ _)
        rw [norm_mul, mul_comm]
        have h1 : ‖f t‖ ≤ ε + ‖f t‖ ^ 2 / ε := by
          have : ε + ‖f t‖ ^ 2 / ε - ‖f t‖ = ((ε - ‖f t‖ / 2) ^ 2 + 3 / 4 * ‖f t‖ ^ 2) / ε := by
            field_simp; ring
          have h2 : 0 ≤ ((ε - ‖f t‖ / 2) ^ 2 + 3 / 4 * ‖f t‖ ^ 2) / ε := by positivity
          linarith
        gcongr
        exact (hX t ht.1.le).2
      refine b1.trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const ((by fun_prop : Continuous fun t => ‖f t‖ ^ 2 / ε).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul]
      gcongr C * ?_
      have h2 : ∫ t in X..x, ‖f t‖ ^ 2 ≤ M := by
        rw [intervalIntegral.integral_of_le hx]
        exact setIntegral_mono_set hi (Eventually.of_forall fun t => by positivity)
          (Eventually.of_forall fun t ht => mem_Ioi.2 (hX0.trans_lt ht.1))
      have : (∫ t in X..x, ‖f t‖ ^ 2) / ε ≤ M / ε := by gcongr
      linarith
    have e4 : c * (x - X : ℝ) = 2 * (∫ t in X..x, f t * g' t) - f x * g x +
        f X * g X := by
      rw [e2] at e1; push_cast; linear_combination e1
    calc ‖c‖ * (x - X) = ‖c * (x - X : ℝ)‖ := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ ‖2 * (∫ t in X..x, f t * g' t)‖ + ‖f x * g x‖ + ‖f X * g X‖ := by
          rw [e4]; exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ _ := by
          rw [norm_mul, norm_mul, norm_mul, norm_ofNat]
          have h1 := (hX x hx).1
          have h2 := (hX X le_rfl).1
          have h3 : ‖f x‖ * ‖g x‖ ≤ 1 * C := by gcongr
          have h4 : ‖f X‖ * ‖g X‖ ≤ ‖f X‖ * C := by gcongr
          linarith
  have hfr := (frequently_norm_le_one hi).and_eventually
    (eventually_gt_atTop (max X (X + (2 * (C * (M / ε)) + C + C * ‖f X‖) / (‖c‖ / 2))))
  obtain ⟨x, hx1, hx2⟩ := hfr.exists
  have h1 := key x ((le_max_left _ _).trans hx2.le) hx1
  have h2 := (le_max_right _ _).trans_lt hx2
  have h3 : (2 * (C * (M / ε)) + C + C * ‖f X‖) / (‖c‖ / 2) < x - X := by linarith
  rw [div_lt_iff₀ (by positivity)] at h3
  have h4 : 2 * (C * (ε * (x - X))) = ‖c‖ / 2 * (x - X) := by simp only [ε]; field_simp; ring
  linarith

theorem exists_bound_Ici {f : ℝ → ℂ} (hf : Continuous f) {c : ℂ} (h : Tendsto f atTop (𝓝 c)) :
    ∃ C, ∀ x, 0 ≤ x → ‖f x‖ ≤ C := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h.norm.eventually_le_const (lt_add_one ‖c‖))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (‖c‖ + 1), fun x hx => ?_⟩
  rcases le_total x X with h | h
  · exact (hC x ⟨hx, h⟩).trans (le_max_left _ _)
  · exact (hX x h).trans (le_max_right _ _)

theorem fP_decay (hq : EM q) (k : ℂ) :
    ∃ C, ∀ x, 0 ≤ x → ‖fP q k x‖ ≤ C * Real.exp (-k.im * x) ∧
      ‖fP' q k x‖ ≤ C * Real.exp (-k.im * x) := by
  obtain ⟨C1, h1⟩ := exists_bound_Ici (continuous_jostA hq k) (tendsto_jostA hq k)
  obtain ⟨C2, h2⟩ := exists_bound_Ici (by
      have h1 := continuous_jostA hq k
      have h2 := (isPrim_jostJ hq k).continuous
      fun_prop) (tendsto_wr_aux hq k)
  have he : ∀ x : ℝ, ‖cexp (I * k * x)‖ = Real.exp (-k.im * x) := fun x => by
    rw [Complex.norm_exp]; simp
  refine ⟨max C1 C2, fun x hx => ?_⟩
  rw [fP, fP', norm_mul, norm_mul, he, mul_comm, mul_comm (Real.exp _)]
  exact ⟨by gcongr; exact (h1 x hx).trans (le_max_left _ _),
    by gcongr; exact (h2 x hx).trans (le_max_right _ _)⟩

theorem IsPrim.conj {F f : ℝ → ℂ} (h : IsPrim F f) :
    IsPrim (fun x => conj (F x)) (fun x => conj (f x)) := by
  refine ⟨h.loc.mono (continuous_conj.comp_aestronglyMeasurable h.loc.aestronglyMeasurable)
    (by simp), fun a b => ?_⟩
  rw [← map_sub, h.eq, intervalIntegral, intervalIntegral, map_sub, ← integral_conj,
    ← integral_conj]

theorem Sol.conj {V : ℝ → ℝ} {E : ℂ} {f f' : ℝ → ℂ} (h : Sol (cpx V) E f f') :
    Sol (cpx V) (conj E) (fun x => conj (f x)) (fun x => conj (f' x)) :=
  ⟨h.fst.conj, h.snd.conj.congr (Eventually.of_forall fun x => by simp)⟩

theorem norm_kap_le_exp {k : ℂ} (hk : 0 ≤ k.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖kap k s‖ ≤ 1 * Real.exp (1 * s) := by
  have h1 : ‖kap k s‖ ≤ 1 * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [uIoc_of_le hs] at hv
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : 0 ≤ k.im * v := mul_nonneg hk hv.1.le
    simp; linarith
  rw [sub_zero, abs_of_nonneg hs, one_mul] at h1
  rw [one_mul, one_mul]
  linarith [Real.add_one_le_exp s]

/-- A bound for `f₊`, uniform in the closed upper half-plane. -/
theorem fP_bdd (hq : EM q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℂ, 0 ≤ k.im → ∀ x : ℝ, 0 ≤ x →
    ‖fP q k x‖ ≤ M := by
  have hw : ∀ c x : ℝ, 0 ≤ x → 0 ≤ wtail q c x ∧ wtail q c x ≤ wtail q c 0 := fun c x hx =>
    ⟨tail_nonneg (fun y => by positivity) x,
      tail_anti (fun y => by positivity) (hq.mul_exp c) hx⟩
  refine ⟨1 + wtail q 1 0 * Real.exp (wtail q 0 0), by have := (hw 1 0 le_rfl).1; positivity,
    fun k hk x hx => ?_⟩
  have h1 := norm_jostA_sub_one_le hq (K := 1) (c := 1) (fun s hs => norm_kap_le_exp hk hs) x
  have h2 := norm_expIk_le hk hx
  have h3 : ‖jostA q k x - 1‖ ≤ wtail q 1 0 * Real.exp (wtail q 0 0) := by
    refine h1.trans ?_
    rw [one_mul, one_mul]
    have h4 : Real.exp (-1 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ 1 * wtail q 1 0 * Real.exp (wtail q 0 0) := by
          have := (hw 1 x hx).1
          have h5 := (hw 1 0 le_rfl).1
          exact mul_le_mul (mul_le_mul h4 (hw 1 x hx).2 this zero_le_one)
            (Real.exp_le_exp.2 (hw 0 x hx).2) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [one_mul]
  have h4 : ‖jostA q k x‖ ≤ 1 + ‖jostA q k x - 1‖ := by
    calc _ = ‖1 + (jostA q k x - 1)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by simp)
  rw [fP, norm_mul]
  calc _ ≤ 1 * ‖jostA q k x‖ := by gcongr
    _ ≤ _ := by linarith

theorem integrable_exp_Ioi {a : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (fun x : ℝ => C * Real.exp (-a * x)) (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 ha).const_mul C

/-- The Wronskian of `f₊(·,iκ)` and `f₊(·,k)` at the point `0`. -/
theorem wr_fP_eq (hq : EM q) {p k : ℂ} (hp : 0 < p.im) (hk : 0 < k.im) :
    wr (fP q p) (fP' q p) (fP q k) (fP' q k) 0 =
      (k ^ 2 - p ^ 2) * ∫ x in Ioi (0 : ℝ), fP q p x * fP q k x := by
  have h := (sol_fP hq p).lagrange (sol_fP hq k)
  obtain ⟨M, hM0, hM⟩ := fP_bdd hq
  obtain ⟨C, hC⟩ := fP_decay hq p
  obtain ⟨C', hC'⟩ := fP_decay hq k
  have c1 := (isPrim_fP hq p).continuous
  have c2 := (isPrim_fP hq k).continuous
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 le_rfl).1; simpa using this
  have hC0' : 0 ≤ C' := by
    have := (norm_nonneg _).trans (hC' 0 le_rfl).1; simpa using this
  have hint : IntegrableOn (fun x => (p ^ 2 - k ^ 2) * (fP q p x * fP q k x)) (Ioi 0) := by
    refine Integrable.const_mul ((integrable_exp_Ioi hp (C * M)).mono'
      (by fun_prop : Continuous fun x => fP q p x * fP q k x).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)) _
    have hx' : (0 : ℝ) ≤ x := (mem_Ioi.1 hx).le
    rw [norm_mul]
    calc _ ≤ C * Real.exp (-p.im * x) * M := by
          gcongr
          · exact (hC x hx').1
          · exact hM k hk.le x hx'
      _ = _ := by ring
  have hlim : Tendsto (wr (fP q p) (fP' q p) (fP q k) (fP' q k)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => 2 * C * C' * Real.exp (-(p.im + k.im) * x)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
        (show -(p.im + k.im) < 0 by linarith))).const_mul (2 * C * C')
      simpa using this
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop 0] with x hx
    have h1 := hC x hx; have h2 := hC' x hx
    have h3 : Real.exp (-(p.im + k.im) * x) = Real.exp (-p.im * x) * Real.exp (-k.im * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [wr, h3]
    calc _ ≤ ‖fP q p x‖ * ‖fP' q k x‖ + ‖fP' q p x‖ * ‖fP q k x‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ C * Real.exp (-p.im * x) * (C' * Real.exp (-k.im * x)) +
          C * Real.exp (-p.im * x) * (C' * Real.exp (-k.im * x)) := by
          gcongr
          exacts [h1.1, h2.2, h1.2, h2.1]
      _ = _ := by ring
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have h2 : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..id x, (p ^ 2 - k ^ 2) * (fP q p t * fP q k t))
      atTop (𝓝 (0 - wr (fP q p) (fP' q p) (fP q k) (fP' q k) 0)) := by
    refine (hlim.sub_const _).congr fun x => ?_
    exact h.eq 0 x
  have h3 := tendsto_nhds_unique h1 h2
  rw [integral_const_mul] at h3
  linear_combination h3

/-- The derivative in `k` of the Wronskian of `f₊(·,iκ)` and `f₊(·,k)`. -/
theorem hasDerivAt_wr_fP (hq : EM q) {p : ℂ} (hp : 0 < p.im) :
    HasDerivAt (fun k => wr (fP q p) (fP' q p) (fP q k) (fP' q k) 0)
      (2 * p * ∫ x in Ioi (0 : ℝ), fP q p x ^ 2) p := by
  obtain ⟨M, hM0, hM⟩ := fP_bdd hq
  obtain ⟨C, hC⟩ := fP_decay hq p
  have hopen : {k : ℂ | 0 < k.im} ∈ 𝓝 p := (isOpen_lt continuous_const continuous_im).mem_nhds hp
  have c1 := (isPrim_fP hq p).continuous
  have hcont : ContinuousAt (fun k => ∫ x in Ioi (0 : ℝ), fP q p x * fP q k x) p := by
    refine continuousAt_of_dominated (bound := fun x => C * M * Real.exp (-p.im * x)) ?_ ?_
      (integrable_exp_Ioi hp (C * M)) ?_
    · filter_upwards with k
      have c2 := (isPrim_fP hq k).continuous
      exact (by fun_prop : Continuous fun x => fP q p x * fP q k x).aestronglyMeasurable
    · filter_upwards [hopen] with k hk
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
      have hx' : (0 : ℝ) ≤ x := (mem_Ioi.1 hx).le
      rw [norm_mul]
      have hk' : (0 : ℝ) ≤ k.im := (show 0 < k.im from hk).le
      have h1 := (hC x hx').1
      calc _ ≤ C * Real.exp (-p.im * x) * M :=
            mul_le_mul h1 (hM k hk' x hx') (norm_nonneg _) ((norm_nonneg _).trans h1)
        _ = _ := by ring
    · refine Eventually.of_forall fun x => ?_
      have := (differentiable_jostA hq x).continuous
      have h2 : Continuous fun k => fP q p x * fP q k x := by unfold fP; fun_prop
      exact h2.continuousAt
  have h1 : ContinuousAt (fun k => (k + p) * ∫ x in Ioi (0 : ℝ), fP q p x * fP q k x) p :=
    (by fun_prop : Continuous fun k : ℂ => k + p).continuousAt.mul hcont
  have h2 : HasDerivAt (fun k => (k - p) * ((k + p) * ∫ x in Ioi (0 : ℝ), fP q p x * fP q k x))
      ((p + p) * ∫ x in Ioi (0 : ℝ), fP q p x * fP q p x) p := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have : k - p ≠ 0 := sub_ne_zero.2 hk
    rw [slope_def_field, sub_self, zero_mul, sub_zero, mul_div_cancel_left₀ _ this]
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hopen] with k hk
    rw [wr_fP_eq hq hp hk]; ring
  · simp only [sq]; ring

/-- Two solutions with zero Wronskian are proportional. -/
theorem Sol.eq_smul (hq : LocallyIntegrable q) {E : ℂ} {f f' g g' : ℝ → ℂ} (h : Sol q E f f')
    (hg : Sol q E g g') (hw : wr f f' g g' 0 = 0) (hg0 : ∃ x, g x ≠ 0) :
    ∃ c : ℂ, ∀ x, f x = c * g x := by
  obtain ⟨x₀, hx₀⟩ := hg0
  refine ⟨f x₀ / g x₀, fun x => ?_⟩
  refine sub_eq_zero.1 ((h.sub (hg.const_mul (f x₀ / g x₀))).eq_zero hq (x₀ := x₀) ?_ ?_ x)
  · field_simp; ring
  · have := h.wr_const hg x₀ 0
    rw [hw, wr] at this
    field_simp
    linear_combination -this

end HalfLine
