module

public import HalfLine.Defs
public import HalfLine.Solutions

/-!
# Potentials on the half-line

Extension of a potential by zero to the whole line, and the properties of `supportEnd`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℝ}

/-- A real function as a complex one. -/
abbrev cpx (V : ℝ → ℝ) (x : ℝ) : ℂ := V x

/-- The potential extended by zero to `(-∞,0]`. -/
def ext0 (q : ℝ → ℝ) : ℝ → ℝ := (Ioi 0).indicator q

theorem ext0_of_pos {x : ℝ} (hx : 0 < x) : ext0 q x = q x := indicator_of_mem hx q

theorem ext0_of_nonpos {x : ℝ} (hx : x ≤ 0) : ext0 q x = 0 :=
  indicator_of_notMem (by simpa using hx) q

theorem supportEnd_nonneg (q : ℝ → ℝ) : 0 ≤ supportEnd q :=
  Real.sInf_nonneg fun _ h => h.1

theorem supportEnd_le {R : ℝ} (h0 : 0 ≤ R)
    (h : ∀ᵐ x ∂volume.restrict (Ioi 0), R ≤ x → q x = 0) : supportEnd q ≤ R :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨h0, h⟩

theorem supportEnd_congr {p : ℝ → ℝ} (h : q =ᵐ[volume.restrict (Ioi 0)] p) :
    supportEnd q = supportEnd p := by
  unfold supportEnd
  congr 1; ext R
  refine and_congr_right fun _ => ⟨fun h' => ?_, fun h' => ?_⟩
  · filter_upwards [h, h'] with x h1 h2 h3 using h1 ▸ h2 h3
  · filter_upwards [h, h'] with x h1 h2 h3 using h1 ▸ h2 h3

theorem IsPotential.congr {p : ℝ → ℝ} (hq : IsPotential q)
    (h : q =ᵐ[volume.restrict (Ioi 0)] p) : IsPotential p := by
  refine ⟨hq.1.ae_eq h, ?_⟩
  obtain ⟨R, hR⟩ := hq.2
  exact ⟨R, by filter_upwards [h, hR] with x h1 h2 h3 using h1 ▸ h2 h3⟩

/-- A potential vanishes almost everywhere beyond the endpoint of its support. -/
theorem IsPotential.ae_eq_zero (hq : IsPotential q) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), supportEnd q < x → q x = 0 := by
  obtain ⟨R, hR⟩ := hq.2
  have hne : {R | 0 ≤ R ∧ ∀ᵐ x ∂volume.restrict (Ioi 0), R ≤ x → q x = 0}.Nonempty :=
    ⟨max R 0, le_max_right _ _, hR.mono fun x hx h => hx ((le_max_left _ _).trans h)⟩
  have h : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioi 0),
      supportEnd q + 1 / (n + 1 : ℝ) ≤ x → q x = 0 := by
    intro n
    obtain ⟨r, hr, hr'⟩ := exists_lt_of_csInf_lt hne
      (show supportEnd q < supportEnd q + 1 / (n + 1 : ℝ) by
        have : (0 : ℝ) < 1 / (n + 1) := by positivity
        linarith)
    exact hr.2.mono fun x hx h => hx (hr'.le.trans h)
  filter_upwards [ae_all_iff.2 h] with x hx hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  exact hx n (by linarith)

theorem ext0_ae_eq_zero (hq : IsPotential q) : ∀ᵐ x, supportEnd q < x → ext0 q x = 0 := by
  have h := (ae_restrict_iff' measurableSet_Ioi).1 hq.ae_eq_zero
  filter_upwards [h] with x hx hlt
  have h0 : 0 < x := (supportEnd_nonneg q).trans_lt hlt
  rw [ext0_of_pos h0]; exact hx h0 hlt

theorem memLp_ext0 (hq : IsPotential q) : MemLp (ext0 q) 2 volume := by
  unfold ext0
  rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]
  exact hq.1

theorem ext0_eq_indicator (hq : IsPotential q) :
    ext0 q =ᵐ[volume] (Icc 0 (supportEnd q)).indicator (ext0 q) := by
  filter_upwards [ext0_ae_eq_zero hq] with x hx
  by_cases h : x ∈ Icc 0 (supportEnd q)
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    rcases le_or_gt x 0 with h0 | h0
    · exact ext0_of_nonpos h0
    · exact hx (not_le.1 fun h1 => h ⟨h0.le, h1⟩)

theorem integrable_ext0 (hq : IsPotential q) : Integrable (ext0 q) := by
  refine Integrable.congr ?_ (ext0_eq_indicator hq).symm
  rw [integrable_indicator_iff measurableSet_Icc]
  exact ((memLp_ext0 hq).restrict _).integrable one_le_two

/-- All exponential moments of a potential are finite. -/
theorem em_ext0 (hq : IsPotential q) : EM (ext0 q) := by
  refine ⟨(integrable_ext0 hq).aestronglyMeasurable, fun b => ?_⟩
  have hm : Measurable fun x : ℝ => Real.exp (b * |x|) := by fun_prop
  refine ((integrable_ext0 hq).norm.mul_const (Real.exp (|b| * supportEnd q))).mono'
    ((integrable_ext0 hq).aestronglyMeasurable.norm.mul hm.aestronglyMeasurable) ?_
  filter_upwards [ext0_ae_eq_zero hq] with x hx
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases h : x ∈ Icc 0 (supportEnd q)
  · gcongr
    · exact le_abs_self b
    · rw [abs_of_nonneg h.1]; exact h.2
  · have : ext0 q x = 0 := by
      rcases le_or_gt x 0 with h0 | h0
      · exact ext0_of_nonpos h0
      · exact hx (not_le.1 fun h1 => h ⟨h0.le, h1⟩)
    simp [this]

theorem em_cpx (hq : IsPotential q) : EM (cpx (ext0 q)) := (em_ext0 hq).ofReal

theorem integral_ext0 (q : ℝ → ℝ) : ∫ x, ext0 q x = ∫ x in Ioi 0, q x :=
  integral_indicator measurableSet_Ioi

/-- The zero potential. -/
theorem isPotential_zero : IsPotential 0 := ⟨MemLp.zero, 0, Eventually.of_forall fun _ _ => rfl⟩

theorem supportEnd_zero : supportEnd 0 = 0 :=
  le_antisymm (supportEnd_le le_rfl (Eventually.of_forall fun _ _ => rfl)) (supportEnd_nonneg _)

/-- A solution on the half-line extends to a solution on the line, with the potential replaced by
the energy on the negative half-line. -/
theorem IsSolution.sol {E : ℂ} {f g : ℝ → ℂ} (hq : IsPotential q) (h : IsSolution q E f g) :
    Sol (fun x => if 0 < x then (q x : ℂ) else E) E
      (fun x => if 0 ≤ x then f x else f 0 + g 0 * x) (fun x => if 0 ≤ x then g x else g 0) := by
  obtain ⟨hf, hg, he⟩ := h
  have hgc : Continuous fun x => if 0 ≤ x then g x else g 0 := by
    have : (fun x => if 0 ≤ x then g x else g 0) = fun x => g (max x 0) := by
      ext x; split_ifs with h
      · rw [max_eq_left h]
      · rw [max_eq_right (not_le.1 h).le]
    rw [this]
    exact hg.comp_continuous (by fun_prop) fun x => le_max_right x 0
  have key : ∀ F G : ℝ → ℂ, LocallyIntegrable G → (∀ x, F x = F 0 + ∫ t in (0 : ℝ)..x, G t) →
      IsPrim F G := fun F G hG hF => ⟨hG, fun a b => by
    rw [hF a, hF b, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left hG.ii hG.ii]⟩
  have h1 : IsPrim (fun x => if 0 ≤ x then f x else f 0 + g 0 * x)
      (fun x => if 0 ≤ x then g x else g 0) := by
    refine key _ _ hgc.locallyIntegrable fun x => ?_
    rw [ite_eq_left le_rfl]
    split_ifs with h
    · rw [(he x h).1]; congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le h] at ht; simp [ht.1]
    · have : ∫ t in (0 : ℝ)..x, (if 0 ≤ t then g t else g 0) = ∫ t in (0 : ℝ)..x, g 0 := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_ge (not_le.1 h).le] at ht
        rcases ht.2.lt_or_eq with h0 | rfl
        · simp [not_le.2 h0]
        · simp
      rw [this, intervalIntegral.integral_const]; simp [mul_comm]
  refine ⟨h1, key _ _ ?_ fun x => ?_⟩
  · have hl : LocallyIntegrable fun x => ((Ioi 0).indicator (fun x => (q x : ℂ) - E)) x := by
      have e : (fun x => ((Ioi 0).indicator (fun x => (q x : ℂ) - E)) x) =
          fun x => cpx (ext0 q) x - (Ioi 0).indicator (fun _ => E) x := by
        ext x; by_cases h : x ∈ Ioi (0 : ℝ)
        · simp [ext0, cpx, h]
        · simp [ext0, cpx, h]
      rw [e]
      exact (em_cpx hq).integrable.locallyIntegrable.sub
        ((locallyIntegrable_const E).indicator measurableSet_Ioi)
    refine (hl.mul_continuous h1.continuous).congr (Eventually.of_forall fun x => ?_)
    by_cases h : 0 < x
    · simp [h, h.le]
    · simp [h]
  · rw [ite_eq_left le_rfl]
    split_ifs with h
    · rw [(he x h).2]; congr 1
      rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp [ht.1, ht.1.le]
    · rw [intervalIntegral.integral_of_ge (not_le.1 h).le,
        setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun t ht => by simp [not_lt.2 ht.2]]
      simp

/-- Conversely, solutions with the potential extended by zero restrict to solutions. -/
theorem Sol.isSolution {E : ℂ} {f g : ℝ → ℂ} (h : Sol (cpx (ext0 q)) E f g) :
    IsSolution q E f g := by
  refine ⟨h.fst.continuous.continuousOn, h.snd.continuous.continuousOn, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← h.fst.eq 0 x]; ring
  · have := h.snd.eq 0 x
    rw [intervalIntegral.integral_of_le hx] at this ⊢
    rw [setIntegral_congr_fun (g := fun t => ((ext0 q t : ℝ) - E) * f t) measurableSet_Ioc
      fun t ht => by simp [ext0_of_pos ht.1]]
    linear_combination this

/-- The potential used in `IsSolution.sol` is locally integrable. -/
theorem locallyIntegrable_glued (hq : IsPotential q) (E : ℂ) :
    LocallyIntegrable fun x => if 0 < x then (q x : ℂ) else E := by
  have : (fun x => if 0 < x then (q x : ℂ) else E) =
      fun x => cpx (ext0 q) x + (Iic 0).indicator (fun _ => E) x := by
    ext x; by_cases h : 0 < x
    · simp [ext0, h]
    · simp [ext0, h, not_lt.1 h]
  rw [this]
  exact (em_cpx hq).integrable.locallyIntegrable.add
    ((locallyIntegrable_const E).indicator measurableSet_Iic)

end HalfLine
