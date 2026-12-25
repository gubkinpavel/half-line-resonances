module

public import HalfLine.JostInner

/-!
# Removing the zero of the Jost function at the origin

If `w(0) = 0`, then `F₁(z) = (z+i) w(z) / z`, formula (3.4) of the manuscript, is the Jost function of
another potential with the same support endpoint, and its resonances are those of `q` and one more
point `-i`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine

/-- The multiset `S` with one more copy of the point `l`. -/
def addPoint (S : ℂ → ℕ) (l z : ℂ) : ℕ := S z + if z = l then 1 else 0

section RemoveZero

variable {q : ℝ → ℝ} {S : ℂ → ℕ}

/-- The analytic part of formula (3.4). -/
theorem exists_flip_zero (hq : IsPotential q) (hE : NoEigenvalues q) (h0 : jostFunction q 0 = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z, z * F z = (z + I) * jostFunction q z) ∧
      (∀ z, F (-conj z) = conj (F z)) ∧ (∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) ∧
      ∀ z : ℂ, z.im < 0 → analyticOrderAt F z =
        analyticOrderAt (jostFunction q) z + if z = -I then 1 else 0 := by
  set w := jostFunction q
  have dw : Differentiable ℂ w := (jostFunction_spec_main q hq).1
  set d := dslope w 0
  have dd : Differentiable ℂ d := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]; exact dw.differentiableOn
  have hd : ∀ z, w z = z * d z := fun z => by
    have := sub_smul_dslope w 0 z
    rw [sub_zero, smul_eq_mul, show w 0 = 0 from h0, sub_zero] at this
    exact this.symm
  have hid : ∀ z, z * ((z + I) * d z) = (z + I) * w z := fun z => by rw [hd z]; ring
  have dF : Differentiable ℂ fun z => (z + I) * d z := by fun_prop
  have ho : ∀ z, analyticOrderAt w z = analyticOrderAt (fun z : ℂ => z) z + analyticOrderAt d z :=
    fun z => by
      rw [← analyticOrderAt_fun_mul (by fun_prop) (dd.analyticAt z)]
      exact congrArg (analyticOrderAt · z) (funext hd)
  have hid1 : ∀ a : ℂ, analyticOrderAt (fun z : ℂ => z - a) a = 1 := fun a => by
    rw [← Nat.cast_one, AnalyticAt.analyticOrderAt_eq_natCast (by fun_prop)]
    exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun k => by simp⟩
  have hd0 : d 0 ≠ 0 := fun h => by
    have h1 := ho 0
    have h2 := hid1 0
    simp only [sub_zero] at h2
    rw [h2] at h1
    have h3 := jost_order_zero_le hq
    rw [show jostFunction q = w from rfl, h1] at h3
    have h4 : analyticOrderAt d 0 ≠ 0 := (dd.analyticAt 0).analyticOrderAt_ne_zero.2 h
    have h5 : 1 ≤ analyticOrderAt d 0 := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h4)
    have h6 : (1 : ℕ∞) + 1 ≤ 1 := (by gcongr : (1 : ℕ∞) + 1 ≤ 1 + analyticOrderAt d 0).trans h3
    exact absurd h6 (by norm_num)
  refine ⟨fun z => (z + I) * d z, dF, hid, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : Continuous fun z : ℂ => (-conj z + I) * d (-conj z) := by
      have := dd.continuous; fun_prop
    have h2 : Continuous fun z : ℂ => conj ((z + I) * d z) := by
      have := dd.continuous; fun_prop
    refine eq_of_eventuallyEq_punctured (f := fun z => (-conj z + I) * d (-conj z))
      h1.continuousAt h2.continuousAt ?_
    have h3 : ∀ᶠ y : ℂ in 𝓝[≠] z, y ≠ 0 := by
      by_cases hz : z = 0
      · rw [hz]; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)
    filter_upwards [h3] with y hy
    have hy' : -conj y ≠ 0 := neg_ne_zero.2 ((map_ne_zero _).2 hy)
    have h4 : w (-conj y) = conj (w y) := jost_symm hq y
    refine mul_left_cancel₀ hy' ?_
    rw [hid, h4]
    have h5 := congrArg conj (hid y)
    simp only [map_mul, map_add, conj_I] at h5 ⊢
    linear_combination h5
  · have h1 : z + I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    refine mul_ne_zero h1 fun h2 => ?_
    by_cases hz0 : z = 0
    · rw [hz0] at h2; exact hd0 h2
    · have h3 : w z = 0 := by rw [hd, h2, mul_zero]
      rcases hz.lt_or_eq with h | h
      · exact (noEigenvalues_iff_main q hq).1 hE z h h3
      · have e : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h.symm]
        rw [e] at h3
        exact jost_ne_zero_real hq (fun h => hz0 (by rw [e, h, ofReal_zero])) h3
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [analyticOrderAt_fun_mul (by fun_prop) (dd.analyticAt z), ho z,
      AnalyticAt.analyticOrderAt_eq_zero (f := fun z : ℂ => z) (by fun_prop) |>.2 hz0, zero_add,
      add_comm]
    congr 1
    split_ifs with h
    · rw [h]; simpa using hid1 (-I)
    · exact AnalyticAt.analyticOrderAt_eq_zero (by fun_prop) |>.2
        fun h1 => h (eq_neg_of_add_eq_zero_left h1)

/-- The function (3.4) is a Jost function. -/
theorem exists_remove_zero (hq : IsPotential q) (hE : NoEigenvalues q)
    (h0 : jostFunction q 0 = 0) (hS : HasResonanceSet q S) :
    ∃ q₁ : ℝ → ℝ, IsPotential q₁ ∧ NoEigenvalues q₁ ∧ supportEnd q₁ = supportEnd q ∧
      jostFunction q₁ 0 ≠ 0 ∧ (∀ z, z * jostFunction q₁ z = (z + I) * jostFunction q z) ∧
      HasResonanceSet q₁ (addPoint S (-I)) ∧
      ∫ t in Set.Ioi 0, q₁ t = (∫ t in Set.Ioi 0, q t) + 2 := by
  have hℓ : 0 < supportEnd q := lt_of_le_of_ne (supportEnd_nonneg q) fun h => by
    rw [jost_eq_one_of_supportEnd hq h.symm] at h0; exact one_ne_zero h0
  have dw : Differentiable ℂ (jostFunction q) := (jostFunction_spec_main q hq).1
  obtain ⟨F, dF, hF, hFs, hF0, hFo⟩ := exists_flip_zero hq hE h0
  have hne : ∀ z : ℂ, 1 ≤ ‖z‖ → z ≠ 0 := fun z hz h => by rw [h, norm_zero] at hz; linarith
  have hpw := pw_mul_rational (F := jostFunction q) (F₁ := F) (R := fun z => (z + I) / z)
    (c := 1) (C := 0) (r := 1) (by positivity) (jost_pw hq) dw dF
    (fun z hz => by
      have := hne z hz
      rw [div_mul_eq_mul_div, eq_div_iff this, mul_comm]; exact hF z)
    (fun z hz => by
      have := hne z hz
      rw [zero_div, ofReal_one, mul_one, div_sub_one this, mul_div_cancel₀ _ this]; simp)
  obtain ⟨q₁, hq₁, hℓ₁, hE₁, hw₁⟩ := (jost_iff_main (supportEnd q) hℓ F).2 ⟨dF, hFs,
    fun z hz => hF0 z hz.le, fun x _ => hF0 x (by simp),
    by rw [(dF.analyticAt 0).analyticOrderAt_eq_zero.2 (hF0 0 (by simp))]; exact zero_le_one,
    _, hpw⟩
  have hint := (jost_type_main q₁ hq₁).2 (supportEnd q) _ hℓ.le (by rw [hw₁]; exact hpw)
  refine ⟨q₁, hq₁, hE₁, ?_, by rw [hw₁]; exact hF0 0 (by simp), by rw [hw₁]; exact hF,
    fun z => ?_, by rw [← hint]; ring⟩
  · -- the support endpoint does not become smaller
    refine le_antisymm hℓ₁ ?_
    have h1 := supportEnd_nonneg q₁
    have hback := pw_mul_rational (F := F) (F₁ := jostFunction q) (R := fun z => z / (z + I))
      (c := -1) (C := 2) (r := 2) (by positivity) (hw₁ ▸ jost_pw hq₁) dF dw
      (fun z hz => ?_) (fun z hz => ?_)
    · linarith [supportEnd_le_of_pw hq (by positivity) hback]
    all_goals
      have h3 : ‖z‖ - 1 ≤ ‖z + I‖ := by
        have := norm_sub_norm_le z (-I)
        rwa [norm_neg, norm_I, sub_neg_eq_add] at this
      have h4 : z + I ≠ 0 := norm_pos_iff.1 (by linarith)
    · rw [div_mul_eq_mul_div, eq_div_iff h4, mul_comm]; exact (hF z).symm
    · have h5 : z * (z / (z + I) - 1) - I * ((-1 : ℝ) : ℂ) = -1 / (z + I) := by
        push_cast; field_simp; ring_nf; simp
      rw [h5, norm_div, norm_neg, norm_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
  · rw [resonanceMult, hw₁, addPoint]
    by_cases hz : z.im < 0
    · rw [ite_eq_left hz, hFo z hz, resonance_order hS hz]
      split_ifs <;> norm_cast
    · have h : z ≠ -I := by rintro rfl; simp at hz
      rw [ite_eq_right hz, ite_eq_right h, by_contra fun h => hz (resonance_low hS z h)]; rfl

theorem blaschkeSet_resonances (hq : IsPotential q) (hE : NoEigenvalues q)
    (hS : HasResonanceSet q S) : BlaschkeSet S := by
  by_cases h0 : jostFunction q 0 = 0
  · obtain ⟨q₁, hq₁, hE₁, -, h1, -, hS₁, -⟩ := exists_remove_zero hq hE h0 hS
    exact (innerData_jost hq₁ hE₁ h1 hS₁).blaschkeSet.mono fun z => Nat.le_add_right _ _
  · exact (innerData_jost hq hE h0 hS).blaschkeSet

end RemoveZero

end HalfLine
