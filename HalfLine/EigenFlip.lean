module

public import HalfLine.JostInner
public import HalfLine.Flip
public import HalfLine.SignParity

/-!
# Removing the eigenvalues

For a potential `q` with the eigenvalues `-κ²`, `κ ∈ K`, the function `F_* = w ∏ (z+iκ)/(z-iκ)` from the
proof of Theorem A.1 is the Jost function of a potential without eigenvalues and with the same
support endpoint. Its resonances are those of `q` and the points `-iκ` (`exists_flip_eigen`). The
converse construction is `exists_unflip_eigen`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine

/-- The multiset `S` together with the points `-iκ`, `κ ∈ K`. -/
def addReflected (S : ℂ → ℕ) (K : Finset ℝ) (z : ℂ) : ℕ := S z + axisMult K (-1) z

variable {q : ℝ → ℝ} {S : ℂ → ℕ} {K : Finset ℝ} {m : ℕ}

/-! ### Multiplicities on the axis -/

theorem axisMult_eq_zero {s : ℝ} {z : ℂ} (h : ∀ κ ∈ K, z.im ≠ s * κ) : axisMult K s z = 0 := by
  refine ite_eq_right ?_
  rintro ⟨κ, hκ, rfl⟩
  exact h κ hκ (by simp)

theorem axisMult_up (hK : ∀ κ ∈ K, 0 < κ) {z : ℂ} (hz : z.im ≤ 0) : axisMult K 1 z = 0 :=
  axisMult_eq_zero fun κ hκ => by have := hK κ hκ; exact ne_of_lt (by linarith)

theorem axisMult_low (hK : ∀ κ ∈ K, 0 < κ) {z : ℂ} (hz : 0 ≤ z.im) : axisMult K (-1) z = 0 :=
  axisMult_eq_zero fun κ hκ => by have := hK κ hκ; exact ne_of_gt (by linarith)

theorem axisMult_symm (K : Finset ℝ) (s : ℝ) (z : ℂ) :
    axisMult K s (-conj z) = axisMult K s z := by
  have h : ∀ κ : ℝ, -conj (s * κ * I : ℂ) = s * κ * I := fun κ => by simp
  unfold axisMult
  congr 1
  refine propext (exists_congr fun κ => and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
  · rw [← h κ, ← h1]; simp
  · rw [h1, h κ]

theorem addReflected_low (hS : InLowerHalfPlane S) (hK : ∀ κ ∈ K, 0 < κ) :
    InLowerHalfPlane (addReflected S K) := fun z hz => by
  by_contra h
  have h1 : S z = 0 := by_contra fun h2 => h (hS z h2)
  exact hz (by rw [addReflected, h1, axisMult_low hK (not_lt.1 h)])

theorem addReflected_symm (hS : IsSymmetric S) : IsSymmetric (addReflected S K) := fun z => by
  rw [addReflected, addReflected, hS, axisMult_symm]

/-! ### The Poisson density -/

theorem poisson_addReflected (hK : ∀ κ ∈ K, 0 < κ) (x : ℝ) : poisson (addReflected S K) x =
    poisson S x + ∑ κ ∈ K, ENNReal.ofReal (κ / (x ^ 2 + κ ^ 2)) := by
  classical
  have h1 : ∀ z : ℂ, ((addReflected S K z : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) =
      (S z : ℝ≥0∞) * ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) +
        (axisMult K (-1) z : ℝ≥0∞) * ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) := fun z => by
    rw [addReflected, Nat.cast_add, add_mul]
  rw [poisson, tsum_congr h1, tsum_add]
  congr 1
  rw [tsum_eq_sum (s := K.image fun κ : ℝ => (((-1 : ℝ) : ℂ) * κ * I : ℂ)) fun z hz => ?_,
    Finset.sum_image (axis_injective (by norm_num)).injOn]
  · refine Finset.sum_congr rfl fun κ hκ => ?_
    have h2 : axisMult K (-1) (((-1 : ℝ) : ℂ) * κ * I) = 1 := ite_eq_left ⟨κ, hκ, rfl⟩
    have h3 : ‖(x : ℂ) - ((-1 : ℝ) : ℂ) * κ * I‖ ^ 2 = x ^ 2 + κ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
    have h4 : |(((-1 : ℝ) : ℂ) * κ * I).im| = κ := by simp [abs_of_pos (hK κ hκ)]
    rw [h2, h3, h4, Nat.cast_one, one_mul]
  · rw [axisMult, ite_eq_right, Nat.cast_zero, zero_mul]
    rintro ⟨κ, hκ, rfl⟩
    exact hz (Finset.mem_image_of_mem _ hκ)

theorem poisson_addReflected_lt_top (hK : ∀ κ ∈ K, 0 < κ) {x : ℝ} :
    poisson (addReflected S K) x < ⊤ ↔ poisson S x < ⊤ := by
  rw [poisson_addReflected hK, ENNReal.add_lt_top, and_iff_left]
  exact ENNReal.sum_lt_top.2 fun κ _ => ENNReal.ofReal_lt_top

/-- The function `Q` of Theorem A.1 is the function `Q` of Theorem 1.1 for `F_*`. -/
theorem phaseQ_addReflected (hK : ∀ κ ∈ K, 0 < κ) (m : ℕ) (ℓ : ℝ) {x : ℝ}
    (hx : poisson S x < ⊤) : phaseQ (addReflected S K) m ℓ x = phaseQEigen S K m ℓ x := by
  have h1 : ∀ κ ∈ K, 0 ≤ κ / (x ^ 2 + κ ^ 2) := fun κ hκ => by have := hK κ hκ; positivity
  rw [phaseQEigen, phaseQ, phaseQ, poisson_addReflected hK, ← ENNReal.ofReal_sum_of_nonneg h1,
    ENNReal.toReal_add hx.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Finset.sum_nonneg h1)]
  ring

theorem PhaseCondition.congr_ae {Q₁ Q₂ : ℝ → ℝ} {β : ℝ} (h : PhaseCondition Q₁ β)
    (e : Q₁ =ᵐ[volume] Q₂) : PhaseCondition Q₂ β := by
  refine ⟨h.1.ae_eq (e.mono fun x hx => by simp only [hx]), h.2.ae_eq
    (Eventually.of_forall fun x => ?_)⟩
  simp only [setIntegral_congr_ae measurableSet_Ioi (e.mono fun t ht _ => ht)]

/-! ### The analytic properties of a Jost function with eigenvalues -/

/-- The properties used in the proof of Theorem A.1. -/
theorem axisData_of_pw {F : ℂ → ℂ} {b L : ℝ} (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (hs : ∀ z, F (-conj z) = conj (F z)) (hK : ∀ κ ∈ K, 0 < κ)
    (hup : ∀ z : ℂ, 0 < z.im → (F z = 0 ↔ ∃ κ ∈ K, z = κ * I))
    (hsimple : ∀ κ ∈ K, analyticOrderAt F (κ * I) = 1)
    (hlow : ∀ z : ℂ, z.im < 0 → analyticOrderAt F z = S z) (hm : analyticOrderAt F 0 = m)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) : AxisData F S K m where
  diff := dF
  symm := hs
  low := hlow
  zero := hm
  pos := hK
  up z hz h0 := (hup z hz).1 h0
  simple := hsimple
  large := by
    obtain ⟨C, hC0, hC⟩ := norm_sub_one_le_of_pw hL h
    have hsum : 0 ≤ ∑ κ ∈ K, κ := Finset.sum_nonneg fun κ hκ => (hK κ hκ).le
    have hY : 0 < C + 1 + ∑ κ ∈ K, κ := by linarith
    refine ⟨C + 1 + ∑ κ ∈ K, κ, hY, fun κ hκ => ?_, ?_⟩
    · have := Finset.single_le_sum (f := fun κ : ℝ => κ) (fun κ hκ => (hK κ hκ).le) hκ
      linarith
    · set Y := C + 1 + ∑ κ ∈ K, κ
      have h1 := hC (Y * I)
      have h2 : ‖(Y * I : ℂ)‖ = Y := by simp [abs_of_pos hY]
      have h3 : (Y * I : ℂ).im = Y := by simp
      rw [h2, h3, max_eq_left (by linarith), mul_zero, Real.exp_zero, mul_one] at h1
      have h4 : ‖F (Y * I) - 1‖ < 1 := by
        by_contra h5
        rw [not_lt] at h5
        have : Y * 1 ≤ Y * ‖F (Y * I) - 1‖ := by gcongr
        simp only [Y] at this h1; linarith
      have h5 := (abs_le.1 (abs_re_le_norm (F (Y * I) - 1))).1
      rw [sub_re, one_re] at h5; linarith

/-- The multiset of the resonances exists. -/
theorem exists_resonanceSet (hq : IsPotential q) :
    HasResonanceSet q fun z => (resonanceMult q z).toNat := fun z => by
  refine (ENat.natCast_toNat ?_).symm
  rw [resonanceMult]
  split_ifs with hz
  · intro h
    have h1 : ∀ᶠ w in 𝓝 z, jostFunction q w = 0 := analyticOrderAt_eq_top.1 h
    have h2 := ((jostFunction_spec_main q hq).1.differentiableOn.analyticOnNhd
      isOpen_univ).eq_of_eventuallyEq (g := 0) (fun _ _ => analyticAt_const) (z₀ := z) h1
    exact jost_ne_zero_real hq one_ne_zero (congrFun h2 _)
  · simp

/-- The Jost function of a potential with the eigenvalues `K`. -/
theorem jost_eigen_props (hq : IsPotential q) (hK : ∀ κ ∈ K, 0 < κ) (hE : HasEigenvalues q K) :
    (∀ z : ℂ, 0 < z.im → (jostFunction q z = 0 ↔ ∃ κ ∈ K, z = κ * I)) ∧
    (∀ κ ∈ K, analyticOrderAt (jostFunction q) (κ * I) = 1) ∧
    ∀ κ ∈ K, 0 < (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (jostFunction q (-(κ * I))).re := by
  have hℓ : 0 < supportEnd q + 1 := by linarith [supportEnd_nonneg q]
  obtain ⟨-, -, h1, h2, h3, -⟩ := (jost_iff_eigen_main _ hℓ K hK (jostFunction q)).1
    ⟨q, hq, by linarith, hE, rfl⟩
  exact ⟨h1, h2, h3⟩

theorem axisData_jost (hq : IsPotential q) (hK : ∀ κ ∈ K, 0 < κ) (hE : HasEigenvalues q K)
    (hS : HasResonanceSet q S) (hm : analyticOrderAt (jostFunction q) 0 = m) :
    AxisData (jostFunction q) S K m := by
  obtain ⟨h1, h2, -⟩ := jost_eigen_props hq hK hE
  have := supportEnd_nonneg q
  exact axisData_of_pw (by positivity) (jostFunction_spec_main q hq).1 (jost_symm hq) hK h1 h2
    (fun z hz => resonance_order hS hz) hm (jost_pw hq)

/-- The potential with the Jost function `F_* = w ∏ (z+iκ)/(z-iκ)`. -/
theorem exists_flip_eigen (hq : IsPotential q) (hK : ∀ κ ∈ K, 0 < κ) (hE : HasEigenvalues q K)
    (hS : HasResonanceSet q S) : ∃ q₁ : ℝ → ℝ, IsPotential q₁ ∧ NoEigenvalues q₁ ∧
      supportEnd q₁ = supportEnd q ∧ HasResonanceSet q₁ (addReflected S K) ∧
      analyticOrderAt (jostFunction q₁) 0 = analyticOrderAt (jostFunction q) 0 ∧
      ∫ t in Set.Ioi 0, q₁ t = (∫ t in Set.Ioi 0, q t) + 4 * ∑ κ ∈ K, κ ∧
      ∀ z, jostFunction q₁ z * axisProd K 1 z = jostFunction q z * axisProd K (-1) z := by
  obtain ⟨hup, hsimple, -⟩ := jost_eigen_props hq hK hE
  have dw := (jostFunction_spec_main q hq).1
  have hℓ := supportEnd_nonneg q
  obtain ⟨G, dG, hG⟩ := exists_axis_flip (K := K) (s := 1) dw one_ne_zero fun κ hκ =>
    (hup _ (by simpa using hK κ hκ)).2 ⟨κ, hκ, by simp⟩
  have ho := flip_order one_ne_zero dw dG hG
  have hreal : ∀ z : ℂ, z.im = 0 → analyticOrderAt G z = analyticOrderAt (jostFunction q) z :=
    fun z hz => by simpa [axisMult_up hK hz.le, axisMult_low hK hz.ge] using ho z
  have hpw := flip_pw (by positivity) dw dG hG (jost_pw hq)
  have hne : ∀ z : ℂ, 0 < z.im → G z ≠ 0 := fun z hz => by
    refine (dG.analyticAt z).analyticOrderAt_eq_zero.1 ?_
    have h1 := ho z
    rw [axisMult_low hK hz.le, Nat.cast_zero, add_zero] at h1
    by_cases h2 : ∃ κ ∈ K, z = κ * I
    · have h3 : axisMult K 1 z = 1 := ite_eq_left (by simpa using h2)
      obtain ⟨κ, hκ, rfl⟩ := h2
      rw [h3, hsimple κ hκ, Nat.cast_one] at h1
      exact ENat.add_left_injective_of_ne_top ENat.one_ne_top (h1.trans (zero_add _).symm)
    · rw [(dw.analyticAt z).analyticOrderAt_eq_zero.2 fun h0 => h2 ((hup z hz).1 h0)] at h1
      exact (add_eq_zero.1 h1).1
  have hx0 : ∀ x : ℝ, x ≠ 0 → G x ≠ 0 := fun x hx => by
    refine (dG.analyticAt _).analyticOrderAt_eq_zero.1 ?_
    rw [hreal x (by simp)]
    exact (dw.analyticAt _).analyticOrderAt_eq_zero.2 (jost_ne_zero_real hq hx)
  obtain ⟨q₁, hq₁, -, hE₁, hw₁⟩ := (jost_iff_main (supportEnd q + 1) (by linarith) G).2 ⟨dG,
    flip_symm (jost_symm hq) dG.continuous hG, hne, hx0,
    by rw [hreal 0 (by simp)]; exact jost_order_zero_le hq, _,
    hpw.mono le_rfl (by positivity) (by linarith)⟩
  have hback := flip_pw (F := G) (G := jostFunction q) (K := K) (s := -1)
    (L := 2 * supportEnd q₁) (by have := supportEnd_nonneg q₁; positivity) dG dw
    (fun z => by rw [neg_neg]; exact (hG z).symm) (hw₁ ▸ jost_pw hq₁)
  have h1 := supportEnd_le_of_pw hq (by have := supportEnd_nonneg q₁; positivity) hback
  have h2 := supportEnd_le_of_pw hq₁ (L := 2 * supportEnd q) (by positivity)
    (by rw [hw₁]; exact hpw)
  have h3 := (jost_type_main q₁ hq₁).2 (supportEnd q) _ hℓ (by rw [hw₁]; exact hpw)
  refine ⟨q₁, hq₁, hE₁, by linarith, fun z => ?_, by rw [hw₁]; exact hreal 0 (by simp),
    by rw [← h3]; ring, by rw [hw₁]; exact hG⟩
  by_cases hz : z.im < 0
  · have h4 := ho z
    rw [axisMult_up hK hz.le, Nat.cast_zero, add_zero, resonance_order hS hz] at h4
    rw [resonanceMult, ite_eq_left hz, hw₁, h4, addReflected]; norm_cast
  · rw [resonanceMult, ite_eq_right hz, addReflected, axisMult_low hK (not_lt.1 hz),
      by_contra fun h => hz (resonance_low hS z h)]
    rfl

/-- The converse construction: `F_*` is divided by the product `∏ (z+iκ)/(z-iκ)`. The sign condition
(A.1) follows from the parity condition. -/
theorem exists_unflip_eigen {q₁ : ℝ → ℝ} (hq₁ : IsPotential q₁) (hE₁ : NoEigenvalues q₁)
    (hS : InLowerHalfPlane S) (hK : ∀ κ ∈ K, 0 < κ) (hR : HasResonanceSet q₁ (addReflected S K))
    (hm : analyticOrderAt (jostFunction q₁) 0 = m) (hp : ParityCondition S K m) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ HasResonanceSet q S ∧ HasEigenvalues q K ∧
      analyticOrderAt (jostFunction q) 0 = m := by
  have dw := (jostFunction_spec_main q₁ hq₁).1
  have hℓ := supportEnd_nonneg q₁
  have hw := (noEigenvalues_iff_main q₁ hq₁).1 hE₁
  obtain ⟨F, dF, hF⟩ := exists_axis_flip (K := K) (s := -1) dw (by norm_num) fun κ hκ => by
    have hz : (((-1 : ℝ) : ℂ) * κ * I).im < 0 := by simpa using hK κ hκ
    have h1 := resonance_order hR hz
    refine (dw.analyticAt _).analyticOrderAt_ne_zero.1 ?_
    rw [h1, addReflected, show axisMult K (-1) (((-1 : ℝ) : ℂ) * κ * I) = 1 from
      ite_eq_left ⟨κ, hκ, rfl⟩]
    simp
  have ho := flip_order (by norm_num) dw dF hF
  simp only [neg_neg] at ho
  have hpw := flip_pw (by positivity) dw dF hF (jost_pw hq₁)
  have hreal : ∀ z : ℂ, z.im = 0 → analyticOrderAt F z = analyticOrderAt (jostFunction q₁) z :=
    fun z hz => by simpa [axisMult_up hK hz.le, axisMult_low hK hz.ge] using ho z
  have hupo : ∀ z : ℂ, 0 < z.im → analyticOrderAt F z = axisMult K 1 z := fun z hz => by
    have h1 := ho z
    rwa [axisMult_low hK hz.le, Nat.cast_zero, add_zero,
      (dw.analyticAt z).analyticOrderAt_eq_zero.2 (hw z hz), zero_add] at h1
  have hsimple : ∀ κ ∈ K, analyticOrderAt F (κ * I) = 1 := fun κ hκ => by
    rw [hupo _ (by simpa using hK κ hκ), axisMult, ite_eq_left ⟨κ, hκ, by simp⟩, Nat.cast_one]
  have hup : ∀ z : ℂ, 0 < z.im → (F z = 0 ↔ ∃ κ ∈ K, z = κ * I) := fun z hz => by
    rw [← (dF.analyticAt z).analyticOrderAt_ne_zero, hupo z hz, axisMult]
    simp
  have hlow : ∀ z : ℂ, z.im < 0 → analyticOrderAt F z = S z := fun z hz => by
    have h1 := ho z
    rw [axisMult_up hK hz.le, Nat.cast_zero, add_zero, resonance_order hR hz, addReflected,
      Nat.cast_add] at h1
    exact ENat.add_left_injective_of_ne_top (by simp) h1
  have hs := flip_symm (jost_symm hq₁) dF.continuous hF
  have hm' : analyticOrderAt F 0 = m := by rw [hreal 0 (by simp), hm]
  have hA := axisData_of_pw (S := S) (by positivity) dF hs hK hup hsimple hlow hm' hpw
  obtain ⟨q, hq, -, hE, hwF⟩ := (jost_iff_eigen_main (supportEnd q₁ + 1) (by linarith) K hK F).2
    ⟨dF, hs, hup, hsimple, hA.sign_iff_parity.2 hp, fun x hx => by
      refine (dF.analyticAt _).analyticOrderAt_eq_zero.1 ?_
      rw [hreal x (by simp)]
      exact (dw.analyticAt _).analyticOrderAt_eq_zero.2 (jost_ne_zero_real hq₁ hx),
    by rw [hreal 0 (by simp)]; exact jost_order_zero_le hq₁, _,
    hpw.mono le_rfl (by positivity) (by linarith)⟩
  refine ⟨q, hq, fun z => ?_, hE, by rw [hwF]; exact hm'⟩
  rw [resonanceMult, hwF]
  split_ifs with hz
  · exact hlow z hz
  · rw [by_contra fun h => hz (hS z h)]; rfl

end HalfLine
