module

public import HalfLine.EntireZeros
public import HalfLine.PaleyWienerRational

/-!
# Moving zeros from `iκ` to `-iκ` and back

For a finite set `K` of positive numbers and `s = ±1` an entire function `F` with zeros at `isκ` is
multiplied by the rational function `∏ (z + isκ) / (z - isκ)`. This is an entire function, the
symmetry and (2.1) are preserved, and `b` changes by `2s ∑ κ`, formula (2.3) of the manuscript.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace HalfLine

/-- The product `∏ (z - isκ)`, `κ ∈ K`. -/
def axisProd (K : Finset ℝ) (s : ℝ) (z : ℂ) : ℂ := ∏ κ ∈ K, (z - s * κ * I)

/-- The multiplicity of `z` in the set `{isκ : κ ∈ K}`. -/
def axisMult (K : Finset ℝ) (s : ℝ) (z : ℂ) : ℕ := if ∃ κ ∈ K, z = s * κ * I then 1 else 0

variable {K : Finset ℝ} {s : ℝ}

theorem differentiable_axisProd (K : Finset ℝ) (s : ℝ) : Differentiable ℂ (axisProd K s) :=
  Differentiable.fun_finsetProd fun κ _ => by fun_prop

theorem axisProd_ne_zero_iff {z : ℂ} : axisProd K s z ≠ 0 ↔ ∀ κ ∈ K, z ≠ s * κ * I := by
  simp only [axisProd, Finset.prod_ne_zero_iff, sub_ne_zero]

theorem axis_injective (hs : s ≠ 0) : Function.Injective fun κ : ℝ => (s * κ * I : ℂ) := by
  intro a b h
  have h1 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have h2 := mul_left_cancel₀ h1 (mul_right_cancel₀ I_ne_zero h)
  exact_mod_cast h2

theorem analyticOrderAt_axisProd (K : Finset ℝ) (hs : s ≠ 0) (z : ℂ) :
    analyticOrderAt (axisProd K s) z = axisMult K s z := by
  unfold axisMult
  split_ifs with h
  · obtain ⟨κ, hκ, rfl⟩ := h
    rw [((differentiable_axisProd K s).analyticAt _).analyticOrderAt_eq_natCast]
    refine ⟨fun k => ∏ j ∈ K.erase κ, (k - s * j * I), ?_, ?_, Eventually.of_forall fun k => ?_⟩
    · exact (Differentiable.fun_finsetProd fun κ _ => by fun_prop).analyticAt _
    · exact Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h =>
        Finset.ne_of_mem_erase hj (axis_injective hs h).symm
    · rw [pow_one, smul_eq_mul, axisProd, Finset.mul_prod_erase K (fun j : ℝ => k - s * j * I) hκ]
  · refine ((differentiable_axisProd K s).analyticAt z).analyticOrderAt_eq_zero.2 ?_
    exact axisProd_ne_zero_iff.2 fun κ hκ e => h ⟨κ, hκ, e⟩

/-- Zeros at `isκ` are moved to `-isκ`. -/
theorem exists_axis_flip {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hs : s ≠ 0)
    (h0 : ∀ κ ∈ K, F (s * κ * I) = 0) : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ z, G z * axisProd K s z = F z * axisProd K (-s) z := by
  induction K using Finset.induction_on with
  | empty => exact ⟨F, hF, fun k => by simp [axisProd]⟩
  | insert κ K hκ ih =>
    obtain ⟨G, hG, h1⟩ := ih fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have h2 : G (s * κ * I) = 0 := by
      have h3 := h1 (s * κ * I)
      rw [h0 κ (Finset.mem_insert_self _ _), zero_mul] at h3
      refine (mul_eq_zero.1 h3).resolve_right (axisProd_ne_zero_iff.2 fun j hj h4 => ?_)
      exact hκ (axis_injective hs h4 ▸ hj)
    have hd : Differentiable ℂ (dslope G (s * κ * I)) := by
      rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
      exact hG.differentiableOn
    refine ⟨fun k => dslope G (s * κ * I) k * (k + s * κ * I), hd.mul (by fun_prop), fun k => ?_⟩
    have h3 : dslope G (s * κ * I) k * (k - s * κ * I) = G k := by
      have := sub_smul_dslope G (s * κ * I) k
      rw [h2, sub_zero, smul_eq_mul] at this
      rw [mul_comm]; exact this
    have h4 := h1 k
    simp only [axisProd] at h4 ⊢
    rw [Finset.prod_insert hκ, Finset.prod_insert hκ, ofReal_neg]
    rw [ofReal_neg] at h4
    linear_combination (k + s * κ * I) * (∏ j ∈ K, (k - s * j * I)) * h3 + (k + s * κ * I) * h4

/-- Cancellation of a product with finitely many zeros. -/
theorem eq_of_mul_axisProd {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, f z * axisProd K s z = g z * axisProd K s z) : f = g := by
  classical
  have hd : Dense (((K.image fun κ : ℝ => (s * κ * I : ℂ) : Finset ℂ) : Set ℂ)ᶜ) :=
    (Finset.countable_toSet _).dense_compl ℝ
  refine Continuous.ext_on hd hf hg fun k hk => ?_
  refine mul_right_cancel₀ (axisProd_ne_zero_iff.2 fun κ hκ e => hk ?_) (h k)
  simpa using ⟨κ, hκ, e.symm⟩

theorem axisProd_conj (K : Finset ℝ) (s : ℝ) (z : ℂ) :
    axisProd K s (-conj z) = (-1) ^ K.card * conj (axisProd K s z) := by
  simp only [axisProd, map_prod]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun κ _ => ?_
  simp only [map_sub, map_mul, conj_ofReal, conj_I]; ring

section Flipped

variable {F G : ℂ → ℂ}

/-- The symmetry is preserved. -/
theorem flip_symm (hF : ∀ z, F (-conj z) = conj (F z)) (hG : Continuous G)
    (h : ∀ z, G z * axisProd K s z = F z * axisProd K (-s) z) (z : ℂ) :
    G (-conj z) = conj (G z) := by
  have e : (fun z => conj (G (-conj z))) = G := by
    refine eq_of_mul_axisProd (K := K) (s := s) (by fun_prop) hG fun z => ?_
    have h1 := congrArg conj (h (-conj z))
    rw [axisProd_conj, axisProd_conj, hF] at h1
    simp only [map_mul, map_pow, map_neg, map_one, conj_conj] at h1
    have h4 : ((-1 : ℂ) ^ K.card) ≠ 0 := by simp
    rw [h z]
    exact mul_left_cancel₀ h4 (by linear_combination h1)
  have := congrFun e (-conj z)
  simp only [map_neg, conj_conj, neg_neg] at this
  exact this.symm

/-- The multiplicities of the zeros after moving. -/
theorem flip_order (hs : s ≠ 0) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ z, G z * axisProd K s z = F z * axisProd K (-s) z) (z : ℂ) :
    analyticOrderAt G z + axisMult K s z = analyticOrderAt F z + axisMult K (-s) z := by
  rw [← analyticOrderAt_axisProd K hs, ← analyticOrderAt_axisProd K (neg_ne_zero.2 hs),
    ← analyticOrderAt_mul (hG.analyticAt z) ((differentiable_axisProd K s).analyticAt z),
    ← analyticOrderAt_mul (hF.analyticAt z) ((differentiable_axisProd K _).analyticAt z)]
  exact congrArg (analyticOrderAt · z) (funext h)

/-- The rational function is `1 + 2is ∑κ / z + O(1/z²)`. -/
theorem flip_ratio (K : Finset ℝ) (s : ℝ) : ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ ∀ z : ℂ, r ≤ ‖z‖ →
    axisProd K s z ≠ 0 ∧ ‖z * (axisProd K (-s) z / axisProd K s z - 1) -
      I * ((2 * s * ∑ κ ∈ K, κ : ℝ) : ℂ)‖ ≤ C / ‖z‖ := by
  induction K using Finset.induction_on with
  | empty => exact ⟨0, 1, le_rfl, le_rfl, fun z _ => by simp [axisProd]⟩
  | insert κ K hκ ih =>
    obtain ⟨C, r, hC, hr, h⟩ := ih
    set c : ℝ := 2 * s * ∑ κ ∈ K, κ
    set d : ℝ := 2 * s * κ
    set A : ℝ := |s * κ|
    have hA : 0 ≤ A := abs_nonneg _
    refine ⟨3 * C + |c| * (2 * |d|) + |d| * (2 * A), max r (2 * A), by positivity,
      hr.trans (le_max_left _ _), fun z hz => ?_⟩
    have hzr := (le_max_left _ _).trans hz
    have hzA := (le_max_right _ _).trans hz
    have hz1 : 1 ≤ ‖z‖ := hr.trans hzr
    obtain ⟨h1, h2⟩ := h z hzr
    have hnA : ‖(s * κ * I : ℂ)‖ = A := by simp [A, abs_mul]
    have h3 : ‖z‖ / 2 ≤ ‖z - s * κ * I‖ := by
      have := norm_sub_norm_le z (s * κ * I); rw [hnA] at this; linarith
    have h4 : z - s * κ * I ≠ 0 := norm_pos_iff.1 (by linarith)
    set R := axisProd K (-s) z / axisProd K s z
    set ρ := (z + s * κ * I) / (z - s * κ * I)
    have e1 : axisProd (insert κ K) s z = (z - s * κ * I) * axisProd K s z :=
      Finset.prod_insert hκ
    have e2 : axisProd (insert κ K) (-s) z = (z + s * κ * I) * axisProd K (-s) z := by
      rw [axisProd, Finset.prod_insert hκ, ofReal_neg, axisProd, ofReal_neg]; ring
    have hρ : ρ - 1 = I * d / (z - s * κ * I) := by
      simp only [ρ, d]; rw [div_sub_one h4]; push_cast; ring
    have hρ1 : ‖ρ - 1‖ ≤ 2 * |d| / ‖z‖ := by
      rw [hρ, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
        div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [abs_nonneg d]
    have hρ2 : ‖z * (ρ - 1) - I * d‖ ≤ |d| * (2 * A) / ‖z‖ := by
      have : z * (ρ - 1) - I * d = I * d * (s * κ * I) / (z - s * κ * I) := by
        rw [hρ, eq_div_iff h4]
        linear_combination z * div_mul_cancel₀ (I * (d : ℂ)) h4
      rw [this, norm_div, norm_mul, hnA, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
        div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (abs_nonneg d) hA]
    have hρ3 : ‖ρ‖ ≤ 3 := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      have := norm_add_le z (s * κ * I); rw [hnA] at this; linarith
    rw [e1, e2]
    refine ⟨mul_ne_zero h4 h1, ?_⟩
    rw [mul_div_mul_comm, Finset.sum_insert hκ]
    have e3 : z * (ρ * R - 1) - I * ((2 * s * (κ + ∑ κ ∈ K, κ) : ℝ) : ℂ) =
        (z * (R - 1) - I * c) * ρ + I * c * (ρ - 1) + (z * (ρ - 1) - I * d) := by
      have : (2 * s * (κ + ∑ κ ∈ K, κ) : ℝ) = d + c := by simp only [c, d]; ring
      rw [this]; push_cast; ring
    rw [e3]
    calc _ ≤ C / ‖z‖ * 3 + |c| * (2 * |d| / ‖z‖) + |d| * (2 * A) / ‖z‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ ?_)) hρ2)
          · rw [norm_mul]; gcongr
          · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]; gcongr
      _ = _ := by ring

/-- (2.3) for the moved zeros. -/
theorem flip_pw {b L : ℝ} (hL : 0 ≤ L) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ z, G z * axisProd K s z = F z * axisProd K (-s) z)
    (hpw : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) :
    IsPaleyWiener (fun z => z * (G z - 1) - I * ((b + 2 * s * ∑ κ ∈ K, κ : ℝ) : ℂ)) 0 L := by
  obtain ⟨C, r, -, -, hr⟩ := flip_ratio K s
  refine pw_mul_rational (R := fun z => axisProd K (-s) z / axisProd K s z) hL hpw hF hG
    (fun z hz => ?_) fun z hz => (hr z hz).2
  rw [div_mul_eq_mul_div, eq_div_iff (hr z hz).1, h, mul_comm]

end Flipped

end HalfLine
