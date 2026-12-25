module

public import HalfLine.MarchenkoInj

/-!
# Solvability of the Marchenko equation

The real solutions of the homogeneous equation vanish by the pairing identity, and every solution is
a combination of real ones. By the Fredholm alternative the operator `1 - T φ_x`, `x ≥ 0`, is
invertible.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {Y : ℝ} [hY : Fact (0 < Y)] {L : ℝ} {g : ℝ → ℂ} {K : Finset ℝ} {x : ℝ} {G : XY Y}

/-- The symmetry `z ↦ -z̄` of `KY Y`. -/
def refl (Y : ℝ) (z : KY Y) : KY Y := ⟨-conj (z : ℂ), by
  have h : Y * ‖(z : ℂ)‖ ^ 2 ≤ -(z : ℂ).im := z.2
  change Y * ‖-conj (z : ℂ)‖ ^ 2 ≤ -(-conj (z : ℂ)).im
  simpa using h⟩

omit hY in
theorem refl_refl (z : KY Y) : refl Y (refl Y z) = z := Subtype.ext (by simp [refl])

omit hY in
theorem ln_neg_arg (u : ℝ) : ln Y (-u) = -conj (ln Y u) := by
  apply Complex.ext <;> simp

theorem refl_pt (u : ℝ) : refl Y (pt Y u) = pt Y (-u) :=
  Subtype.ext (by
    change -conj (ln Y u)⁻¹ = (ln Y (-u))⁻¹
    rw [ln_neg_arg, map_inv₀, inv_neg])

/-- The function `conj G(-z̄)`. -/
def star' (G : XY Y) : XY Y :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => conj (G (refl Y z)), by
    refine continuous_conj.comp (G.continuous.comp ?_)
    exact Continuous.subtype_mk (by fun_prop) _⟩

theorem star'_apply (G : XY Y) (z : KY Y) : star' G z = conj (G (refl Y z)) := rfl

theorem star'_star' (G : XY Y) : star' (star' G) = G := by
  ext z; simp [star'_apply, refl_refl]

namespace Dat

variable (h : Dat Y L g) (hs : ∀ k, hat L g (-conj k) = -conj (hat L g k))
  (hF : JData (Fh L g) K)
include h

omit hY h in
include hs in
theorem mpl_symm (hFs : ∀ k, Fh L g (-conj k) = conj (Fh L g k)) (x u : ℝ) :
    mpl L g (ln Y (-u)) * cexp (2 * I * ln Y (-u) * x) =
      -conj (mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)) := by
  have e1 : hat L g (- -conj (ln Y u)) = -conj (hat L g (-ln Y u)) := by
    rw [← hs, map_neg]
  rw [ln_neg_arg, mpl, mpl, hFs, e1, map_mul, map_div₀, ← Complex.exp_conj]
  simp only [map_mul, conj_I, conj_ofReal, conj_ofNat]
  rw [show 2 * I * -conj (ln Y u) * (x : ℂ) = 2 * -I * conj (ln Y u) * x by ring,
    show (2 * Real.pi * I * -conj (ln Y u) * conj (Fh L g (ln Y u)) : ℂ) =
      2 * Real.pi * -I * conj (ln Y u) * conj (Fh L g (ln Y u)) by ring]
  ring

include hs in
theorem Tm_star (hFs : ∀ k, Fh L g (-conj k) = conj (Fh L g k)) (x : ℝ) (G : XY Y) :
    Tm (phi0 Y L g x) (star' G) = star' (Tm (phi0 Y L g x) G) := by
  ext z
  rw [star'_apply, h.Tm_phi0, h.Tm_phi0, ← integral_conj, ← integral_neg_eq_self]
  congr 1; ext u
  have e1 : ker (refl Y z) u = -conj (ker z (-u)) := by
    have e2 : ln Y u = -conj (ln Y (-u)) := by rw [← ln_neg_arg, neg_neg]
    simp only [ker, refl]
    rw [e2]
    simp only [map_mul, map_inv₀, map_add, map_one, neg_mul_neg]
    ring
  have e3 := mpl_symm (Y := Y) hs hFs x (-u)
  rw [neg_neg] at e3
  rw [e1, e3, star'_apply, refl_pt, neg_neg]
  simp only [map_mul, map_neg, conj_conj]
  ring

include hF

/-- A real solution of the homogeneous equation vanishes. -/
theorem eq_zero_of_real (hx : 0 ≤ x) (hG : Tm (phi0 Y L g x) G = G)
    (hs : ∀ k, hat L g (-conj k) = -conj (hat L g k)) (hGs : star' G = G) : G = 0 := by
  have h0 := hY.out
  set γ := ext Y L g x G
  -- the symmetry of `γ`
  have hγs : ∀ k : ℂ, γ (-conj k) = conj (γ k) := by
    intro k
    simp only [γ, ext, lineT]
    rw [← integral_conj, ← integral_neg_eq_self]
    congr 1; ext u
    have e1 : ln Y (-u) + -conj k = -conj (ln Y u + k) := by rw [ln_neg_arg, map_add]; ring
    have e2 : G (pt Y (-u)) = conj (G (pt Y u)) := by
      rw [← refl_pt]; conv_rhs => rw [← hGs]
      rw [star'_apply, conj_conj]
    rw [e1, dens, dens, mpl_symm hs hF.symm, e2]
    simp only [map_mul, map_inv₀, inv_neg]
    ring
  set H : ℂ → ℂ := fun k => cexp (I * k * x) * γ k
  have hHd : ∀ k : ℂ, -Y < k.im → DifferentiableAt ℂ H k := fun k hk => by
    have : DifferentiableAt ℂ γ k := h.differentiableAt_ext hk
    fun_prop
  obtain ⟨i1, i2⟩ := h.pairing_identity hF hx hG
  -- the residues
  have hres : ∀ κ ∈ K, ∃ N a : ℝ, 0 < N ∧ H (κ * I) = a ∧
      2 * Real.pi * I * (Fh L g (-(κ * I)) *
        (cexp (2 * I * (κ * I) * x) * γ (κ * I) ^ 2) / deriv (Fh L g) (κ * I)) =
        ((2 * Real.pi * a ^ 2 / N : ℝ) : ℂ) := fun κ hκ => by
    obtain ⟨-, h1, N, hN, h2⟩ := hF.eig κ hκ
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have e1 : deriv (Fh L g) (κ * I) = I * N * Fh L g (-(κ * I)) := by
      linear_combination -I * h2 + deriv (Fh L g) (κ * I) * I_sq
    have e2 : γ (κ * I) = ((γ (κ * I)).re : ℂ) := by
      have := hγs (κ * I)
      rw [show -conj (κ * I : ℂ) = κ * I by simp] at this
      exact (conj_eq_iff_re.1 this.symm).symm
    have e3 : cexp (I * (κ * I) * x) = (Real.exp (-κ * x) : ℂ) := by
      push_cast; congr 1; linear_combination (κ * x : ℂ) * I_sq
    refine ⟨N, Real.exp (-κ * x) * (γ (κ * I)).re, hN, ?_, ?_⟩
    · simp only [H]; rw [e3]; push_cast; rw [← e2]
    · have e4 : cexp (2 * I * (κ * I) * x) = (Real.exp (-κ * x) : ℂ) ^ 2 := by
        rw [← e3, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      rw [e1, e4]
      push_cast
      rw [← e2]
      generalize Fh L g (-(κ * I)) = B at h1
      field_simp
  choose! N a hN ha hr using hres
  rw [Finset.sum_congr rfl hr] at i2
  -- the integrand on the real line
  have hreal : ∀ k : ℝ, γ (-k) = conj (γ k) := fun k => by have := hγs k; rwa [conj_ofReal] at this
  set q : ℝ → ℂ := fun k => Fh L g (-k) * (cexp (2 * I * k * x) * γ k ^ 2) / Fh L g k
  have hq : ∀ k : ℝ, k ≠ 0 → ‖q k‖ = ‖γ k‖ ^ 2 := fun k hk => by
    have e1 : ‖cexp (2 * I * k * x)‖ = 1 := by rw [Complex.norm_exp]; simp
    have h1 := hF.real_ne k hk
    simp only [q]
    rw [norm_div, norm_mul, norm_mul, e1, one_mul, hF.norm_neg_real, norm_pow,
      mul_div_assoc, mul_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h1)]
  have hsq : ∀ k : ℝ, γ k * γ (-k) = ((‖γ k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [hreal, mul_conj, normSq_eq_norm_sq]
  have hae : ∀ᵐ k : ℝ, k ≠ 0 := by simp [ae_iff, measure_singleton]
  have hnn : 0 ≤ᵐ[volume] fun k : ℝ => (γ k * γ (-k) - q k).re := hae.mono fun k hk => by
    have := re_le_norm (q k)
    rw [hq k hk] at this
    simp only [Pi.zero_apply]
    rw [hsq, sub_re, ofReal_re]; linarith
  have hre : ∫ k : ℝ, (γ k * γ (-k) - q k).re = (∫ k : ℝ, (γ k * γ (-k) - q k)).re := by
    have := integral_re i1
    simpa only [RCLike.re_eq_complex_re] using this
  have hterm : ∀ κ ∈ K, 0 ≤ 2 * Real.pi * a κ ^ 2 / N κ := fun κ hκ => by
    have := hN κ hκ; have := Real.pi_pos; positivity
  have hsum : (∫ k : ℝ, (γ k * γ (-k) - q k)).re = -∑ κ ∈ K, 2 * Real.pi * a κ ^ 2 / N κ := by
    have e : ∫ k : ℝ, (γ k * γ (-k) - q k) =
        ((-∑ κ ∈ K, 2 * Real.pi * a κ ^ 2 / N κ : ℝ) : ℂ) := by
      refine i2.trans ?_; push_cast; rfl
    rw [e, ofReal_re]
  have hS := Finset.sum_nonneg hterm
  have hI := integral_nonneg_of_ae hnn
  have hS0 : ∑ κ ∈ K, 2 * Real.pi * a κ ^ 2 / N κ = 0 := by linarith
  have hHK : ∀ κ ∈ K, H (κ * I) = 0 := fun κ hκ => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hS0 κ hκ
    have h2 := (hN κ hκ).ne'
    have h3 : a κ = 0 := by
      have := Real.pi_ne_zero
      simpa [h2, this] using h1
    rw [ha κ hκ, h3, ofReal_zero]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn i1.re).1 (by
    change ∫ k : ℝ, (γ k * γ (-k) - q k).re = 0
    linarith)
  -- `F(-k) h(k)² = F(k) h(k) h(-k)`
  have hHr : ∀ k : ℝ, H (-k) = conj (H k) := fun k => by
    simp only [H]; rw [hreal, map_mul, ← Complex.exp_conj]
    congr 2; simp
  have hprod : ∀ k : ℝ, Fh L g (-k) * H k ^ 2 = Fh L g k * (H k * H (-k)) := by
    have hc : ∀ {f : ℂ → ℂ}, (∀ k : ℂ, -Y < k.im → DifferentiableAt ℂ f k) →
        Continuous fun k : ℝ => f k := fun {f} hf => continuous_iff_continuousAt.2 fun k =>
      ((hf k (by simpa using h0)).continuousAt).comp (f := fun k : ℝ => (k : ℂ))
        continuous_ofReal.continuousAt
    have c1 := hc hHd
    have c2 : Continuous fun k : ℝ => H (-k) := by
      have := c1.comp continuous_neg
      simpa [Function.comp_def] using this
    have c3 : Continuous fun k : ℝ => Fh L g k := hF.diff.continuous.comp continuous_ofReal
    have c4 : Continuous fun k : ℝ => Fh L g (-k) :=
      hF.diff.continuous.comp continuous_ofReal.neg
    refine fun k => congrFun ((Continuous.ae_eq_iff_eq volume (c4.mul (c1.pow 2))
      (c3.mul (c1.mul c2))).1 ?_) k
    filter_upwards [hz, hae] with k hk hk0
    have h1 := hF.real_ne k hk0
    have h2 : (q k).re = ‖q k‖ := by
      have h3 : (γ k * γ (-k) - q k).re = 0 := hk
      rw [hsq, sub_re, ofReal_re] at h3
      rw [hq k hk0]; linarith
    have h3 : q k = γ k * γ (-k) := by
      rw [hsq, ← hq k hk0, ← h2]
      have h4 := (Complex.nonneg_iff.1 (Complex.re_eq_norm.1 h2)).2
      apply Complex.ext <;> simp [h4.symm]
    have h4 : Fh L g (-k) * (cexp (2 * I * k * x) * γ k ^ 2) = Fh L g k * (γ k * γ (-k)) := by
      rw [← h3]; simp only [q]; field_simp
    have e1 : cexp (I * k * x) ^ 2 = cexp (2 * I * k * x) := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have e2 : cexp (I * k * x) * cexp (I * -k * x) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [Pi.mul_apply, Pi.pow_apply, H]
    linear_combination h4 + Fh L g (-k) * γ k ^ 2 * e1 - Fh L g k * γ k * γ (-k) * e2
  have hE : ∀ k : ℝ, Fh L g k * H (-k) = Fh L g (-k) * H k := fun k => by
    by_cases hH : H k = 0
    · rw [hHr, hH]; simp
    · refine mul_left_cancel₀ hH ?_
      linear_combination -hprod k
  obtain ⟨C, hC0, hC⟩ := h.ext_bound hx G
  have hzero : ∀ k : ℂ, Y ≤ k.im → γ k = 0 := fun k hk => by
    have h1 := hF.eq_zero_of_even_local h0 hHd hE hHK (R := 1) (C := C) (fun k hk hk1 => by
      have h2 : ‖cexp (I * k * x)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_one_iff.2 ?_
        have : 0 ≤ k.im * x := mul_nonneg hk hx
        simp; linarith
      have h3 : ‖γ k‖ ≤ C / ‖k‖ := by
        rw [le_div_iff₀ (by linarith), mul_comm]; exact hC k hk
      simp only [H]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h3) (k := k) (by linarith) (fun hm => by
        rcases mem_poles.1 hm with rfl | ⟨κ, hκ, rfl⟩
        · simp at hk; linarith
        · have := h.lt_of_mem hF κ hκ; simp at hk; linarith)
    exact (mul_eq_zero.1 h1).resolve_left (Complex.exp_ne_zero _)
  rw [← hG]
  ext z
  rw [h.Tm_phi0]
  have : ∀ u, G (pt Y u) = 0 := fun u => by
    rw [← h.ext_ln hG u]; exact hzero _ (by simp)
  simp [this]

/-- The homogeneous Marchenko equation has only the zero solution. -/
theorem eq_zero_of_fixed (hs : ∀ k, hat L g (-conj k) = -conj (hat L g k)) (hx : 0 ≤ x)
    (hG : Tm (phi0 Y L g x) G = G) : G = 0 := by
  have hG' : Tm (phi0 Y L g x) (star' G) = star' G := by rw [h.Tm_star hs hF.symm, hG]
  have h1 : G + star' G = 0 := by
    refine h.eq_zero_of_real hF hx (by rw [map_add, hG, hG']) hs ?_
    ext z
    have := congrArg (fun G : XY Y => G z) (star'_star' G)
    simp only [star'_apply, add_apply, map_add] at this ⊢
    rw [this, add_comm]
  have h2 : I • (G - star' G) = 0 := by
    refine h.eq_zero_of_real hF hx (by rw [map_smul, map_sub, hG, hG']) hs ?_
    ext z
    have := congrArg (fun G : XY Y => G z) (star'_star' G)
    simp only [star'_apply, sub_apply, smul_apply, map_sub, smul_eq_mul, map_mul, conj_I] at this ⊢
    rw [this]; ring
  ext z
  have e1 := congrArg (fun G : XY Y => G z) h1
  have e2 := congrArg (fun G : XY Y => G z) h2
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply] at e1 e2 ⊢
  have e3 := (mul_eq_zero.1 e2).resolve_left I_ne_zero
  linear_combination (e1 + e3) / 2

theorem isUnit (hs : ∀ k, hat L g (-conj k) = -conj (hat L g k)) (hx : 0 ≤ x) :
    IsUnit (1 - (Tm (phi0 Y L g x) : XY Y →L[ℂ] XY Y)) :=
  isUnit_one_sub_Tm _ fun _ hG => h.eq_zero_of_fixed hF hs hx hG

end Dat

end HalfLine
