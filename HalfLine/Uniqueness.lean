module

public import HalfLine.JostData

/-!
# Uniqueness of the potential

The Jost function determines the potential: `jost_injective` of `Challenge.lean`. For two potentials
with the same Jost function the pairing lemma is applied to the difference of the Jost solutions at a
fixed point `x`; the function `E` is then the difference of the regular solutions, which are estimated
through the solutions `e^{-ikx}` continued from the negative half-line.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℝ}

/-- The potential reflected at the origin. -/
def rfl0 (q : ℝ → ℝ) (y : ℝ) : ℂ := cpx (ext0 q) (-y)

theorem em_rfl0 (hq : IsPotential q) : EM (rfl0 q) := (em_cpx hq).neg_arg

theorem rfl0_eq_zero {y : ℝ} (hy : 0 ≤ y) : rfl0 q y = 0 := by
  simp [rfl0, cpx, ext0_of_nonpos (q := q) (by linarith : -y ≤ 0)]

/-- The solution that equals `e^{-ikx}` on the negative half-line. -/
def lsol (q : ℝ → ℝ) (k : ℂ) (x : ℝ) : ℂ := fP (rfl0 q) k (-x)

theorem sol_lsol (hq : IsPotential q) (k : ℂ) :
    Sol (cpx (ext0 q)) (k ^ 2) (lsol q k) (fun x => -fP' (rfl0 q) k (-x)) := by
  have h := (sol_fP (em_rfl0 hq) k).comp_neg
  exact ⟨h.fst, h.snd.congr (Eventually.of_forall fun x => by simp [rfl0, lsol])⟩

theorem lsol_zero (hq : IsPotential q) (k : ℂ) :
    lsol q k 0 = 1 ∧ fP' (rfl0 q) k 0 = I * k := by
  have h : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), rfl0 q y = 0 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy => rfl0_eq_zero (mem_Ioi.1 hy).le
  have h1 : jostA (rfl0 q) k 0 = 1 := by
    rw [jostA_eq (em_rfl0 hq), volt, integral_eq_zero_of_ae, add_zero]
    filter_upwards [h] with y hy; simp [hy]
  have h2 : jostJ (rfl0 q) k 0 = 0 := by
    rw [jostJ, tail, integral_eq_zero_of_ae]
    filter_upwards [h] with y hy; simp [hy]
  constructor
  · simp [lsol, fP, h1]
  · simp [fP', h1, h2]

theorem norm_lsol_sub_le (hq : IsPotential q) {k : ℂ} (hk : 1 ≤ ‖k‖) (x : ℝ) :
    ‖lsol q k x - cexp (-(I * k * x))‖ ≤
      ‖k‖⁻¹ * (nrm q * Real.exp (nrm q)) * Real.exp (|k.im| * x) := by
  have hp := em_rfl0 hq
  have hn : ∫ y, ‖rfl0 q y‖ = nrm q := integral_neg_eq_self (fun y => ‖cpx (ext0 q) y‖) volume
  have h1 := norm_jostA_sub_one_le hp (fun s hs => norm_kap_le_sig hk hs) (-x)
  have hw : ∀ c : ℝ, 0 ≤ c → wtail (rfl0 q) c (-x) ≤ nrm q := by
    intro c hc
    rw [← hn, wtail, tail]
    refine (setIntegral_mono_on (hp.mul_exp c).integrableOn hp.integrable.norm.integrableOn
      measurableSet_Ioi fun y _ => ?_).trans (setIntegral_le_integral hp.integrable.norm
        (Eventually.of_forall fun _ => norm_nonneg _))
    rcases le_total 0 y with h | h
    · simp [rfl0_eq_zero h]
    · exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hc h))
  have h0 := nrm_nonneg q
  have h3 : ‖k‖⁻¹ * wtail (rfl0 q) 0 (-x) ≤ nrm q :=
    (mul_le_of_le_one_left (wtail_nonneg _ _ _) (inv_le_one_of_one_le₀ hk)).trans (hw 0 le_rfl)
  have e1 : lsol q k x - cexp (-(I * k * x)) = cexp (-(I * k * x)) * (jostA (rfl0 q) k (-x) - 1) := by
    simp only [lsol, fP]; push_cast; ring_nf
  have e2 : ‖cexp (-(I * k * x))‖ = Real.exp (k.im * x) := by
    rw [Complex.norm_exp]; simp
  have e3 : k.im * x + sig k * x = |k.im| * x := by
    rw [← add_mul]; congr 1
    rcases le_total 0 k.im with h | h
    · rw [sig_of_im_nonneg h, abs_of_nonneg h, add_zero]
    · rw [sig, max_eq_right (by linarith), abs_of_nonpos h]; ring
  rw [e1, norm_mul, e2]
  calc _ ≤ Real.exp (k.im * x) * (‖k‖⁻¹ * Real.exp (-sig k * -x) * nrm q * Real.exp (nrm q)) := by
        have h4 := hw _ (sig_nonneg k)
        have h5 := wtail_nonneg (rfl0 q) (sig k) (-x)
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
        gcongr
    _ = ‖k‖⁻¹ * (nrm q * Real.exp (nrm q)) * (Real.exp (k.im * x) * Real.exp (sig k * x)) := by
        ring_nf
    _ = _ := by rw [← Real.exp_add, e3]

/-- `w(k) ψ(x,-k) - w(-k) ψ(x,k)` is a multiple of the regular solution. -/
theorem regular_eq_lsol (hq : IsPotential q) (k : ℂ) (x : ℝ) :
    jostFunction q k * psi q (-k) x - jostFunction q (-k) * psi q k x =
      lsol q k x - lsol q (-k) x := by
  have s1 : Sol (cpx (ext0 q)) (k ^ 2) (psi q (-k)) (psi' q (-k)) := by
    simpa using sol_psi hq (-k)
  have s2 : Sol (cpx (ext0 q)) (k ^ 2) (lsol q (-k)) (fun x => -fP' (rfl0 q) (-k) (-x)) := by
    simpa using sol_lsol hq (-k)
  have h := ((s1.const_mul (jostFunction q k)).sub ((sol_psi hq k).const_mul
    (jostFunction q (-k)))).sub ((sol_lsol hq k).sub s2)
  refine sub_eq_zero.1 (h.eq_zero (em_cpx hq).integrable.locallyIntegrable (x₀ := 0) ?_ ?_ x)
  · rw [psi_zero hq, psi_zero hq, (lsol_zero hq k).1, (lsol_zero hq (-k)).1]; ring
  · have hw := jost_wronskian hq k
    simp only [neg_zero]
    rw [(lsol_zero hq k).2, (lsol_zero hq (-k)).2]
    linear_combination hw

variable {q₁ q₂ : ℝ → ℝ}

theorem psi_eq_of_jost_eq (h₁ : IsPotential q₁) (h₂ : IsPotential q₂)
    (h : jostFunction q₁ = jostFunction q₂) {x : ℝ} (hx : 0 ≤ x) (k : ℂ) :
    psi q₁ k x = psi q₂ k x := by
  obtain ⟨K, -, hF⟩ := exists_jdata h₁
  set M₁ := nrm q₁ * Real.exp (nrm q₁)
  set M₂ := nrm q₂ * Real.exp (nrm q₂)
  have hM₁ : 0 ≤ M₁ := mul_nonneg (nrm_nonneg _) (Real.exp_pos _).le
  have hM₂ : 0 ≤ M₂ := mul_nonneg (nrm_nonneg _) (Real.exp_pos _).le
  set M := M₁ + M₂
  have hd : ∀ {q : ℝ → ℝ}, IsPotential q → Differentiable ℂ fun k => psi q k x := fun hq => by
    have := differentiable_jostA (em_cpx hq) x
    unfold psi fP; fun_prop
  have b1 : ∀ k : ℂ, 0 ≤ k.im → 1 ≤ ‖k‖ →
      ‖psi q₁ k x - psi q₂ k x‖ ≤ Real.exp (-k.im * x) * (M / ‖k‖) := by
    intro k hk h1
    have a1 := norm_a_sub_one_le h₁ h1 x
    have a2 := norm_a_sub_one_le h₂ h1 x
    rw [sig_of_im_nonneg hk, zero_mul, Real.exp_zero, mul_one] at a1 a2
    have e : psi q₁ k x - psi q₂ k x = cexp (I * k * x) *
        ((jostA (cpx (ext0 q₁)) k x - 1) - (jostA (cpx (ext0 q₂)) k x - 1)) := by
      simp only [psi, fP]; ring
    have e2 : ‖cexp (I * k * x)‖ = Real.exp (-k.im * x) := by rw [Complex.norm_exp]; simp
    rw [e, norm_mul, e2]
    gcongr
    calc _ ≤ ‖k‖⁻¹ * M₁ + ‖k‖⁻¹ * M₂ := (norm_sub_le _ _).trans (add_le_add a1 a2)
      _ = _ := by simp only [M]; field_simp
  have b2 : ∀ k : ℂ, 0 ≤ k.im → 1 ≤ ‖k‖ →
      ‖jostFunction q₁ k * (psi q₁ (-k) x - psi q₂ (-k) x) -
        jostFunction q₁ (-k) * (psi q₁ k x - psi q₂ k x)‖ ≤
          Real.exp (k.im * x) * (2 * M / ‖k‖) := by
    intro k hk h1
    have r1 := regular_eq_lsol h₁ k x
    have r2 := regular_eq_lsol h₂ k x
    rw [← h] at r2
    have e : jostFunction q₁ k * (psi q₁ (-k) x - psi q₂ (-k) x) -
        jostFunction q₁ (-k) * (psi q₁ k x - psi q₂ k x) =
        ((lsol q₁ k x - cexp (-(I * k * x))) - (lsol q₁ (-k) x - cexp (-(I * (-k) * x)))) -
        ((lsol q₂ k x - cexp (-(I * k * x))) - (lsol q₂ (-k) x - cexp (-(I * (-k) * x)))) := by
      linear_combination r1 - r2
    have h1' : 1 ≤ ‖-k‖ := by rwa [norm_neg]
    have l1 := norm_lsol_sub_le h₁ h1 x
    have l2 := norm_lsol_sub_le h₁ h1' x
    have l3 := norm_lsol_sub_le h₂ h1 x
    have l4 := norm_lsol_sub_le h₂ h1' x
    simp only [norm_neg, neg_im, abs_neg, abs_of_nonneg hk] at l1 l2 l3 l4
    rw [e]
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add l1 l2))
      ((norm_sub_le _ _).trans (add_le_add l3 l4)))).trans (le_of_eq ?_)
    simp only [M, M₁, M₂]; field_simp; ring
  have key := hF.pairing (h := fun k => psi q₁ k x - psi q₂ k x) ((hd h₁).sub (hd h₂))
    (fun k => by simp only [psi_conj, map_sub]) (R := 1) (C := max M (2 * M ^ 2))
    (fun k hk h1 => ?_) (fun k hk h1 => ?_)
  · exact sub_eq_zero.1 (congrFun key k)
  · refine (b1 k hk h1).trans ?_
    have h2 : Real.exp (-k.im * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc _ ≤ 1 * (M / ‖k‖) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr; exact le_max_left _ _
  · rw [norm_mul]
    calc _ ≤ (Real.exp (k.im * x) * (2 * M / ‖k‖)) * (Real.exp (-k.im * x) * (M / ‖k‖)) := by
          gcongr
          exacts [b2 k hk h1, b1 k hk h1]
      _ = (Real.exp (k.im * x) * Real.exp (-k.im * x)) * (2 * M ^ 2 / ‖k‖ ^ 2) := by ring
      _ = 2 * M ^ 2 / ‖k‖ ^ 2 := by rw [← Real.exp_add]; simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem psi_ne_zero_real (hq : IsPotential q) {u : ℝ} (hu : u ≠ 0) (x : ℝ) : psi q u x ≠ 0 := by
  intro h
  have h1 := wr_fP (em_cpx hq) u x
  have h2 := psi_conj q u x
  rw [conj_ofReal, h, map_zero] at h2
  rw [wr, show fP (cpx (ext0 q)) u x = 0 from h, show fP (cpx (ext0 q)) (-u) x = 0 from h2] at h1
  simp [hu] at h1

/-- `jost_injective` of `Challenge.lean`. -/
theorem jost_injective_main (q₁ q₂ : ℝ → ℝ) (h₁ : IsPotential q₁) (h₂ : IsPotential q₂)
    (h : jostFunction q₁ = jostFunction q₂) : q₁ =ᵐ[volume.restrict (Ioi 0)] q₂ := by
  have s1 := sol_psi h₁ ((1 : ℝ) : ℂ)
  have s2 := sol_psi h₂ ((1 : ℝ) : ℂ)
  have hf : ∀ x, 0 < x → psi q₁ (1 : ℝ) x = psi q₂ (1 : ℝ) x := fun x hx =>
    psi_eq_of_jost_eq h₁ h₂ h hx.le _
  have hf' : ∀ x, 0 < x → psi' q₁ (1 : ℝ) x = psi' q₂ (1 : ℝ) x := fun x hx => by
    refine (s1.fst.hasDerivAt s1.snd.continuous x).unique
      ((s2.fst.hasDerivAt s2.snd.continuous x).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds hx] with y hy using hf y hy
  refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
  filter_upwards [s1.snd.ae_hasDerivAt, s2.snd.ae_hasDerivAt] with x hx1 hx2 hx
  have h3 := hx1.unique (hx2.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (mem_Ioi.1 hx)] with y hy using hf' y hy))
  rw [hf x hx] at h3
  have h4 := mul_right_cancel₀ (psi_ne_zero_real h₂ one_ne_zero x) h3
  rw [sub_left_inj] at h4
  have h5 : ext0 q₁ x = ext0 q₂ x := by exact_mod_cast h4
  rwa [ext0_of_pos hx, ext0_of_pos hx] at h5

end HalfLine
