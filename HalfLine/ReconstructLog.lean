module

public import HalfLine.HalfLineLog

/-!
# Properties of `U` and of `F = e^U`

The function `U` of (3.6) is analytic in the upper half-plane, bounded and continuous up to the real
line, tends to zero at infinity, satisfies `U(-z̄) = conj U(z)` and `Im U = D` on `ℝ`. For `F = e^U`
we have `x (F(x) - 1) - iβ ∈ L²(ℝ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set FourierTransform
open scoped ENNReal ComplexConjugate

namespace HalfLine

/-- The properties of the function `U` constructed from the phase `D`. -/
structure IsPhaseLog (U : ℂ → ℂ) (D : ℝ → ℝ) (β : ℝ) : Prop where
  cont : ContinuousOn U {z | 0 ≤ z.im}
  diff : DifferentiableOn ℂ U {z | 0 < z.im}
  bdd : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖U z‖ ≤ C
  lim : Tendsto U (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 0)
  symm : ∀ z : ℂ, 0 ≤ z.im → U (-conj z) = conj (U z)
  im : ∀ x : ℝ, (U x).im = D x
  memLp : MemLp (fun x : ℝ => U x) 2
  moment : MemLp (fun x : ℝ => (x : ℂ) * U x - I * β) 2

theorem conj_halfLap (g : ℝ → ℂ) (z : ℂ) :
    conj (halfLap g z) = halfLap (fun t => conj (g t)) (-conj z) := by
  unfold halfLap
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_mul, ← exp_conj, conj_I, conj_ofReal]
  congr 2; ring

variable {D : ℝ → ℂ}

theorem ftL2_neg_of_real (hD : MemLp D 2) (hr : ∀ x, conj (D x) = D x) :
    ∀ᵐ w, ftL2 D (-w) = conj (ftL2 D w) := by
  have h := ftL2_conj hD
  simp only [hr] at h
  filter_upwards [h] with w hw
  rw [hw, conj_conj]

theorem ftL2_neg_of_odd (hD : MemLp D 2) (ho : ∀ x, D (-x) = -D x) :
    ∀ᵐ w, ftL2 D (-w) = -ftL2 D w := by
  have h := ftL2_const_mul hD (-1)
  simp only [neg_one_mul, ← ho] at h
  filter_upwards [h, ftL2_comp_neg hD] with w h1 h2
  rw [← h2, h1]

/-- A real function is twice the real part of its projection to the positive frequencies. -/
theorem eq_two_re_halfLap (hD : MemLp D 2) (hr : ∀ x, conj (D x) = D x) (hc : Continuous D)
    (hi : Integrable (ftL2 D)) (x : ℝ) :
    D x = halfLap (ftL2 D) (2 * Real.pi * x) + conj (halfLap (ftL2 D) (2 * Real.pi * x)) := by
  have h1 : ∀ x : ℝ, 𝓕⁻ (ftL2 D) x =
      halfLap (ftL2 D) (2 * Real.pi * x) + conj (halfLap (ftL2 D) (2 * Real.pi * x)) := by
    intro x
    have hx : (2 * Real.pi * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
    have hi' : Integrable fun w : ℝ => ftL2 D w * cexp (I * w * (2 * Real.pi * x)) := by
      refine hi.mul_bdd (c := 1) (by fun_prop :
        Continuous fun w : ℝ => cexp (I * w * (2 * Real.pi * x))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [hx, norm_cexp_I_mul, ofReal_im]; simp
    have e : 𝓕⁻ (ftL2 D) x = ∫ w : ℝ, ftL2 D w * cexp (I * w * (2 * Real.pi * x)) := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [smul_eq_mul]
      rw [mul_comm]; congr 2; simp; ring
    rw [e, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi'.integrableOn hi'.integrableOn,
      add_comm]
    congr 1
    have h3 := integral_comp_neg_Ioi (0 : ℝ)
      fun w : ℝ => ftL2 D w * cexp (I * w * (2 * Real.pi * x))
    rw [neg_zero] at h3
    rw [conj_halfLap, ← h3, halfLap]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [ftL2_neg_of_real hD hr] with w hw _
    rw [hw, hx, conj_ofReal]
    congr 2; push_cast; ring
  have hcont : Continuous (𝓕⁻ (ftL2 D)) := by
    have := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ ℝ) continuous_inner hi
    rw [show 𝓕⁻ (ftL2 D) = fun x => 𝓕 (ftL2 D) (-x) from
      funext fun x => Real.fourierInv_eq_fourier_neg _ x]
    exact this.comp continuous_neg
  have h2 := (Continuous.ae_eq_iff_eq volume hc hcont).1 (ae_eq_fourierInv hD hi)
  rw [← h1, ← h2]

/-- The construction of `U`, and (3.8). -/
theorem exists_isPhaseLog {D : ℝ → ℝ} {q : ℝ → ℂ} {β : ℝ} (hc : Continuous D)
    (hodd : ∀ x, D (-x) = -D x) (hD : MemLp (fun x => (D x : ℂ)) 2)
    (hP : IsPrim (fun x => (D x : ℂ)) q) (hq : MemLp q 2)
    (hx : MemLp (fun x : ℝ => (x : ℂ) * D x - β) 2) : ∃ U, IsPhaseLog U D β := by
  have hi := integrable_ftL2_of_isPrim hP hD hq
  have hodd' : ∀ x, (D (-x) : ℂ) = -D x := fun x => by rw [hodd]; simp
  set g : ℝ → ℂ := fun w => 2 * I * ftL2 (fun x => (D x : ℂ)) w with hg
  have hgi : IntegrableOn g (Ioi 0) := (hi.const_mul _).integrableOn
  have him : ∀ z : ℂ, (2 * Real.pi * z).im = 2 * Real.pi * z.im := fun z => by
    rw [show (2 * Real.pi * z : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * z by push_cast; ring, im_ofReal_mul]
  have hp := Real.pi_pos
  have him0 : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (2 * Real.pi * z : ℂ).im := fun z hz => by
    rw [him]; positivity
  refine ⟨fun z => halfLap g (2 * Real.pi * z), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (continuousOn_halfLap hgi).comp (by fun_prop) fun z hz => him0 z hz
  · refine (differentiableOn_halfLap hgi).comp (by fun_prop) fun z hz => ?_
    have hz' : 0 < z.im := hz
    simp only [mem_ofPred_eq]; rw [him]; positivity
  · exact ⟨_, fun z hz => norm_halfLap_le hgi (him0 z hz)⟩
  · refine (tendsto_halfLap hgi).comp (tendsto_inf.2 ⟨?_, ?_⟩)
    · have h1 : Tendsto (fun z : ℂ => 2 * Real.pi * z) (cocompact ℂ) (cocompact ℂ) :=
        (Homeomorph.mulLeft₀ (2 * Real.pi : ℂ)
          (by simp [hp.ne'])).isClosedEmbedding.tendsto_cocompact
      exact h1.mono_left inf_le_left
    · exact tendsto_principal.2 (mem_inf_of_right fun z hz => him0 z hz)
  · intro z _
    rw [conj_halfLap]
    have h1 : halfLap (fun t => conj (g t)) = halfLap g := by
      refine halfLap_congr ?_
      filter_upwards [ftL2_neg_of_real hD (by simp), ftL2_neg_of_odd hD hodd'] with w h1 h2 _
      rw [hg]; simp only [map_mul, conj_I]
      rw [← h1, h2, show conj (2 : ℂ) = 2 from Complex.conj_ofNat 2]; ring
    rw [h1]; congr 1; simp [show conj (2 : ℂ) = 2 from Complex.conj_ofNat 2]
  · intro x
    have h1 := eq_two_re_halfLap hD (by simp) (continuous_ofReal.comp hc) hi x
    simp only [hg, halfLap_const_mul]
    rw [add_conj] at h1
    have h2 : D x = 2 * (halfLap (ftL2 fun x => (D x : ℂ)) (2 * Real.pi * x)).re := by
      exact_mod_cast h1
    rw [h2, mul_assoc, mul_comm I, ← mul_assoc, mul_I_im]
    simp
  · exact memLp_halfLap hgi ((memLp_ftL2 _).const_mul _)
  · exact memLp_mul_halfLap_of_odd hD hodd' hi hx

/-- For `F = e^U` we have `x (F(x) - 1) - iβ ∈ L²(ℝ)`. -/
theorem IsPhaseLog.memLp_exp {U : ℂ → ℂ} {D : ℝ → ℝ} {β : ℝ} (h : IsPhaseLog U D β) :
    MemLp (fun x : ℝ => (x : ℂ) * (cexp (U x) - 1) - I * β) 2 := by
  obtain ⟨C, hC⟩ := h.bdd
  have hCx : ∀ x : ℝ, ‖U x‖ ≤ C := fun x => hC x (by simp)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCx 0)
  have hcU : Continuous fun x : ℝ => U x :=
    h.cont.comp_continuous continuous_ofReal fun x => by simp
  set K := Real.exp C with hK
  have hexp : ∀ x : ℝ, ‖cexp (U x) - 1 - U x‖ ≤ K * ‖U x‖ ^ 2 := by
    intro x
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (U x) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial, pow_one] at h1
    have h2 : Real.exp ‖U x‖ ≤ K := Real.exp_le_exp.2 (hCx x)
    calc _ = ‖cexp (U x) - (0 + 1 / ((1 : ℕ) : ℂ) + U x / ((Nat.succ 0 * 1 : ℕ) : ℂ))‖ := by
          congr 1; simp; ring
      _ ≤ _ := h1
      _ ≤ ‖U x‖ ^ 2 * K := by gcongr
      _ = _ := mul_comm _ _
  have h1 : MemLp (fun x : ℝ => (x : ℂ) * (cexp (U x) - 1 - U x)) 2 := by
    have h2 : MemLp (fun x : ℝ => K * C * ‖(x : ℂ) * U x - I * β‖ + K * |β| * ‖U x‖) 2 :=
      (h.moment.norm.const_mul _).add (h.memLp.norm.const_mul _)
    have h4 : Continuous fun x : ℝ => (x : ℂ) * (cexp (U x) - 1 - U x) :=
      continuous_ofReal.mul ((hcU.cexp.sub continuous_const).sub hcU)
    refine h2.mono' h4.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h3 : ‖(x : ℂ) * U x‖ ≤ ‖(x : ℂ) * U x - I * β‖ + |β| := by
      calc _ = ‖((x : ℂ) * U x - I * β) + I * β‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by simp)
    calc _ ≤ ‖(x : ℂ)‖ * (K * ‖U x‖ ^ 2) := by rw [norm_mul]; gcongr; exact hexp x
      _ = K * ‖U x‖ * ‖(x : ℂ) * U x‖ := by rw [norm_mul]; ring
      _ ≤ K * ‖U x‖ * (‖(x : ℂ) * U x - I * β‖ + |β|) := by gcongr
      _ = K * ‖U x‖ * ‖(x : ℂ) * U x - I * β‖ + K * |β| * ‖U x‖ := by ring
      _ ≤ _ := by gcongr; exact hCx x
  exact (h.moment.add h1).ae_eq (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)

end HalfLine
