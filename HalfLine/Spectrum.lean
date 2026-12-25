module

public import HalfLine.RegularSolution
public import HalfLine.PerturbZeros

/-!
# The spectra of the perturbed problem

The second half of Lemma 6.1. If the Jost function of `q` is (6.5) and `ℓ(q) = 1`, then
`z u(1,z) = (1 + S(z)) sin z` and `u'(1,z) = cos z` for the regular solution. Hence `σ_DN` is the
same as for `q = 0`, and in `σ_DD` the points `a_j²` are replaced by `α_j²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {ι : Type} {k : ι → ℕ} {d : ι → ℝ} {q : ℝ → ℝ}

theorem pertH_two_sub (k : ι → ℕ) (d : ι → ℝ) (t : ℝ) : pertH k d (2 - t) = -pertH k d t := by
  rw [pertH, pertH]
  congr 1
  rw [← tsum_neg]
  refine tsum_congr fun j => ?_
  have : Real.sin (Real.pi * k j * (2 - t)) = -Real.sin (Real.pi * k j * t) := by
    rw [show Real.pi * k j * (2 - t) = (k j : ℝ) * (2 * Real.pi) - Real.pi * k j * t by ring]
    exact Real.sin_nat_mul_two_pi_sub _ _
  rw [this]; ring

/-- The relation between `F(z)` and `F(-z)`. -/
theorem pertF_neg (k : ι → ℕ) (d : ι → ℝ) (z : ℂ) :
    cexp (I * z) * (pertF k d (-z) - 1) = -(cexp (-I * z) * (pertF k d z - 1)) := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2)
    (fun t : ℝ => (pertH k d t : ℂ) * cexp (I * t * (-z))) 2
  rw [sub_self, sub_zero] at h
  have h1 : ∀ t : ℝ, (pertH k d (2 - t) : ℂ) * cexp (I * ((2 - t : ℝ) : ℂ) * -z) =
      -cexp (-(2 * I * z)) * ((pertH k d t : ℂ) * cexp (I * t * z)) := by
    intro t
    rw [pertH_two_sub, show I * ((2 - t : ℝ) : ℂ) * -z = -(2 * I * z) + I * t * z by
      push_cast; ring, Complex.exp_add]
    push_cast
    ring
  simp_rw [h1] at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [pertF, add_sub_cancel_left]
  rw [← h]
  have h2 : cexp (I * z) * cexp (-(2 * I * z)) = cexp (-I * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination -(∫ t in (0 : ℝ)..2, (pertH k d t : ℂ) * cexp (I * t * z)) * h2

/-- `z u(1,z) = (1 + S(z)) sin z` and `u'(1,z) = cos z`. The manuscript takes real and imaginary
parts on the real line; we use that `u(1,z)` and `u'(1,z)` are even functions of `z`. -/
theorem regular_one (hq : IsPotential q) (hℓ : supportEnd q = 1)
    (hF : jostFunction q = pertF k d) {z : ℂ} {u u' : ℝ → ℂ} (hu : IsSolution q (z ^ 2) u u')
    (h0 : u 0 = 0) (h1 : u' 0 = 1) : z * u 1 = pertN k d z ∧ u' 1 = Complex.cos z := by
  have e1 := regular_solution_main q hq hℓ.le z u u' hu h0 h1
  have e2 := regular_solution_main q hq hℓ.le (-z) u u' (by rwa [neg_sq]) h0 h1
  rw [hF] at e1 e2
  have e3 := pertF_neg k d z
  rw [show -I * -z = I * z by ring] at e2
  have e4 : cexp (z * I) = cexp (I * z) := by rw [mul_comm]
  have e5 : cexp (-z * I) = cexp (-I * z) := by congr 1; ring
  rw [pertN, Complex.sin, Complex.cos, e4, e5]
  constructor
  · linear_combination 1 / 2 * e1 - 1 / 2 * e2 - I / 2 * e3
  · linear_combination -I / 2 * e1 - I / 2 * e2 + 1 / 2 * e3 +
      (u' 1 - 1 / 2 * cexp (-I * z) * pertF k d z - 1 / 2 * cexp (I * z) * pertF k d (-z)) * I_sq

/-- Normalization of a solution with `f(0) = 0`, `f'(0) ≠ 0`. -/
theorem IsSolution.normalize {E : ℂ} {f g : ℝ → ℂ} (h : IsSolution q E f g) (h0 : f 0 = 0)
    (h1 : g 0 ≠ 0) : IsSolution q E (fun x => (g 0)⁻¹ * f x) (fun x => (g 0)⁻¹ * g x) ∧
      (g 0)⁻¹ * f 0 = 0 ∧ (g 0)⁻¹ * g 0 = 1 :=
  ⟨h.const_mul _, by simp [h0], inv_mul_cancel₀ h1⟩

/-- `σ_DN` is the same as for `q = 0`. -/
theorem spectrumDN_pert (hq : IsPotential q) (hℓ : supportEnd q = 1)
    (hF : jostFunction q = pertF k d) :
    spectrumDN q = {E | ∃ n : ℕ, E = Real.pi ^ 2 * (n + 1 / 2) ^ 2} := by
  ext E
  constructor
  · rintro ⟨f, g, hs, h0, h1, h2⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (E : ℂ) (n := 2) two_pos
    obtain ⟨hs', h0', h1'⟩ := hs.normalize h0 h1
    rw [← hz] at hs'
    have h3 := (regular_one hq hℓ hF hs' h0' h1').2
    rw [h2, mul_zero, eq_comm, Complex.cos_eq_zero_iff] at h3
    obtain ⟨m, hm⟩ := h3
    have h4 : E = Real.pi ^ 2 * ((m : ℝ) + 1 / 2) ^ 2 := by
      have : (E : ℂ) = ((Real.pi ^ 2 * ((m : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by
        rw [← hz, hm]; push_cast; ring
      exact_mod_cast this
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact ⟨n, by rw [h4]; push_cast; ring⟩
    · rcases n with _ | n
      · exact ⟨0, by rw [h4]; push_cast; ring⟩
      · exact ⟨n, by rw [h4]; push_cast; ring⟩
  · rintro ⟨n, rfl⟩
    set z : ℂ := ((Real.pi * (n + 1 / 2) : ℝ) : ℂ) with hz
    have hz0 : z ≠ 0 := by
      rw [hz, ofReal_ne_zero]
      exact mul_ne_zero Real.pi_ne_zero (by positivity)
    have hs := (sol_regU hq z).isSolution
    have h1 := regU'_zero hq hz0
    refine ⟨regU q z, regU' q z, ?_, regU_zero hq z, by rw [h1]; exact one_ne_zero, ?_⟩
    · convert hs using 1
      rw [hz]; push_cast; ring
    · rw [(regular_one hq hℓ hF hs (regU_zero hq z) h1).2, Complex.cos_eq_zero_iff]
      exact ⟨n, by rw [hz]; push_cast; ring⟩

/-- `0 ∉ σ_DD`. -/
theorem regular_zero_ne [Countable ι] (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j))
    (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) (hq : IsPotential q) (hℓ : supportEnd q = 1)
    (hF : jostFunction q = pertF k d) {u u' : ℝ → ℂ} (hu : IsSolution q 0 u u')
    (h0 : u 0 = 0) (h1 : u' 0 = 1) : u 1 ≠ 0 := by
  intro h2
  have h3 : u' 1 = 1 := by
    have := (regular_one hq hℓ hF (z := 0) (by simpa using hu) h0 h1).2
    simpa using this
  obtain ⟨C, hC⟩ := norm_regU_one_le hq hu h0 h2 h3
  set δ := 1 - 2 * ∑' j, d j / (Real.pi * k j) with hδ
  have hδ0 : 0 < δ := by linarith
  have key : ∀ y : ℝ, 0 < y → y ≤ 1 → δ ≤ C * y := by
    intro y hy hy1
    have hz0 : (y * I : ℂ) ≠ 0 := by simp [hy.ne']
    have hz1 : ‖(y * I : ℂ)‖ = y := by simp [abs_of_pos hy]
    have hsq : (y * I : ℂ) ^ 2 = ((-y ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (y : ℂ) ^ 2 * I_sq
    have h4 := (regular_one hq hℓ hF (sol_regU hq (y * I)).isSolution (regU_zero hq _)
      (regU'_zero hq hz0)).1
    rw [pertN_eq hk0 hd hs, Complex.sin_mul_I] at h4
    · have h5 : regU q (y * I) 1 = (1 + pertS k d (y * I)) * (Real.sinh y / y : ℝ) := by
        have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
        push_cast
        field_simp
        refine mul_right_cancel₀ I_ne_zero ?_
        linear_combination h4
      have h6 : 1 ≤ Real.sinh y / y := by
        rw [one_le_div hy]; exact Real.self_le_sinh_iff.2 hy.le
      have h7 : δ ≤ ‖1 + pertS k d (y * I)‖ := by
        have := norm_pertS_le hk0 hd hs (by nlinarith : -y ^ 2 ≤ 0) hsq
        have h8 := norm_sub_le (1 + pertS k d (y * I)) (pertS k d (y * I))
        rw [add_sub_cancel_right, norm_one] at h8
        linarith
      have h9 := hC _ hz0 (by rw [hz1]; exact hy1)
      rw [h5, norm_mul, hz1, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h9
      nlinarith
    · intro j hj
      rw [hsq] at hj
      have h5 : -y ^ 2 = (Real.pi * k j) ^ 2 := by exact_mod_cast hj
      nlinarith [sq_nonneg (Real.pi * k j)]
  have h4 := key 1 one_pos le_rfl
  have hC0 : 0 < C := by linarith
  have h5 := key (min 1 (δ / (2 * C))) (by positivity) (min_le_left _ _)
  have h6 : C * min 1 (δ / (2 * C)) ≤ C * (δ / (2 * C)) := by gcongr; exact min_le_right _ _
  have h7 : C * (δ / (2 * C)) = δ / 2 := by field_simp
  linarith

/-- The squares of the positive zeros of `(1 + S(x)) sin x` off the poles belong to `σ_DD`. -/
theorem mem_spectrumDD [Countable ι] (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) (hq : IsPotential q) (hℓ : supportEnd q = 1)
    (hF : jostFunction q = pertF k d) (x : ℝ) (hx : 0 < x) (hpole : ∀ j, x ≠ Real.pi * k j)
    (h : (1 + pertR k d x) * Real.sin x = 0) : x ^ 2 ∈ spectrumDD q := by
  have hz0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hsol := (sol_regU hq (x : ℂ)).isSolution
  have h1 := regU'_zero hq hz0
  refine ⟨regU q x, regU' q x, by simpa using hsol, regU_zero hq _,
    by rw [h1]; exact one_ne_zero, ?_⟩
  have h2 := (regular_one hq hℓ hF hsol (regU_zero hq _) h1).1
  rw [pertN_ofReal hk0 hd hs hx.le hpole, h, ofReal_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_left hz0

/-- `σ_DD` is obtained by replacing `a_j²` with `α_j²`. -/
theorem spectrumDD_pert [Nonempty ι] (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j)
    (hd : ∀ j, 0 < d j) (hd2 : Summable fun j => d j ^ 2)
    (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) (hq : IsPotential q) (hℓ : supportEnd q = 1)
    (hF : jostFunction q = pertF k d) {α : ι → ℝ}
    (hα : ∀ j, Real.pi * k j - Real.pi / 2 < α j ∧ α j < Real.pi * k j ∧
      1 + pertR k d (α j) = 0) :
    spectrumDD q = {E | ∃ n : ℕ, 0 < n ∧ n ∉ Set.range k ∧ E = Real.pi ^ 2 * n ^ 2} ∪
      Set.range fun j => α j ^ 2 := by
  have : Countable ι := hk.countable
  have hs := pert_summable hk hd hd2
  have hp := Real.pi_pos
  ext E
  constructor
  · rintro ⟨f, g, hsol, h0, h1, h2⟩
    obtain ⟨hs', h0', h1'⟩ := hsol.normalize h0 h1
    rcases lt_trichotomy E 0 with hE | rfl | hE
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (E : ℂ) (n := 2) two_pos
      rw [← hz] at hs'
      have h3 := (regular_one hq hℓ hF hs' h0' h1').1
      rw [h2, mul_zero, mul_zero, pertN_eq hk0 hd hs, eq_comm, mul_eq_zero] at h3
      · rcases h3 with h3 | h3
        · exact absurd h3 (one_add_pertS_ne_zero hk0 hd hs hsmall hE.le hz)
        · obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.1 h3
          have h4 : E = (m * Real.pi) ^ 2 := by
            have : (E : ℂ) = (((m * Real.pi) ^ 2 : ℝ) : ℂ) := by rw [← hz, hm]; push_cast; ring
            exact_mod_cast this
          nlinarith [sq_nonneg (m * Real.pi)]
      · intro j hj
        rw [hz] at hj
        have h5 : E = (Real.pi * k j) ^ 2 := by exact_mod_cast hj
        nlinarith [sq_nonneg (Real.pi * k j)]
    · refine absurd ?_ (regular_zero_ne hk0 hd hs hsmall hq hℓ hF (by simpa using hs') h0' h1')
      simp [h2]
    · set x := √E with hx
      have hx0 : 0 < x := Real.sqrt_pos.2 hE
      have hxE : x ^ 2 = E := Real.sq_sqrt hE.le
      rw [show (E : ℂ) = (x : ℂ) ^ 2 by rw [← hxE]; push_cast; rfl] at hs'
      have h3 := (regular_one hq hℓ hF hs' h0' h1').1
      rw [h2, mul_zero, mul_zero] at h3
      by_cases hpole : ∃ j, x = Real.pi * k j
      · obtain ⟨j, hj⟩ := hpole
        rw [hj, ofReal_mul, ofReal_natCast, pertN_pole hk hk0 hd hs, eq_comm,
          ofReal_eq_zero] at h3
        have hcos : Real.sin (Real.pi * k j) = 0 := by rw [mul_comm]; exact Real.sin_nat_mul_pi _
        have h4 := Real.sin_sq_add_cos_sq (Real.pi * k j)
        have h5 : 0 < d j / (Real.pi * k j) := div_pos (hd j) (hp.trans_le (pi_le_pole hk0 j))
        rw [hcos, (mul_eq_zero.1 h3).resolve_left h5.ne'] at h4
        norm_num at h4
      · push Not at hpole
        rw [pertN_ofReal hk0 hd hs hx0.le hpole, eq_comm, ofReal_eq_zero] at h3
        rcases mul_eq_zero.1 h3 with h3 | h3
        · obtain ⟨j, hj⟩ := pertR_zero_unique hk hk0 hd hd2 hα hx0.le hpole h3
          exact Or.inr ⟨j, by simp only [hj, hxE]⟩
        · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h3
          have hm0 : 0 < m := by
            have : (0 : ℝ) < m := by nlinarith
            exact_mod_cast this
          obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
          refine Or.inl ⟨n, by exact_mod_cast hm0, ?_, ?_⟩
          · rintro ⟨j, hj⟩
            exact hpole j (by rw [← hm, hj]; push_cast; ring)
          · rw [← hxE, ← hm]; push_cast; ring
  · have key := mem_spectrumDD hk0 hd hs hq hℓ hF
    rintro (⟨n, hn, hnk, rfl⟩ | ⟨j, rfl⟩)
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← mul_pow]
      refine key _ (by positivity) (fun j hj => ?_) ?_
      · have := mul_left_cancel₀ hp.ne' hj
        exact hnk ⟨j, by exact_mod_cast this.symm⟩
      · rw [mul_comm Real.pi, Real.sin_nat_mul_pi, mul_zero]
    · obtain ⟨h1, h2, h3⟩ := hα j
      refine key _ (by linarith [pi_le_pole hk0 j]) (fun i => ?_) (by rw [h3, zero_mul])
      exact_mod_cast ne_int_mul_pi h1 h2 (k i)

end HalfLine
