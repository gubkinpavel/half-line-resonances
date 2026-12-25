module

public import HalfLine.Removable

/-!
# Residue theorems for a half-plane and for a strip

The function `g` is holomorphic in a neighbourhood of the closed upper half-plane except for simple
poles at the points `iκ`, `κ ∈ K`, with residues `ρ κ`, and a removable singularity at zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The analytic assumptions of the residue theorems. -/
structure SimplePoles (g : ℂ → ℂ) (K : Finset ℝ) (ρ : ℝ → ℂ) : Prop where
  pos : ∀ κ ∈ K, 0 < κ
  near : ∀ k : ℂ, 0 ≤ k.im → ∀ᶠ z in 𝓝[≠] k, DifferentiableAt ℂ g z
  diff : ∀ k : ℂ, 0 ≤ k.im → k ∉ poles K → DifferentiableAt ℂ g k
  zero : Tendsto (fun z => z * g z) (𝓝[≠] 0) (𝓝 0)
  simple : ∀ κ ∈ K, Tendsto (fun z => (z - κ * I) * g z) (𝓝[≠] (κ * I : ℂ)) (𝓝 (ρ κ))

theorem inv_sq_add_sq_eq {κ : ℝ} {z : ℂ} (hκ : κ ≠ 0) (h1 : z - κ * I ≠ 0) (h2 : z + κ * I ≠ 0) :
    (z ^ 2 + (κ : ℂ) ^ 2)⁻¹ = (2 * I * κ)⁻¹ * ((z - κ * I)⁻¹ - (z - -(κ * I))⁻¹) := by
  have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  rw [sq_add_sq_eq, sub_neg_eq_add]
  field_simp
  ring

/-- `∫ dz / (z² + κ²) = 0` over a line above `iκ`. -/
theorem integral_inv_sq_add_sq_above {κ Y : ℝ} (hκ : 0 < κ) (hY : κ < Y) :
    Integrable (fun u : ℝ => ((ln Y u) ^ 2 + (κ : ℂ) ^ 2)⁻¹) ∧
      ∫ u : ℝ, ((ln Y u) ^ 2 + (κ : ℂ) ^ 2)⁻¹ = 0 := by
  have e : (fun u : ℝ => ((ln Y u) ^ 2 + (κ : ℂ) ^ 2)⁻¹) = fun u =>
      (2 * I * κ)⁻¹ * ((ln Y u - κ * I)⁻¹ - (ln Y u - -(κ * I))⁻¹) := by
    ext u
    refine inv_sq_add_sq_eq hκ.ne' (fun h => ?_) fun h => ?_
    · have := congrArg im h; simp at this; linarith
    · have := congrArg im h; simp at this; linarith
  rw [e]
  refine ⟨(integrable_inv_sub_inv (by simpa using hY.ne) (by simp; linarith)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_inv_sub_inv_below (by simpa using hY) (by simp; linarith),
    mul_zero]

namespace SimplePoles

variable {g : ℂ → ℂ} {K : Finset ℝ} {ρ : ℝ → ℂ} (h : SimplePoles g K ρ)
include h

/-- The regular part of `g`. -/
theorem exists_regular : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {k | 0 ≤ k.im} ∧
    ∀ k ∉ poles K, G k = g k - resPart K ρ k := by
  set U : Set ℂ := interior {k | k ∈ poles K ∨ DifferentiableAt ℂ g k} ∩
    ⋂ κ ∈ K, {k | -κ < k.im}
  have hU : IsOpen U := isOpen_interior.inter
    (isOpen_biInter_finset fun κ _ => isOpen_lt continuous_const Complex.continuous_im)
  obtain ⟨G, hG, hGF⟩ := exists_removable (F := fun k => g k - resPart K ρ k) hU (poles K)
    (fun k hk hkZ => by
      refine ((interior_subset hk.1).resolve_left hkZ).sub (DifferentiableAt.fun_sum fun κ hκ => ?_)
      refine (((differentiableAt_id.pow 2).add_const _).inv ?_).const_mul _
      have h1 : -κ < k.im := by simpa using mem_iInter₂.1 hk.2 κ hκ
      change k ^ 2 + (κ : ℂ) ^ 2 ≠ 0
      rw [sq_add_sq_eq]
      refine mul_ne_zero (sub_ne_zero.2 fun e => hkZ (mem_poles.2 (.inr ⟨κ, hκ, e.symm⟩)))
        fun e => ?_
      have := congrArg im e; simp at this; linarith)
    (tendsto_sub_resPart h.pos h.zero h.simple)
  refine ⟨G, hG.mono fun k hk => ⟨?_, mem_iInter₂.2 fun κ hκ => ?_⟩, hGF⟩
  · rw [mem_interior_iff_mem_nhds]
    by_cases hkZ : k ∈ poles K
    · filter_upwards [eventually_nhdsWithin_iff.1 (h.near k hk)] with z hz
      by_cases e : z = k
      · exact .inl (e ▸ hkZ)
      · exact .inr (hz e)
    · filter_upwards [eventually_nhdsWithin_iff.1 (h.near k hk)] with z hz
      by_cases e : z = k
      · exact .inr (e ▸ h.diff k hk hkZ)
      · exact .inr (hz e)
  · have := h.pos κ hκ; have : 0 ≤ k.im := hk; simp only [mem_ofPred_eq]; linarith

omit h in
theorem notMem_poles_of_re {k : ℂ} (hk : k.re ≠ 0) : k ∉ poles K := fun h => by
  rcases mem_poles.1 h with rfl | ⟨κ, -, rfl⟩ <;> simp at hk

omit h in
theorem ae_notMem_poles (Y : ℝ) : ∀ᵐ u : ℝ, ln Y u ∉ poles K := by
  have : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
  exact this.mono fun u hu => notMem_poles_of_re (by simpa using hu)

theorem integral_resPart : Integrable (fun u : ℝ => resPart K ρ u) ∧
    ∫ u : ℝ, resPart K ρ u = ∑ κ ∈ K, 2 * Real.pi * I * ρ κ := by
  have hsi : ∀ κ ∈ K, Integrable fun u : ℝ => 2 * I * κ * ρ κ * ((u : ℂ) ^ 2 + κ ^ 2)⁻¹ :=
    fun κ hκ => (integral_inv_sq_add_sq (h.pos κ hκ)).1.const_mul _
  refine ⟨integrable_finsetSum K hsi, ?_⟩
  simp only [resPart]
  rw [integral_finsetSum K hsi]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [integral_const_mul, (integral_inv_sq_add_sq (h.pos κ hκ)).2]
  have : (κ : ℂ) ≠ 0 := by exact_mod_cast (h.pos κ hκ).ne'
  field_simp

theorem integral_resPart_above {Y : ℝ} (hY : ∀ κ ∈ K, κ < Y) :
    Integrable (fun u : ℝ => resPart K ρ (ln Y u)) ∧ ∫ u : ℝ, resPart K ρ (ln Y u) = 0 := by
  have hsi : ∀ κ ∈ K, Integrable fun u : ℝ => 2 * I * κ * ρ κ * ((ln Y u) ^ 2 + (κ : ℂ) ^ 2)⁻¹ :=
    fun κ hκ => (integral_inv_sq_add_sq_above (h.pos κ hκ) (hY κ hκ)).1.const_mul _
  refine ⟨integrable_finsetSum K hsi, ?_⟩
  simp only [resPart]
  rw [integral_finsetSum K hsi]
  refine Finset.sum_eq_zero fun κ hκ => ?_
  rw [integral_const_mul, (integral_inv_sq_add_sq_above (h.pos κ hκ) (hY κ hκ)).2, mul_zero]

/-- The residue theorem for a strip. -/
theorem integral_strip {Y : ℝ} (hY0 : 0 ≤ Y) (hY : ∀ κ ∈ K, κ < Y) {R C : ℝ}
    (hb : ∀ k ∈ strip 0 Y, R ≤ |k.re| → ‖g k‖ ≤ C / (1 + k.re ^ 2)) :
    Integrable (fun u : ℝ => g u) ∧ Integrable (fun u => g (ln Y u)) ∧
      (∫ u : ℝ, g u) - ∫ u, g (ln Y u) = ∑ κ ∈ K, 2 * Real.pi * I * ρ κ := by
  obtain ⟨G, hGd, hG⟩ := h.exists_regular
  set C₂ := ∑ κ ∈ K, ‖2 * I * κ * ρ κ‖ * 4
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun κ _ => by positivity
  have hs : strip 0 Y ⊆ {k | 0 ≤ k.im} := fun k hk => hk.1
  obtain ⟨C', hC'⟩ := strip_bound (H := G) (R := max 1 (max R (1 + ∑ κ ∈ K, 2 * κ)))
    (C := C + C₂) (hGd.continuousOn.mono hs) (fun k hk hR => by
      have h1 : 1 ≤ |k.re| := (le_max_left _ _).trans hR
      have h2 := (le_max_right _ _).trans hR
      rw [hG k (notMem_poles_of_re fun h0 => by rw [h0] at h1; simp at h1; linarith), add_div]
      refine (norm_sub_le _ _).trans (add_le_add (hb k hk ((le_max_left _ _).trans h2)) ?_)
      refine (norm_resPart_le h.pos ρ (((le_max_right _ _).trans h2).trans
        (abs_re_le_norm k))).trans ?_
      have : k.re ^ 2 ≤ ‖k‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm k) 2
      gcongr)
  have hshift := line_shift hY0 (hGd.continuousOn.mono hs)
    (hGd.mono fun k hk => (le_of_lt hk.1)) hC'
  have hl : ∀ y ∈ Icc 0 Y, Integrable (fun u => G (ln y u)) := fun y hy =>
    integrable_line (C := C') (hGd.continuousOn.comp_continuous (continuous_ln y) fun u => by
      simpa using hy.1) fun u => (hC' _ ⟨by simpa using hy.1, by simpa using hy.2⟩).trans (by simp)
  have e : ∀ y, (fun u => g (ln y u)) =ᵐ[volume] fun u => G (ln y u) + resPart K ρ (ln y u) :=
    fun y => (ae_notMem_poles (K := K) y).mono fun u hu => by simp only [hG _ hu]; ring
  have r0 := h.integral_resPart
  have r1 := h.integral_resPart_above hY
  have e0 : (fun u : ℝ => g u) =ᵐ[volume] fun u => G (ln 0 u) + resPart K ρ u := by
    simpa only [ln_zero] using e 0
  refine ⟨((hl 0 ⟨le_rfl, hY0⟩).add r0.1).congr e0.symm,
    ((hl Y ⟨hY0, le_rfl⟩).add r1.1).congr (e Y).symm, ?_⟩
  rw [integral_congr_ae e0, integral_congr_ae (e Y), integral_add (hl 0 ⟨le_rfl, hY0⟩) r0.1,
    integral_add (hl Y ⟨hY0, le_rfl⟩) r1.1, r0.2, r1.2, hshift]
  ring

/-- The residue theorem for the upper half-plane. -/
theorem integral_upper {R C : ℝ}
    (hb : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖g k‖ ≤ C / (1 + ‖k‖ ^ 2)) :
    Integrable (fun u : ℝ => g u) ∧ ∫ u : ℝ, g u = ∑ κ ∈ K, 2 * Real.pi * I * ρ κ := by
  obtain ⟨Y, hY0, hY⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ κ ∈ K, κ < Y := by
    obtain ⟨M, hM⟩ := K.bddAbove
    exact ⟨max M 0 + 1, by positivity, fun κ hκ =>
      (hM hκ).trans_lt (by linarith [le_max_left M 0])⟩
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hb ((max R 0 : ℝ) : ℂ) (by simp) (by
      rw [norm_real]; exact (le_max_left _ _).trans (le_abs_self _)))
    by_contra h3
    exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h3) (by positivity)))
  -- the line can be moved to infinity
  set Y₁ := max Y (max R 0 + 1)
  have hY₁ : 0 ≤ Y₁ := hY0.trans (le_max_left _ _)
  have hYR : R ≤ Y₁ := by linarith [le_max_left R 0, le_max_right Y (max R 0 + 1)]
  have hYp : 0 < Y₁ := by linarith [le_max_right R 0, le_max_right Y (max R 0 + 1)]
  have hKY : ∀ κ ∈ K, κ < Y₁ := fun κ hκ => (hY κ hκ).trans_le (le_max_left _ _)
  obtain ⟨h1, h2, h3⟩ := h.integral_strip hY₁ hKY (R := R) (C := C) fun k hk hR => by
    refine (hb k hk.1 (hR.trans (abs_re_le_norm k))).trans ?_
    have : k.re ^ 2 ≤ ‖k‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm k) 2
    gcongr
  have h4 : ∀ k : ℂ, Y₁ ≤ k.im → k ∉ poles K := fun k hk hm => by
    rcases mem_poles.1 hm with rfl | ⟨κ, hκ, rfl⟩
    · simp at hk; linarith
    · have := hKY κ hκ; simp at hk; linarith
  have hd : ∀ k : ℂ, Y₁ ≤ k.im → DifferentiableAt ℂ g k := fun k hk =>
    h.diff k (by linarith) (h4 k hk)
  have h5 : ∫ u, g (ln Y₁ u) = 0 := by
    refine integral_line_eq_zero (C := C)
      (fun k hk => (hd k hk).continuousAt.continuousWithinAt)
      (fun k hk => (hd k (le_of_lt hk)).differentiableWithinAt) fun k hk => ?_
    refine (hb k (hY₁.trans hk) (hYR.trans (hk.trans (im_le_norm k)))).trans ?_
    have e : ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [e]
    have : (k.im - Y₁) ^ 2 ≤ k.im ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  exact ⟨h1, by rw [← h3, h5, sub_zero]⟩

end SimplePoles

/-- Cauchy's formula for a half-plane: `f` is `O(1/|k|)` in `Im k ≥ Y`. -/
theorem cauchy_upper {f : ℂ → ℂ} {Y δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ k : ℂ, Y - δ < k.im → DifferentiableAt ℂ f k) {R C : ℝ}
    (hb : ∀ k : ℂ, Y ≤ k.im → R ≤ ‖k‖ → ‖f k‖ ≤ C / ‖k‖) {p : ℂ} (hp : Y < p.im) :
    Integrable (fun u => f (ln Y u) * (ln Y u - p)⁻¹) ∧
      ∫ u, f (ln Y u) * (ln Y u - p)⁻¹ = 2 * Real.pi * I * f p := by
  -- shift the variable by `s = Re p + iY`, so that the pole is `i(Im p - Y)`
  set κ := p.im - Y
  have hκ : 0 < κ := by simp only [κ]; linarith
  set s : ℂ := ln Y p.re
  have hs : p = κ * I + s := by apply Complex.ext <;> simp [s, κ]
  set g : ℂ → ℂ := fun k => f (k + s) * (k - κ * I)⁻¹
  have hfs : ∀ k : ℂ, -δ < k.im → DifferentiableAt ℂ (fun k => f (k + s)) k := fun k hk => by
    refine (hf (k + s) (by simp [s]; linarith)).comp k (differentiableAt_id.add_const s)
  have hsp : SimplePoles g {κ} (fun _ => f p) := by
    have hg : ∀ k : ℂ, -δ < k.im → k ≠ κ * I → DifferentiableAt ℂ g k := fun k hk hk' =>
      (hfs k hk).mul ((differentiableAt_id.sub_const _).inv (sub_ne_zero.2 hk'))
    refine ⟨by simpa using hκ, fun k hk => ?_, fun k hk hkZ => ?_, ?_, fun κ' hκ' => ?_⟩
    · have h1 : ∀ᶠ z in 𝓝 k, -δ < z.im :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          simp only [mem_ofPred_eq]; linarith)
      by_cases e : k = κ * I
      · filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hz'
        exact hg z hz (e ▸ hz')
      · filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (isOpen_ne.mem_nhds e)] with z hz hz'
        exact hg z hz hz'
    · refine hg k (by linarith) fun e => hkZ ?_
      exact mem_poles.2 (.inr ⟨κ, by simp, e.symm⟩)
    · have h1 : ContinuousAt (fun z => z * g z) 0 :=
        continuousAt_id.mul ((hfs 0 (by simpa using hδ)).continuousAt.mul
          (ContinuousAt.inv₀ (by fun_prop) (by simp [hκ.ne'])))
      have := h1.tendsto
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · obtain rfl : κ' = κ := by simpa using hκ'
      have h1 := (hfs (κ * I) (by simp; linarith)).continuousAt.tendsto
      rw [← hs] at h1
      refine (h1.mono_left (nhdsWithin_le_nhds (s := {(κ * I : ℂ)}ᶜ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have : z - κ * I ≠ 0 := sub_ne_zero.2 hz
      simp only [g]; field_simp
  have hC : 0 ≤ C := by
    set k₀ : ℂ := ln (max Y 0) (max R 0 + 1)
    have h2 : max R 0 + 1 ≤ ‖k₀‖ := (le_abs_self _).trans (abs_le_norm_ln _ _)
    have h3 : 0 < ‖k₀‖ := by linarith [le_max_right R 0]
    have h1 := (norm_nonneg _).trans (hb k₀ (by simp [k₀]) (by linarith [le_max_left R 0]))
    by_contra h4
    exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h4) h3))
  have hbg : ∀ k : ℂ, 0 ≤ k.im → max (max R 1 + 2 * ‖s‖) (2 * κ) ≤ ‖k‖ →
      ‖g k‖ ≤ 8 * C / (1 + ‖k‖ ^ 2) := by
    intro k hk hR
    have h1 := (le_max_left _ _).trans hR
    have h2 := (le_max_right _ _).trans hR
    have h3 : ‖k‖ - ‖s‖ ≤ ‖k + s‖ := norm_sub_le_norm_add k s
    have h4 : ‖k‖ - κ ≤ ‖k - κ * I‖ := by
      have := norm_sub_norm_le k (κ * I)
      rwa [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hκ.le] at this
    have h5 := norm_nonneg s
    have h6 : 1 ≤ ‖k‖ := by linarith [le_max_right R 1]
    have h7 := hb (k + s) (by simp [s]; linarith) (by linarith [le_max_left R 1])
    have h8 : ‖k‖ / 2 ≤ ‖k + s‖ := by linarith [le_max_right R 1]
    have h9 : ‖k‖ / 2 ≤ ‖k - κ * I‖ := by linarith
    simp only [g]
    rw [norm_mul, norm_inv]
    calc _ ≤ C / (‖k‖ / 2) * (‖k‖ / 2)⁻¹ := by
          gcongr
          exact h7.trans (by gcongr)
      _ = 4 * C / ‖k‖ ^ 2 := by field_simp; ring
      _ ≤ _ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hC (sub_nonneg.2 (one_le_pow₀ h6 : 1 ≤ ‖k‖ ^ 2))]
  obtain ⟨h1, h2⟩ := hsp.integral_upper hbg
  rw [Finset.sum_singleton] at h2
  have e : ∀ u : ℝ, g u = f (ln Y (u + p.re)) * (ln Y (u + p.re) - p)⁻¹ := fun u => by
    have e1 : (u : ℂ) + s = ln Y (u + p.re) := by simp [s, ln]; ring
    have e2 : (u : ℂ) - κ * I = ln Y (u + p.re) - p := by
      rw [← e1]; linear_combination hs
    simp only [g, e1, e2]
  simp_rw [e] at h1 h2
  refine ⟨?_, ?_⟩
  · simpa using h1.comp_sub_right p.re
  · rwa [integral_add_right_eq_self (fun u => f (ln Y u) * (ln Y u - p)⁻¹)] at h2

end HalfLine
