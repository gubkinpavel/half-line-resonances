module

public import HalfLine.Balayage

/-!
# The image of the lower half-plane under `φ` (Section 4.1)

The function `a` is an increasing bijection of the line, so `φ(ℝ)` is the graph of a negative
function, and `φ` maps `ℂ₋` conformally onto the domain below this graph. As in the manuscript,
`φ(ℂ₋)` is open and relatively closed in the complement of `φ(ℝ)`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace HalfLine

local notation "𝕖" => eC

variable {ε : ℝ}

theorem strictMono_ca (hε : 0 < ε) : StrictMono (ca ε) := fun s t h => by
  have h1 := Real.arctan_strictMono ((div_lt_div_iff_of_pos_right e_pos).2 h)
  unfold ca
  nlinarith

theorem surjective_ca (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : Function.Surjective (ca ε) := by
  have h := fun t => abs_le.1 (abs_ca_sub_le hε hε' t)
  refine (continuous_ca ε).surjective ?_ ?_
  · exact tendsto_atTop_mono (fun t => by simp only [id]; linarith [(h t).1])
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  · exact tendsto_atBot_mono (fun t => by simp only [id]; linarith [(h t).2])
      (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id)

/-- The function `a` is an increasing bijection of the real line. -/
def caHomeo (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : ℝ ≃ₜ ℝ :=
  ((strictMono_ca hε).orderIsoOfSurjective _ (surjective_ca hε hε')).toHomeomorph

/-- The function whose graph is the curve `φ(ℝ)`. -/
def graphFun (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (x : ℝ) : ℝ := -ch ε ((caHomeo hε hε').symm x)

section

variable (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
include hε hε'

theorem graphFun_neg (x : ℝ) : graphFun hε hε' x < 0 := neg_neg_of_pos (ch_pos hε _)

theorem continuous_graphFun : Continuous (graphFun hε hε') :=
  ((continuous_ch ε).comp (caHomeo hε hε').symm.continuous).neg

/-- The curve `φ(ℝ)` is a graph. -/
theorem range_cphi_real :
    (range fun t : ℝ => cphi ε t) = {w : ℂ | w.im = graphFun hε hε' w.re} := by
  have hre : ∀ t : ℝ, (cphi ε t).re = ca ε t := fun t => by rw [cphi_ofReal]; simp
  have him : ∀ t : ℝ, (cphi ε t).im = -ch ε t := fun t => by rw [cphi_ofReal]; simp
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    have : (caHomeo hε hε').symm (ca ε t) = t := (caHomeo hε hε').symm_apply_apply t
    change (cphi ε t).im = graphFun hε hε' (cphi ε t).re
    rw [hre, him, graphFun, this]
  · intro hw
    have : ca ε ((caHomeo hε hε').symm w.re) = w.re := (caHomeo hε hε').apply_symm_apply _
    refine ⟨(caHomeo hε hε').symm w.re, Complex.ext ?_ ?_⟩
    · rw [hre, this]
    · rw [him]; exact Eq.symm hw

omit hε' in
theorem isOpen_image_cphi (hε' : ε ≤ 1 / 4) : IsOpen (cphi ε '' {z | z.im < 0}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z.im ≤ 0 := le_of_lt hz
  have hL : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have hd : AnalyticAt ℂ (cphi ε) z :=
    DifferentiableOn.analyticAt (s := {z : ℂ | z.im < 0})
      (fun w (hw : w.im < 0) => (differentiableAt_cphi ε hw.le).differentiableWithinAt)
      (hL.mem_nhds hz)
  have h1 := hd.hasStrictDerivAt
  rw [(hasDerivAt_cphi ε (slit_of_im_nonpos hz')).deriv] at h1
  have h2 : 1 + 2 * (ε : ℂ) / ((𝕖 : ℂ) + I * z) ≠ 0 := fun h0 => by
    have h3 := norm_deriv_aux hε hε' (by linarith [one_le_norm_e_add hz', e_gt] :
      1 ≤ ‖(𝕖 : ℂ) + I * z‖)
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h3
    norm_num at h3
  rw [← h1.map_nhds_eq h2]
  exact image_mem_map (hL.mem_nhds hz)

theorem isClosed_image_cphi : IsClosed (cphi ε '' {z | z.im ≤ 0}) := by
  have hc : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le continuous_im continuous_const
  have ha : AntilipschitzWith 2 ({z : ℂ | z.im ≤ 0}.domRestrict (cphi ε)) :=
    AntilipschitzWith.of_le_mul_dist fun z w => by
      have := half_le_norm_cphi_sub hε hε' z.2 w.2
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simp only [domRestrict_apply, NNReal.coe_ofNat]
      linarith
  have hl : LipschitzWith 2 ({z : ℂ | z.im ≤ 0}.domRestrict (cphi ε)) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      have h1 := norm_cphi_sub_sub_le hε hε' z.2 w.2
      have h2 := norm_le_norm_sub_add (cphi ε z - cphi ε w) ((z : ℂ) - w)
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simp only [domRestrict_apply, NNReal.coe_ofNat]
      linarith [norm_nonneg ((z : ℂ) - w)]
  have := hc.completeSpace_coe
  have := ha.isClosed_range hl.uniformContinuous
  rwa [range_domRestrict] at this

theorem isPreconnected_below : IsPreconnected {w : ℂ | w.im < graphFun hε hε' w.re} := by
  have h1 : {w : ℂ | w.im < graphFun hε hε' w.re} =
      (fun w : ℂ => w + graphFun hε hε' w.re * I) '' {w | w.im < 0} := by
    ext w
    constructor
    · intro hw
      refine ⟨w - graphFun hε hε' w.re * I, ?_, ?_⟩
      · have : w.im < graphFun hε hε' w.re := hw
        simpa using this
      · simp
    · rintro ⟨v, hv, rfl⟩
      have : v.im < 0 := hv
      simpa using this
  rw [h1]
  refine (convex_halfSpace_im_lt 0).isPreconnected.image _ (Continuous.continuousOn ?_)
  exact continuous_id.add ((continuous_ofReal.comp
    ((continuous_graphFun hε hε').comp continuous_re)).mul continuous_const)

/-- The map `φ` sends the lower half-plane onto the domain below the curve `φ(ℝ)`; it is
injective by `cphi_injOn` and holomorphic by `differentiableAt_cphi`. -/
theorem image_cphi :
    cphi ε '' {z | z.im < 0} = {w : ℂ | w.im < graphFun hε hε' w.re} := by
  have hg := range_cphi_real hε hε'
  have hdisj : ∀ w ∈ cphi ε '' {z | z.im < 0}, w.im ≠ graphFun hε hε' w.re := by
    rintro _ ⟨z, hz, rfl⟩ h
    have h1 : cphi ε z ∈ range fun t : ℝ => cphi ε t := by rw [hg]; exact h
    obtain ⟨t, ht⟩ := h1
    have h3 : z.im < 0 := hz
    have h2 := cphi_injOn hε hε' (by simp : (t : ℂ).im ≤ 0) (show z.im ≤ 0 from h3.le) ht
    rw [← h2] at h3; simp at h3
  have hpt : cphi ε (-((1 : ℝ) * I)) ∈ {w : ℂ | w.im < graphFun hε hε' w.re} := by
    have h0 : (caHomeo hε hε').symm 0 = 0 := by
      rw [Homeomorph.symm_apply_eq]; change 0 = ca ε 0; simp [ca]
    have h1 := one_le_log_e_add 1
    rw [norm_one] at h1
    have h2 : Real.log (𝕖 ^ 2 + 0 ^ 2) = 2 := by
      rw [zero_pow two_ne_zero, add_zero, Real.log_pow, eC, Real.log_exp]; norm_num
    rw [cphi_axis ε one_pos]
    simp only [mem_ofPred_eq, neg_im, neg_re, im_ofReal_mul, re_ofReal_mul, I_re, I_im, mul_zero,
      mul_one, neg_zero, graphFun, h0, ch, h2]
    nlinarith
  have hs1 : {w : ℂ | w.im < graphFun hε hε' w.re} ⊆ {w : ℂ | w.im ≤ graphFun hε hε' w.re} := by
    intro v hv
    have h1 : v.im < graphFun hε hε' v.re := hv
    exact h1.le
  have hs2 : {z : ℂ | z.im < 0} ⊆ {z : ℂ | z.im ≤ 0} := by
    intro v hv
    have h1 : v.im < 0 := hv
    exact h1.le
  apply Subset.antisymm
  · refine IsPreconnected.subset_of_closure_inter_subset
      ((convex_halfSpace_im_lt 0).isPreconnected.image _ fun z hz =>
        (differentiableAt_cphi ε (le_of_lt hz)).continuousAt.continuousWithinAt)
      (isOpen_lt continuous_im ((continuous_graphFun hε hε').comp continuous_re))
      ⟨_, ⟨_, by simp, rfl⟩, hpt⟩ ?_
    rintro w ⟨h1, h2⟩
    have h3 : w.im ≤ graphFun hε hε' w.re := closure_minimal
      (t := {w : ℂ | w.im ≤ graphFun hε hε' w.re}) hs1
      (isClosed_le continuous_im ((continuous_graphFun hε hε').comp continuous_re)) h1
    exact lt_of_le_of_ne h3 (hdisj w h2)
  · refine (isPreconnected_below hε hε').subset_of_closure_inter_subset
      (isOpen_image_cphi hε hε') ⟨_, hpt, ⟨_, by simp, rfl⟩⟩ ?_
    rintro w ⟨h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := closure_minimal
      (image_mono hs2)
      (isClosed_image_cphi hε hε') h1
    have hz' : z.im ≤ 0 := hz
    rcases hz'.lt_or_eq with h | h
    · exact ⟨z, h, rfl⟩
    · have h3 : cphi ε z ∈ {w : ℂ | w.im = graphFun hε hε' w.re} := by
        rw [← hg]
        exact ⟨z.re, by change cphi ε (z.re : ℂ) = _; congr 1; exact Complex.ext rfl (by simp [h])⟩
      exact absurd h3 (ne_of_lt h2)

/-- The points of `Λ` lie below the curve `φ(ℝ)`. -/
theorem Deep.below {l : ℂ} (hl : Deep ε l) : l.im < graphFun hε hε' l.re := by
  have h : l ∈ cphi ε '' {z | z.im < 0} :=
    ⟨cpre ε l, cpre_im_neg hε hε' hl, (cpre_spec hε hε' hl).2⟩
  rw [image_cphi hε hε'] at h
  exact h

end

end HalfLine
