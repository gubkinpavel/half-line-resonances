module

public import HalfLine.Defs

/-!
# Integration by parts in a half-plane

The divergence theorem for functions of two real variables that vanish outside a box and are
smooth up to the boundary of the half-plane `{y > 0}` or `{y < 0}`. It is used in the proof of
Hörmander's estimate, where the weight has a jump of the normal derivative on the real line.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace HalfLine

namespace Hormander

/-- `P` vanishes outside the box `(-R,R)²`. -/
def BoxSupp (R : ℝ) (P : ℝ × ℝ → ℝ) : Prop := ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → P p = 0

theorem integrableOn_upper {P : ℝ × ℝ → ℝ} {R : ℝ} (hc : ContinuousOn P {p | 0 ≤ p.2})
    (hs : BoxSupp R P) : IntegrableOn P {p | 0 < p.2} := by
  have hK : IsCompact (Icc (-R) R ×ˢ Icc 0 R) := isCompact_Icc.prod isCompact_Icc
  have h1 : IntegrableOn P (Icc (-R) R ×ˢ Icc 0 R) :=
    (hc.mono fun p (hp : p ∈ Icc (-R) R ×ˢ Icc 0 R) => hp.2.1).integrableOn_compact hK
  refine h1.of_forall_sdiff_eq_zero (measurableSet_lt measurable_const measurable_snd) ?_
  rintro p ⟨hp, hp'⟩
  apply hs
  by_contra! h
  exact hp' ⟨⟨(abs_lt.1 h.1).1.le, (abs_lt.1 h.1).2.le⟩, ⟨le_of_lt hp, (abs_lt.1 h.2).2.le⟩⟩

theorem volume_restrict_upper :
    (volume : Measure (ℝ × ℝ)).restrict {p | 0 < p.2} =
      (volume : Measure ℝ).prod (volume.restrict (Ioi 0)) := by
  have : {p : ℝ × ℝ | 0 < p.2} = univ ×ˢ Ioi 0 := by ext p; simp
  rw [this, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem integral_upper_dx {P Px : ℝ × ℝ → ℝ} {R : ℝ} (cPx : ContinuousOn Px {p | 0 ≤ p.2})
    (sP : BoxSupp R P) (sPx : BoxSupp R Px)
    (hP : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => P (t, y)) (Px (x, y)) x) :
    ∫ p in {p : ℝ × ℝ | 0 < p.2}, Px p = 0 := by
  have hi := integrableOn_upper cPx sPx
  rw [IntegrableOn, volume_restrict_upper] at hi
  rw [volume_restrict_upper, integral_prod_symm _ hi]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hz : ∀ x : ℝ, x ∉ Icc (-R) R → P (x, y) = 0 := fun x hx => sP _ (Or.inl (by
    by_contra! h; exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩))
  have hz' : ∀ x : ℝ, x ∉ Icc (-R) R → Px (x, y) = 0 := fun x hx => sPx _ (Or.inl (by
    by_contra! h; exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩))
  have c1 : Continuous fun x : ℝ => P (x, y) :=
    continuous_iff_continuousAt.2 fun x => (hP x y hy).continuousAt
  have c2 : Continuous fun x : ℝ => Px (x, y) :=
    cPx.comp_continuous (by fun_prop) fun x => le_of_lt hy
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun x => hP x y hy)
    (c2.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hz'))
    (c1.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hz))

theorem integral_upper_dy {Q Qy : ℝ × ℝ → ℝ} {R : ℝ} (cQ : ContinuousOn Q {p | 0 ≤ p.2})
    (cQy : ContinuousOn Qy {p | 0 ≤ p.2}) (sQ : BoxSupp R Q) (sQy : BoxSupp R Qy)
    (hQ : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => Q (x, t)) (Qy (x, y)) y) :
    ∫ p in {p : ℝ × ℝ | 0 < p.2}, Qy p = -∫ x, Q (x, 0) := by
  have hi := integrableOn_upper cQy sQy
  rw [IntegrableOn, volume_restrict_upper] at hi
  rw [volume_restrict_upper, integral_prod _ hi, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with x hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := fun t => Q (x, t))
    (f' := fun t => Qy (x, t)) (m := 0) ?_ (fun y hy => hQ x y hy) hx ?_
  · simpa using h
  · exact cQ.comp (t := {p | 0 ≤ p.2}) (f := fun t : ℝ => (x, t)) (s := Ici 0) (by fun_prop)
      (fun t ht => ht) 0 self_mem_Ici
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with t ht
    exact (sQ _ (Or.inr (ht.trans (le_abs_self _)))).symm

/-- The divergence theorem in the upper half-plane. -/
theorem integral_upper {P Q Px Qy : ℝ × ℝ → ℝ} {R : ℝ}
    (cPx : ContinuousOn Px {p | 0 ≤ p.2}) (cQ : ContinuousOn Q {p | 0 ≤ p.2})
    (cQy : ContinuousOn Qy {p | 0 ≤ p.2}) (sP : BoxSupp R P) (sPx : BoxSupp R Px)
    (sQ : BoxSupp R Q) (sQy : BoxSupp R Qy)
    (hP : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => P (t, y)) (Px (x, y)) x)
    (hQ : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => Q (x, t)) (Qy (x, y)) y) :
    ∫ p in {p : ℝ × ℝ | 0 < p.2}, (Px p + Qy p) = -∫ x, Q (x, 0) := by
  rw [integral_add (integrableOn_upper cPx sPx) (integrableOn_upper cQy sQy),
    integral_upper_dx cPx sP sPx hP, integral_upper_dy cQ cQy sQ sQy hQ, zero_add]

/-- The reflection `(x,y) ↦ (x,-y)`. -/
def refl (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

theorem continuous_refl : Continuous refl := by unfold refl; fun_prop

theorem measurePreserving_refl : MeasurePreserving refl := by
  have : refl = Prod.map id Neg.neg := rfl
  rw [this, Measure.volume_eq_prod]
  exact (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)

theorem measurableEmbedding_refl : MeasurableEmbedding refl :=
  (MeasurableEquiv.prodCongr (.refl ℝ) (.neg ℝ)).measurableEmbedding

theorem setIntegral_refl (g : ℝ × ℝ → ℝ) :
    ∫ p in {p : ℝ × ℝ | 0 < p.2}, g (refl p) = ∫ p in {p : ℝ × ℝ | p.2 < 0}, g p := by
  have h : {p : ℝ × ℝ | 0 < p.2} = refl ⁻¹' {p | p.2 < 0} := by ext p; simp [refl]
  rw [h, measurePreserving_refl.setIntegral_preimage_emb measurableEmbedding_refl]

theorem BoxSupp.refl {P : ℝ × ℝ → ℝ} {R : ℝ} (h : BoxSupp R P) :
    BoxSupp R fun p => P (Hormander.refl p) := fun p hp => h _ (by simpa [Hormander.refl] using hp)

theorem continuousOn_refl {P : ℝ × ℝ → ℝ} (h : ContinuousOn P {p | p.2 ≤ 0}) :
    ContinuousOn (fun p => P (refl p)) {p | 0 ≤ p.2} :=
  h.comp continuous_refl.continuousOn fun p hp => by
    change -p.2 ≤ 0
    exact neg_nonpos.2 hp

theorem integrableOn_lower {P : ℝ × ℝ → ℝ} {R : ℝ} (hc : ContinuousOn P {p | p.2 ≤ 0})
    (hs : BoxSupp R P) : IntegrableOn P {p | p.2 < 0} := by
  have h := integrableOn_upper (continuousOn_refl hc) hs.refl
  rw [← measurePreserving_refl.integrableOn_comp_preimage measurableEmbedding_refl]
  have h' : refl ⁻¹' {p | p.2 < 0} = {p : ℝ × ℝ | 0 < p.2} := by ext p; simp [refl]
  rw [h']; exact h

/-- The divergence theorem in the lower half-plane. -/
theorem integral_lower {P Q Px Qy : ℝ × ℝ → ℝ} {R : ℝ}
    (cPx : ContinuousOn Px {p | p.2 ≤ 0}) (cQ : ContinuousOn Q {p | p.2 ≤ 0})
    (cQy : ContinuousOn Qy {p | p.2 ≤ 0}) (sP : BoxSupp R P) (sPx : BoxSupp R Px)
    (sQ : BoxSupp R Q) (sQy : BoxSupp R Qy)
    (hP : ∀ x y : ℝ, y < 0 → HasDerivAt (fun t => P (t, y)) (Px (x, y)) x)
    (hQ : ∀ x y : ℝ, y < 0 → HasDerivAt (fun t => Q (x, t)) (Qy (x, y)) y) :
    ∫ p in {p : ℝ × ℝ | p.2 < 0}, (Px p + Qy p) = ∫ x, Q (x, 0) := by
  have h := integral_upper (P := fun p => P (refl p)) (Q := fun p => -Q (refl p))
    (Px := fun p => Px (refl p)) (Qy := fun p => Qy (refl p)) (R := R)
    (continuousOn_refl cPx) (continuousOn_refl cQ).neg (continuousOn_refl cQy) sP.refl sPx.refl
    (fun p hp => by simp [sQ.refl p hp]) sQy.refl
    (fun x y hy => hP x (-y) (by linarith))
    (fun x y hy => by
      have h := ((hQ x (-y) (by linarith)).scomp y (hasDerivAt_neg y)).neg
      rw [neg_smul, one_smul, neg_neg] at h
      exact h)
  rw [← setIntegral_refl fun p => Px p + Qy p, h, ← integral_neg]
  simp [refl]

end Hormander

end HalfLine
