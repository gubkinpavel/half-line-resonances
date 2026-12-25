module

public import HalfLine.HormanderWeight

/-!
# The two sides of the weight of Section 5

The weight equals `2 √(1+y²)` in the upper half-plane and
`2 √(1+y²) + log(|b|² + δ) - log(1+δ) - A y` in the lower one, where `b` is analytic in a
neighbourhood of the closed lower half-plane. We compute the derivatives. The Laplacian of
`log(|b|² + δ)` is `4 δ |b'|² / (|b|² + δ)² ≥ 0`.
-/

@[expose] public section

noncomputable section

open Set Complex

namespace HalfLine

namespace Hormander

/-- The function `√(1+y²)`. -/
def rt (y : ℝ) : ℝ := √(1 + y ^ 2)

theorem rt_pos (y : ℝ) : 0 < rt y := Real.sqrt_pos.2 (by positivity)

theorem rt_sq (y : ℝ) : rt y ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)

theorem continuous_rt : Continuous rt := by unfold rt; fun_prop

theorem hasDerivAt_rt (y : ℝ) : HasDerivAt rt (y / rt y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  change 2 * y / (2 * rt y) = _
  rw [mul_div_mul_left _ _ two_ne_zero]

theorem hasDerivAt_two_rt (y : ℝ) : HasDerivAt (fun t => 2 * rt t) (2 * (y / rt y)) y :=
  (hasDerivAt_rt y).const_mul 2

theorem hasDerivAt_rt' (y : ℝ) : HasDerivAt (fun t => 2 * (t / rt t)) (2 / rt y ^ 3) y := by
  have h := ((hasDerivAt_id y).div (hasDerivAt_rt y) (rt_pos y).ne').const_mul 2
  refine h.congr_deriv ?_
  have h1 := (rt_pos y).ne'
  have h2 := rt_sq y
  simp only [id]
  field_simp
  linear_combination h2

theorem continuous_rt_deriv : Continuous fun y : ℝ => 2 * (y / rt y) :=
  continuous_const.mul (continuous_id.div continuous_rt fun y => (rt_pos y).ne')

theorem continuous_two_div_rt : Continuous fun y : ℝ => 2 / rt y ^ 3 :=
  continuous_const.div (continuous_rt.pow 3) fun y => pow_ne_zero _ (rt_pos y).ne'

/-- The upper side of the weight. -/
theorem sideWeight_upper : SideWeight (Ici 0) (fun p => 2 * rt p.2) (fun _ => 0)
    (fun p => 2 * (p.2 / rt p.2)) (fun _ => 0) (fun p => 2 / rt p.2 ^ 3) := by
  have h := continuous_rt
  refine ⟨?_, continuousOn_const, ?_, continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · exact (continuous_rt_deriv.comp continuous_snd).continuousOn
  · exact (continuous_two_div_rt.comp continuous_snd).continuousOn
  · intro x y _; exact hasDerivAt_const x (2 * rt y)
  · intro x y _; exact hasDerivAt_two_rt y
  · intro x y _; exact hasDerivAt_const _ _
  · intro x y _; exact hasDerivAt_rt' y

section Lower

variable (b b₁ b₂ : ℂ → ℂ) (A δ : ℝ)

/-- `|b|² + δ`. -/
def nd (p : ℝ × ℝ) : ℝ := (b (pt p)).re ^ 2 + (b (pt p)).im ^ 2 + δ

/-- The `x`-derivative of `|b|²`. -/
def nx (p : ℝ × ℝ) : ℝ :=
  2 * ((b (pt p)).re * (b₁ (pt p)).re + (b (pt p)).im * (b₁ (pt p)).im)

/-- The `y`-derivative of `|b|²`. -/
def ny (p : ℝ × ℝ) : ℝ :=
  2 * ((b (pt p)).im * (b₁ (pt p)).re - (b (pt p)).re * (b₁ (pt p)).im)

/-- The second `x`-derivative of `|b|²`. -/
def nxx (p : ℝ × ℝ) : ℝ :=
  2 * ((b₁ (pt p)).re ^ 2 + (b₁ (pt p)).im ^ 2 +
    ((b (pt p)).re * (b₂ (pt p)).re + (b (pt p)).im * (b₂ (pt p)).im))

/-- The second `y`-derivative of `|b|²`. -/
def nyy (p : ℝ × ℝ) : ℝ :=
  2 * ((b₁ (pt p)).re ^ 2 + (b₁ (pt p)).im ^ 2 -
    ((b (pt p)).re * (b₂ (pt p)).re + (b (pt p)).im * (b₂ (pt p)).im))

/-- The lower side of the weight. -/
def lw (p : ℝ × ℝ) : ℝ := 2 * rt p.2 + (Real.log (nd b δ p) - Real.log (1 + δ) - A * p.2)

/-- The `x`-derivative of `lw`. -/
def lwx (p : ℝ × ℝ) : ℝ := nx b b₁ p / nd b δ p

/-- The `y`-derivative of `lw`. -/
def lwy (p : ℝ × ℝ) : ℝ := 2 * (p.2 / rt p.2) + (ny b b₁ p / nd b δ p - A)

/-- The second `x`-derivative of `lw`. -/
def lwxx (p : ℝ × ℝ) : ℝ :=
  (nxx b b₁ b₂ p * nd b δ p - nx b b₁ p * nx b b₁ p) / nd b δ p ^ 2

/-- The second `y`-derivative of `lw`. -/
def lwyy (p : ℝ × ℝ) : ℝ :=
  2 / rt p.2 ^ 3 + (nyy b b₁ b₂ p * nd b δ p - ny b b₁ p * ny b b₁ p) / nd b δ p ^ 2

variable {b b₁ b₂ A δ}

theorem nd_pos (hδ : 0 < δ) (p : ℝ × ℝ) : 0 < nd b δ p := by unfold nd; positivity

/-- The Laplacian of the weight is at least `2 (1+y²)^{-3/2}`, formula (5.2). -/
theorem le_laplacian_lw (hδ : 0 < δ) (p : ℝ × ℝ) :
    2 / rt p.2 ^ 3 ≤ lwxx b b₁ b₂ δ p + lwyy b b₁ b₂ δ p := by
  have h1 : lwxx b b₁ b₂ δ p + lwyy b b₁ b₂ δ p = 2 / rt p.2 ^ 3 +
      4 * δ * ((b₁ (pt p)).re ^ 2 + (b₁ (pt p)).im ^ 2) / nd b δ p ^ 2 := by
    have h0 := (nd_pos (b := b) hδ p).ne'
    rw [lwxx, lwyy, add_left_comm, ← add_div]
    congr 2
    simp only [nxx, nyy, nx, ny, nd]
    ring
  rw [h1]
  have := nd_pos (b := b) hδ p
  linarith [show 0 ≤ 4 * δ * ((b₁ (pt p)).re ^ 2 + (b₁ (pt p)).im ^ 2) / nd b δ p ^ 2 by positivity]

theorem hasDerivAt_reim_fst {b b₁ : ℂ → ℂ} {x y : ℝ}
    (h : HasDerivAt b (b₁ (pt (x, y))) (pt (x, y))) :
    HasDerivAt (fun t => (b (pt (t, y))).re) (b₁ (pt (x, y))).re x ∧
      HasDerivAt (fun t => (b (pt (t, y))).im) (b₁ (pt (x, y))).im x := by
  have h1 := h.comp x (hasDerivAt_pt_fst x y)
  rw [mul_one] at h1
  exact ⟨reCLM.hasFDerivAt.comp_hasDerivAt x h1, imCLM.hasFDerivAt.comp_hasDerivAt x h1⟩

theorem hasDerivAt_reim_snd {b b₁ : ℂ → ℂ} {x y : ℝ}
    (h : HasDerivAt b (b₁ (pt (x, y))) (pt (x, y))) :
    HasDerivAt (fun t => (b (pt (x, t))).re) (-(b₁ (pt (x, y))).im) y ∧
      HasDerivAt (fun t => (b (pt (x, t))).im) (b₁ (pt (x, y))).re y := by
  have h1 := h.comp y (hasDerivAt_pt_snd x y)
  constructor
  · exact (reCLM.hasFDerivAt.comp_hasDerivAt y h1).congr_deriv (by simp)
  · exact (imCLM.hasFDerivAt.comp_hasDerivAt y h1).congr_deriv (by simp)

/-- The lower side of the weight. -/
theorem sideWeight_lower (hδ : 0 < δ) (h1 : ∀ z : ℂ, z.im ≤ 0 → HasDerivAt b (b₁ z) z)
    (h2 : ∀ z : ℂ, z.im ≤ 0 → HasDerivAt b₁ (b₂ z) z) (h3 : ContinuousOn b₂ {z | z.im ≤ 0}) :
    SideWeight (Iic 0) (lw b A δ) (lwx b b₁ δ) (lwy b b₁ A δ) (lwxx b b₁ b₂ δ)
      (lwyy b b₁ b₂ δ) := by
  have hr := continuous_rt
  have hn0 := fun p => (nd_pos (b := b) hδ p).ne'
  have hm : MapsTo pt {p | p.2 ∈ Iic (0 : ℝ)} {z | z.im ≤ 0} := fun p hp => hp
  have c0 : ContinuousOn (fun p => b (pt p)) {p | p.2 ∈ Iic (0 : ℝ)} :=
    ContinuousOn.comp (fun z hz => (h1 z hz).continuousAt.continuousWithinAt)
      continuous_pt.continuousOn hm
  have c1 : ContinuousOn (fun p => b₁ (pt p)) {p | p.2 ∈ Iic (0 : ℝ)} :=
    ContinuousOn.comp (fun z hz => (h2 z hz).continuousAt.continuousWithinAt)
      continuous_pt.continuousOn hm
  have c2 : ContinuousOn (fun p => b₂ (pt p)) {p | p.2 ∈ Iic (0 : ℝ)} :=
    h3.comp continuous_pt.continuousOn hm
  have r : ∀ {g : ℝ × ℝ → ℂ} {s : Set (ℝ × ℝ)}, ContinuousOn g s →
      ContinuousOn (fun p => (g p).re) s := fun h => continuous_re.comp_continuousOn h
  have i : ∀ {g : ℝ × ℝ → ℂ} {s : Set (ℝ × ℝ)}, ContinuousOn g s →
      ContinuousOn (fun p => (g p).im) s := fun h => continuous_im.comp_continuousOn h
  have r0 := r c0; have i0 := i c0; have r1 := r c1; have i1 := i c1; have r2 := r c2
  have i2 := i c2
  have cn : ContinuousOn (nd b δ) {p | p.2 ∈ Iic (0 : ℝ)} := by unfold nd; fun_prop
  have cnx : ContinuousOn (nx b b₁) {p | p.2 ∈ Iic (0 : ℝ)} := by unfold nx; fun_prop
  have cny : ContinuousOn (ny b b₁) {p | p.2 ∈ Iic (0 : ℝ)} := by unfold ny; fun_prop
  have cnxx : ContinuousOn (nxx b b₁ b₂) {p | p.2 ∈ Iic (0 : ℝ)} := by unfold nxx; fun_prop
  have cnyy : ContinuousOn (nyy b b₁ b₂) {p | p.2 ∈ Iic (0 : ℝ)} := by unfold nyy; fun_prop
  have hint : ∀ {x y : ℝ}, y ∈ interior (Iic (0 : ℝ)) → (pt (x, y)).im ≤ 0 := fun hy =>
    interior_subset hy
  have dnx : ∀ x, ∀ y ∈ interior (Iic (0 : ℝ)),
      HasDerivAt (fun t => nd b δ (t, y)) (nx b b₁ (x, y)) x := fun x y hy => by
    obtain ⟨e1, e2⟩ := hasDerivAt_reim_fst (h1 _ (hint hy))
    refine (((e1.pow 2).add (e2.pow 2)).add_const δ).congr_deriv ?_
    simp only [nx]; push_cast; ring
  have dny : ∀ x, ∀ y ∈ interior (Iic (0 : ℝ)),
      HasDerivAt (fun t => nd b δ (x, t)) (ny b b₁ (x, y)) y := fun x y hy => by
    obtain ⟨e1, e2⟩ := hasDerivAt_reim_snd (h1 _ (hint hy))
    refine (((e1.pow 2).add (e2.pow 2)).add_const δ).congr_deriv ?_
    simp only [ny]; push_cast; ring
  have dnxx : ∀ x, ∀ y ∈ interior (Iic (0 : ℝ)),
      HasDerivAt (fun t => nx b b₁ (t, y)) (nxx b b₁ b₂ (x, y)) x := fun x y hy => by
    obtain ⟨e1, e2⟩ := hasDerivAt_reim_fst (h1 _ (hint hy))
    obtain ⟨e3, e4⟩ := hasDerivAt_reim_fst (h2 _ (hint hy))
    refine (((e1.mul e3).add (e2.mul e4)).const_mul 2).congr_deriv ?_
    simp only [nxx]; ring
  have dnyy : ∀ x, ∀ y ∈ interior (Iic (0 : ℝ)),
      HasDerivAt (fun t => ny b b₁ (x, t)) (nyy b b₁ b₂ (x, y)) y := fun x y hy => by
    obtain ⟨e1, e2⟩ := hasDerivAt_reim_snd (h1 _ (hint hy))
    obtain ⟨e3, e4⟩ := hasDerivAt_reim_snd (h2 _ (hint hy))
    refine (((e2.mul e3).sub (e1.mul e4)).const_mul 2).congr_deriv ?_
    simp only [nyy]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lw; exact ContinuousOn.add (Continuous.continuousOn (by fun_prop))
      (((cn.log fun p _ => hn0 p).sub continuousOn_const).sub (by fun_prop))
  · unfold lwx; exact cnx.div cn fun p _ => hn0 p
  · unfold lwy
    exact ContinuousOn.add (continuous_rt_deriv.comp continuous_snd).continuousOn
      ((cny.div cn fun p _ => hn0 p).sub continuousOn_const)
  · unfold lwxx
    exact ((cnxx.mul cn).sub (cnx.mul cnx)).div (cn.pow 2) fun p _ => pow_ne_zero _ (hn0 p)
  · unfold lwyy
    exact ContinuousOn.add
      (continuous_two_div_rt.comp continuous_snd).continuousOn
      (((cnyy.mul cn).sub (cny.mul cny)).div (cn.pow 2) fun p _ => pow_ne_zero _ (hn0 p))
  · intro x y hy
    exact ((((dnx x y hy).log (hn0 _)).sub_const (Real.log (1 + δ))).sub_const (A * y)).const_add
      (2 * rt y)
  · intro x y hy
    refine ((hasDerivAt_two_rt y).add ((((dny x y hy).log (hn0 _)).sub_const _).sub
      ((hasDerivAt_id y).const_mul A))).congr_deriv ?_
    simp only [lwy, mul_one]
  · intro x y hy
    exact (dnxx x y hy).div (dnx x y hy) (hn0 _)
  · intro x y hy
    exact (hasDerivAt_rt' y).add
      (((dnyy x y hy).div (dny x y hy) (hn0 _)).sub_const A)

end Lower

end Hormander

end HalfLine
