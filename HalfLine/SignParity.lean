module

public import HalfLine.EntireZeros
public import HalfLine.Divide
public import HalfLine.Defs

/-!
# The sign condition (A.1) and the parity condition

Let `F` be an entire function, real on the imaginary axis, with simple zeros `iκ`, `κ ∈ K`, in the
upper half-plane, a zero of order `m` at the origin and the zeros `S` in the lower half-plane. We
follow the sign of `F(it)` as `t` decreases, as in the proof of Theorem A.1 of the manuscript, and show
that (A.1) is equivalent to the first condition of that theorem (`sign_iff_parity`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace HalfLine

/-- A symmetric function is real on the imaginary axis. -/
theorem ofReal_re_axis {g : ℂ → ℂ} (hs : ∀ k, g (-conj k) = conj (g k)) (y : ℝ) :
    ((g (y * I)).re : ℂ) = g (y * I) := by
  have := hs (y * I)
  rw [show -conj (y * I : ℂ) = y * I by simp] at this
  exact conj_eq_iff_re.1 this.symm

/-- The sign of a real polynomial-like product: `(y - t)^n` for `t` in a finite set. -/
theorem sign_prod (Z : Finset ℝ) (n : ℝ → ℕ) {y : ℝ} (hy : ∀ t ∈ Z, n t ≠ 0 → y ≠ t) :
    0 < (-1) ^ (∑ t ∈ Z with y < t, n t) * ∏ t ∈ Z, (y - t) ^ n t := by
  rw [Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun t ht => ?_
  by_cases hn : n t = 0
  · simp [hn]
  have h0 := hy t ht hn
  split_ifs with h
  · rw [← mul_pow]; exact pow_pos (by linarith) _
  · rw [pow_zero, one_mul]
    exact pow_pos (sub_pos.2 (lt_of_le_of_ne (not_lt.1 h) h0.symm)) _

/-- The sign of an entire function, real on the imaginary axis, in terms of its zeros. -/
theorem sign_axis {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hs : ∀ k, f (-conj k) = conj (f k))
    (hord : ∀ z, analyticOrderAt f z ≠ ⊤) (Z : Finset ℝ) {y₁ y₂ : ℝ} (h12 : y₁ ≤ y₂)
    (hZ : ∀ t : ℝ, t ∈ Icc y₁ y₂ → f (t * I) = 0 → t ∈ Z)
    (h1 : f (y₁ * I) ≠ 0) (h2 : f (y₂ * I) ≠ 0) :
    0 < (-1) ^ (∑ t ∈ Z with t ∈ Ioo y₁ y₂, (analyticOrderAt f (t * I)).toNat) *
      ((f (y₁ * I)).re * (f (y₂ * I)).re) := by
  classical
  set n : ℝ → ℕ := fun t => (analyticOrderAt f (t * I)).toNat
  set e : ℝ ↪ ℂ := ⟨fun t => (t : ℂ) * I, fun a b h => by simpa using h⟩
  obtain ⟨g, dg, hg0, hg⟩ := exists_divide hf (Z.map e) hord
  -- values on the axis
  set N := ∑ t ∈ Z, n t
  have hval : ∀ y : ℝ, f (y * I) = I ^ N * (((∏ t ∈ Z, (y - t) ^ n t : ℝ)) : ℂ) * g (y * I) := by
    intro y
    rw [hg, Finset.prod_map]
    congr 1
    rw [ofReal_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    change ((y : ℂ) * I - (t : ℂ) * I) ^ n t = _
    push_cast
    rw [← mul_pow]; congr 1; ring
  set G : ℝ → ℝ := fun y => (I ^ N * g (y * I)).re
  have hGc : Continuous G := by have := dg.continuous; fun_prop
  have hGr : ∀ y : ℝ, ((G y : ℝ) : ℂ) = I ^ N * g (y * I) := by
    -- first away from the zeros, then by continuity
    have hd : Dense ((Z : Set ℝ)ᶜ) := Z.finite_toSet.countable.dense_compl ℝ
    have : (fun y : ℝ => ((G y : ℝ) : ℂ)) = fun y : ℝ => I ^ N * g (y * I) := by
      refine Continuous.ext_on hd (by fun_prop) (by have := dg.continuous; fun_prop) fun y hy => ?_
      set p := ∏ t ∈ Z, (y - t) ^ n t
      have hp : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun t ht =>
        pow_ne_zero _ (sub_ne_zero.2 (by rintro rfl; exact hy ht))
      have h3 := ofReal_re_axis hs y
      have h4 : I ^ N * g (y * I) = (((f (y * I)).re / p : ℝ) : ℂ) := by
        rw [ofReal_div, h3, hval]
        have : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
        change _ = I ^ N * ((p : ℝ) : ℂ) * g (y * I) / _
        field_simp
      simp only [G]; rw [h4, ofReal_re]
    exact fun y => congrFun this y
  have hre : ∀ y : ℝ, (f (y * I)).re = (∏ t ∈ Z, (y - t) ^ n t) * G y := fun y => by
    have : f (y * I) = (((∏ t ∈ Z, (y - t) ^ n t) * G y : ℝ) : ℂ) := by
      rw [ofReal_mul, hGr, hval]; ring
    rw [this, ofReal_re]
  have hGne : ∀ y ∈ Icc y₁ y₂, G y ≠ 0 := fun y hy h0 => by
    have h3 : g (y * I) = 0 := by
      have := hGr y
      rw [h0, ofReal_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ I_ne_zero)
    have h4 : f (y * I) = 0 := by rw [hg, h3, mul_zero]
    exact hg0 _ (Finset.mem_map_of_mem e (hZ y hy h4)) h3
  -- constant sign of `G`
  have hG : 0 < G y₁ * G y₂ := by
    by_contra h
    have h3 : (0 : ℝ) ∈ uIcc (G y₁) (G y₂) := by
      rw [mem_uIcc]
      rcases le_total (G y₁) 0 with h4 | h4
      · left; refine ⟨h4, ?_⟩
        by_contra h5
        exact h (mul_pos_of_neg_of_neg (lt_of_le_of_ne h4 (hGne y₁ ⟨le_rfl, h12⟩)) (not_le.1 h5))
      · right; refine ⟨?_, h4⟩
        by_contra h5
        exact h (mul_pos (lt_of_le_of_ne h4 (hGne y₁ ⟨le_rfl, h12⟩).symm) (not_le.1 h5))
    obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hGc.continuousOn h3
    rw [uIcc_of_le h12] at hy
    exact hGne y hy hy0
  have hn0 : ∀ t, n t ≠ 0 → f (t * I) = 0 := fun t ht => by
    by_contra h3
    exact ht (by simp only [n]; rw [(hf.analyticAt _).analyticOrderAt_eq_zero.2 h3]; rfl)
  have s1 := sign_prod Z n (y := y₁) fun t _ hn h => h1 (h ▸ hn0 t hn)
  have s2 := sign_prod Z n (y := y₂) fun t _ hn h => h2 (h ▸ hn0 t hn)
  have hsum : ∑ t ∈ Z with y₁ < t, n t =
      ∑ t ∈ Z with t ∈ Ioo y₁ y₂, n t + ∑ t ∈ Z with y₂ < t, n t := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy t y₂ with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h
      have : n t = 0 := by by_contra h3; exact h2 (hn0 t h3)
      simp [this]
    · simp [h, not_lt.2 h.le, h12.trans_lt h]
  rw [hsum, pow_add] at s1
  rw [hre, hre]
  set A := ∑ t ∈ Z with t ∈ Ioo y₁ y₂, n t
  set B := ∑ t ∈ Z with y₂ < t, n t
  have hB : ((-1 : ℝ) ^ B) * (-1) ^ B = 1 := by rw [← mul_pow]; simp
  have h3 := mul_pos (mul_pos s1 s2) hG
  calc 0 < _ := h3
    _ = ((-1 : ℝ) ^ B * (-1) ^ B) * ((-1) ^ A *
        ((∏ t ∈ Z, (y₁ - t) ^ n t) * G y₁ * ((∏ t ∈ Z, (y₂ - t) ^ n t) * G y₂))) := by ring
    _ = _ := by rw [hB, one_mul]

/-- The order of the zero of `f` at `it`. -/
def axisOrder (f : ℂ → ℂ) (t : ℝ) : ℕ := (analyticOrderAt f (t * I)).toNat

/-- `sign_axis` with the total number of zeros between the two points. -/
theorem sign_axis_finsum {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hs : ∀ k, f (-conj k) = conj (f k)) {y₁ y₂ : ℝ} (h12 : y₁ ≤ y₂)
    (h1 : f (y₁ * I) ≠ 0) (h2 : f (y₂ * I) ≠ 0) :
    0 < (-1) ^ (∑ᶠ t ∈ Ioo y₁ y₂, axisOrder f t) * ((f (y₁ * I)).re * (f (y₂ * I)).re) := by
  have hf0 : f ≠ 0 := fun h => h1 (congrFun h _)
  have hord : ∀ z, analyticOrderAt f z ≠ ⊤ := fun z h =>
    hf0 ((hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq (g := 0)
      (fun _ _ => analyticAt_const) (z₀ := z) (analyticOrderAt_eq_top.1 h))
  have hinj : Function.Injective fun t : ℝ => (t * I : ℂ) := fun a b h => by simpa using h
  have hc : Continuous fun t : ℝ => (t * I : ℂ) := by fun_prop
  have hfin : {t : ℝ | t ∈ Icc y₁ y₂ ∧ f (t * I) = 0}.Finite := by
    refine ((finite_zeros_of_entire hf hf0 ((isCompact_Icc (a := y₁) (b := y₂)).image hc)).preimage
      hinj.injOn).subset fun t ht => ⟨⟨t, ht.1, rfl⟩, ht.2⟩
  have h3 := sign_axis hf hs hord hfin.toFinset h12 (fun t ht h0 => by simpa using ⟨ht, h0⟩) h1 h2
  convert h3 using 3
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext t
  simp only [mem_inter_iff, Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq,
    Function.mem_support]
  refine ⟨fun h => ⟨⟨⟨Ioo_subset_Icc_self h.1, ?_⟩, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  by_contra h0
  refine h.2 ?_
  rw [axisOrder, (hf.analyticAt _).analyticOrderAt_eq_zero.2 h0]; rfl

/-- The number of points of `S` on a segment as a number of zeros. -/
theorem axisCount_eq_finsum {f : ℂ → ℂ} {S : ℂ → ℕ}
    (hS : ∀ z : ℂ, z.im < 0 → analyticOrderAt f z = S z) {a b : ℝ} (ha : 0 ≤ a) :
    axisCount S a b = ∑ᶠ t ∈ Ioo (-b) (-a), axisOrder f t := by
  refine finsum_mem_eq_of_bijOn (fun t => -t) ⟨fun t ht => ?_, neg_injective.injOn, fun t ht => ?_⟩
    fun t ht => ?_
  · exact ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
  · exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_neg t⟩
  · rw [axisOrder, hS _ (by simpa using ha.trans_lt ht.1)]
    simp

/-- The function `F` in the first part of the proof of Theorem A.1. -/
structure AxisData (F : ℂ → ℂ) (S : ℂ → ℕ) (K : Finset ℝ) (m : ℕ) : Prop where
  diff : Differentiable ℂ F
  symm : ∀ z, F (-conj z) = conj (F z)
  low : ∀ z : ℂ, z.im < 0 → analyticOrderAt F z = S z
  zero : analyticOrderAt F 0 = m
  pos : ∀ κ ∈ K, 0 < κ
  up : ∀ z : ℂ, 0 < z.im → F z = 0 → ∃ κ ∈ K, z = κ * I
  simple : ∀ κ ∈ K, analyticOrderAt F (κ * I) = 1
  large : ∃ Y : ℝ, 0 < Y ∧ (∀ κ ∈ K, κ < Y) ∧ 0 < (F (Y * I)).re

namespace AxisData

variable {F : ℂ → ℂ} {S : ℂ → ℕ} {K : Finset ℝ} {m : ℕ}

theorem re_ne_zero_iff (h : AxisData F S K m) {κ : ℝ} (hκ : 0 < κ) :
    (F (-(κ * I))).re ≠ 0 ↔ S (-(κ * I)) = 0 := by
  have h1 := ofReal_re_axis h.symm (-κ)
  rw [show (((-κ : ℝ) : ℂ) * I) = -(κ * I) by push_cast; ring] at h1
  have h2 := (h.diff.analyticAt (-(κ * I))).analyticOrderAt_eq_zero
  rw [h.low _ (by simpa using hκ), ← h1, ofReal_ne_zero] at h2
  rw [← h2]; norm_cast

/-- The signs of `F` at two points of the negative imaginary axis. -/
theorem sign_low (h : AxisData F S K m) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h1 : (F (-(a * I))).re ≠ 0) (h2 : (F (-(b * I))).re ≠ 0) :
    0 < (-1) ^ axisCount S a b * ((F (-(b * I))).re * (F (-(a * I))).re) := by
  have e : ∀ κ : ℝ, (((-κ : ℝ) : ℂ) * I) = -(κ * I) := fun κ => by push_cast; ring
  have h3 := sign_axis_finsum h.diff h.symm (neg_lt_neg hab).le
    (by rw [e]; exact fun h0 => h2 (by rw [h0, zero_re]))
    (by rw [e]; exact fun h0 => h1 (by rw [h0, zero_re]))
  rwa [← axisCount_eq_finsum h.low ha.le, e, e] at h3

/-- The number of zeros from `-iκ` to a point above all zeros. -/
theorem finsum_axisOrder (h : AxisData F S K m) {κ Y : ℝ} (hκ : 0 < κ) (hY0 : 0 < Y)
    (hY : ∀ κ ∈ K, κ < Y) (hF : F ≠ 0) :
    ∑ᶠ t ∈ Ioo (-κ) Y, axisOrder F t = axisCount S 0 κ + m + K.card := by
  have hn0 : ∀ t : ℝ, axisOrder F t ≠ 0 → F (t * I) = 0 := fun t ht => by
    by_contra h0
    exact ht (by rw [axisOrder, (h.diff.analyticAt _).analyticOrderAt_eq_zero.2 h0]; rfl)
  have hfin : ∀ a b : ℝ, (Ioo a b ∩ Function.support (axisOrder F)).Finite := fun a b => by
    have hinj : Function.Injective fun t : ℝ => (t * I : ℂ) := fun a b h => by simpa using h
    have hc : Continuous fun t : ℝ => (t * I : ℂ) := by fun_prop
    exact ((finite_zeros_of_entire h.diff hF ((isCompact_Icc (a := a) (b := b)).image hc)).preimage
      hinj.injOn).subset fun t ht => ⟨⟨t, Ioo_subset_Icc_self ht.1, rfl⟩, hn0 t ht.2⟩
  have e1 : Ioo (-κ) Y = (Ioo (-κ) 0 ∪ {0}) ∪ Ioo 0 Y := by
    ext t
    simp only [mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · intro ht
      rcases lt_trichotomy t 0 with h1 | h1 | h1
      · exact .inl (.inl ⟨ht.1, h1⟩)
      · exact .inl (.inr h1)
      · exact .inr ⟨h1, ht.2⟩
    · rintro ((ht | ht) | ht)
      · exact ⟨ht.1, ht.2.trans hY0⟩
      · rw [ht]; exact ⟨by linarith, hY0⟩
      · exact ⟨by linarith [ht.1], ht.2⟩
  have d1 : Disjoint (Ioo (-κ) 0 ∪ {0}) (Ioo 0 Y) := by
    rw [Set.disjoint_left]
    rintro t (ht | ht) ht'
    · exact lt_asymm ht.2 ht'.1
    · rw [mem_singleton_iff.1 ht] at ht'; exact lt_irrefl _ ht'.1
  have d2 : Disjoint (Ioo (-κ) 0) ({0} : Set ℝ) := by
    rw [Set.disjoint_singleton_right]; exact fun ht => lt_irrefl _ ht.2
  rw [e1, finsum_mem_union' d1 (by
      rw [union_inter_distrib_right]
      exact (hfin _ _).union ((finite_singleton _).subset inter_subset_left)) (hfin _ _),
    finsum_mem_union' d2 (hfin _ _) ((finite_singleton _).subset inter_subset_left),
    finsum_mem_singleton]
  congr 1
  · congr 1
    · rw [axisCount_eq_finsum h.low le_rfl, neg_zero]
    · rw [axisOrder, ofReal_zero, zero_mul, h.zero]; rfl
  · rw [finsum_mem_eq_sum_of_inter_support_eq (t := K) _ ?_, Finset.card_eq_sum_ones]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [axisOrder, h.simple t ht]; rfl
    · ext t
      simp only [mem_inter_iff, Finset.mem_coe, Function.mem_support]
      refine ⟨fun ht => ⟨?_, ht.2⟩, fun ht => ⟨⟨h.pos t ht.1, hY t ht.1⟩, ht.2⟩⟩
      obtain ⟨κ', hκ', e⟩ := h.up (t * I) (by simpa using ht.1.1) (hn0 t ht.2)
      have : t = κ' := by simpa using e
      rwa [this]

/-- The sign of `F` at a point of the negative imaginary axis. -/
theorem sign_first (h : AxisData F S K m) {κ : ℝ} (hκ : 0 < κ) (h1 : (F (-(κ * I))).re ≠ 0) :
    0 < (-1) ^ (axisCount S 0 κ + m + K.card) * (F (-(κ * I))).re := by
  obtain ⟨Y, hY0, hY, hFY⟩ := h.large
  have e : (((-κ : ℝ) : ℂ) * I) = -(κ * I) := by push_cast; ring
  have hF : F ≠ 0 := fun h0 => by rw [h0] at hFY; simp at hFY
  have h3 := sign_axis_finsum h.diff h.symm (y₁ := -κ) (y₂ := Y) (by linarith)
    (by rw [e]; exact fun h0 => h1 (by rw [h0, zero_re]))
    fun h0 => by rw [h0, zero_re] at hFY; exact lt_irrefl _ hFY
  rw [h.finsum_axisOrder hκ hY0 hY hF, e, ← mul_assoc] at h3
  exact (pos_iff_pos_of_mul_pos h3).2 hFY

end AxisData

theorem odd_of_sign {n c : ℕ} {x y : ℝ} (h : 0 < (-1) ^ n * (x * y)) (hx : 0 < (-1) ^ c * x)
    (hy : 0 < (-1) ^ (c + 1) * y) : Odd n := by
  by_contra hn
  rw [(Nat.not_odd_iff_even.1 hn).neg_one_pow, one_mul] at h
  have h1 := mul_pos hx hy
  have h2 : ((-1 : ℝ) ^ c * x) * ((-1) ^ (c + 1) * y) = -(((-1) ^ c * (-1) ^ c) * (x * y)) := by
    rw [pow_succ]; ring
  rw [h2, ← mul_pow] at h1
  norm_num at h1
  linarith

theorem sign_of_odd {n c : ℕ} {x y : ℝ} (h : 0 < (-1) ^ n * (x * y)) (hn : Odd n)
    (hy : 0 < (-1) ^ (c + 1) * y) : 0 < (-1) ^ c * x := by
  rw [hn.neg_one_pow] at h
  have h2 : ((-1 : ℝ) ^ c * x) * ((-1) ^ (c + 1) * y) = -(((-1) ^ c * (-1) ^ c) * (x * y)) := by
    rw [pow_succ]; ring
  rw [← mul_pow] at h2
  norm_num at h2
  exact (pos_iff_pos_of_mul_pos (by rw [h2]; linarith)).2 hy

theorem even_iff_sign {n c : ℕ} {x : ℝ} (h : 0 < (-1) ^ (n + c) * x) :
    0 < (-1) ^ c * x ↔ Even n := by
  rw [pow_add, mul_assoc] at h
  constructor
  · intro h1
    by_contra hn
    rw [(Nat.not_even_iff_odd.1 hn).neg_one_pow] at h; linarith
  · intro hn
    rwa [hn.neg_one_pow, one_mul] at h

section Count

variable {K : Finset ℝ}

theorem card_filter_neighbour {κ' κ : ℝ} (hκ' : κ' ∈ K) (hlt : κ' < κ)
    (hn : ∀ t ∈ K, ¬ (κ' < t ∧ t < κ)) :
    (K.filter (κ' ≤ ·)).card = (K.filter (κ ≤ ·)).card + 1 := by
  rw [← Finset.card_insert_of_notMem (a := κ') (by simp [not_le.2 hlt])]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert]
  refine ⟨fun ht => ?_, ?_⟩
  · rcases ht.2.eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr ⟨ht.1, not_lt.1 fun h1 => hn t ht.1 ⟨h, h1⟩⟩
  · rintro (rfl | ht)
    · exact ⟨hκ', le_rfl⟩
    · exact ⟨ht.1, hlt.le.trans ht.2⟩

end Count

/-- **The equivalence of (A.1) and the first condition of Theorem A.1.** -/
theorem AxisData.sign_iff_parity {F : ℂ → ℂ} {S : ℂ → ℕ} {K : Finset ℝ} {m : ℕ}
    (h : AxisData F S K m) :
    (∀ κ ∈ K, 0 < (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (F (-(κ * I))).re) ↔
      ParityCondition S K m := by
  have hmin : ∀ κ ∈ K, (∀ t ∈ K, κ ≤ t) → (K.filter (κ ≤ ·)).card = K.card := fun κ _ hκ => by
    rw [Finset.filter_true_of_mem hκ]
  constructor
  · intro hs
    have hne : ∀ κ ∈ K, (F (-(κ * I))).re ≠ 0 := fun κ hκ h0 => by
      have := hs κ hκ; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    refine ⟨fun κ hκ => (h.re_ne_zero_iff (h.pos κ hκ)).1 (hne κ hκ),
      fun κ' hκ' κ hκ hlt hn => ?_, fun κ hκ hκm => ?_⟩
    · have h1 := h.sign_low (h.pos κ' hκ') hlt (hne κ' hκ') (hne κ hκ)
      have h2 := hs κ' hκ'
      rw [card_filter_neighbour hκ' hlt hn] at h2
      exact odd_of_sign h1 (hs κ hκ) h2
    · have h1 := hs κ hκ
      rw [hmin κ hκ hκm] at h1
      exact (even_iff_sign (h.sign_first (h.pos κ hκ) (hne κ hκ))).1 h1
  · rintro ⟨h1, h2, h3⟩
    have hne : ∀ κ ∈ K, (F (-(κ * I))).re ≠ 0 := fun κ hκ =>
      (h.re_ne_zero_iff (h.pos κ hκ)).2 (h1 κ hκ)
    -- induction from the point closest to zero
    have key : ∀ n : ℕ, ∀ κ ∈ K, (K.filter (· < κ)).card = n →
        0 < (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (F (-(κ * I))).re := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro κ hκ hn
        by_cases hκm : ∀ t ∈ K, κ ≤ t
        · rw [hmin κ hκ hκm]
          exact (even_iff_sign (h.sign_first (h.pos κ hκ) (hne κ hκ))).2 (h3 κ hκ hκm)
        · push Not at hκm
          obtain ⟨t, ht, htκ⟩ := hκm
          have hT : (K.filter (· < κ)).Nonempty := ⟨t, Finset.mem_filter.2 ⟨ht, htκ⟩⟩
          obtain ⟨hκ', hlt⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hT)
          set κ' := (K.filter (· < κ)).max' hT
          have hnb : ∀ t ∈ K, ¬ (κ' < t ∧ t < κ) := fun t ht h4 =>
            absurd (Finset.le_max' _ t (Finset.mem_filter.2 ⟨ht, h4.2⟩)) (not_le.2 h4.1)
          have hcard : (K.filter (· < κ')).card < n := by
            rw [← hn]
            refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun t ht => ?_).2
              ⟨κ', Finset.mem_filter.2 ⟨hκ', hlt⟩, by simp⟩)
            obtain ⟨h4, h5⟩ := Finset.mem_filter.1 ht
            exact Finset.mem_filter.2 ⟨h4, h5.trans hlt⟩
          have h4 := ih _ hcard κ' hκ' rfl
          rw [card_filter_neighbour hκ' hlt hnb] at h4
          exact sign_of_odd (h.sign_low (h.pos κ' hκ') hlt (hne κ' hκ') (hne κ hκ))
            (h2 κ' hκ' κ hκ hlt hnb) h4
    exact fun κ hκ => key _ κ hκ rfl

end HalfLine
