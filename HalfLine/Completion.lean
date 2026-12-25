module

public import HalfLine.MeasureNorm

/-!
# The completed multiset (Section 4)

The symmetrization of `Λ`, the multiset `Γ = Λ ⊔ {φ(t_n)}` and the identity `P_Γ - ℓ = Q`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-! ### Symmetrization -/

/-- The union of `Λ` and `-Λ̄` with the larger multiplicity at each point. -/
def symSet (S : ℂ → ℕ) (z : ℂ) : ℕ := max (S z) (S (-conj z))

theorem symSet_symm (S : ℂ → ℕ) : IsSymmetric (symSet S) := fun z => by
  simp only [symSet, map_neg, conj_conj, neg_neg]; exact max_comm _ _

theorem le_symSet (S : ℂ → ℕ) (z : ℂ) : S z ≤ symSet S z := le_max_left _ _

theorem symSet_ne {S : ℂ → ℕ} {z : ℂ} (h : symSet S z ≠ 0) : S z ≠ 0 ∨ S (-conj z) ≠ 0 := by
  by_contra hc
  push Not at hc
  simp [symSet, hc.1, hc.2] at h

theorem poisson_symSet_le (S : ℂ → ℕ) (x : ℝ) :
    poisson (symSet S) x ≤ poisson S x + poisson S (-x) := by
  have hinv : Function.Involutive fun l : ℂ => -conj l := fun l => by simp
  have h1 : poisson S (-x) = ∑' z : ℂ, (S (-conj z) : ℝ≥0∞) *
      ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) := by
    rw [poisson, ← hinv.toPerm.tsum_eq]
    refine tsum_congr fun z => ?_
    change (S (-conj z) : ℝ≥0∞) * ENNReal.ofReal
      (|(-conj z).im| / ‖((-x : ℝ) : ℂ) - -conj z‖ ^ 2) = _
    rw [norm_sub_sq, norm_sub_sq]
    simp only [neg_im, neg_re, conj_im, conj_re, neg_neg]
    congr 4
    ring
  rw [h1, poisson, poisson, ← _root_.tsum_add]
  refine _root_.tsum_le_tsum fun z => ?_
  rw [← add_mul]
  gcongr
  rw [symSet]
  exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem poissonSup_symSet_le (S : ℂ → ℕ) : poissonSup (symSet S) ≤ 2 * poissonSup S := by
  refine iSup_le fun x => (poisson_symSet_le S x).trans ?_
  rw [two_mul]
  exact add_le_add (le_iSup (poisson S) x) (le_iSup (poisson S) (-x))

theorem dsup_symSet_le {S : ℂ → ℕ} (hS : poissonSup S < ⊤) :
    dsup (symSet S) ≤ 2 * (poissonSup S).toReal := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hS.ne)
    (poissonSup_symSet_le S)
  simpa [dsup] using this

/-- The choice of `ε` in Section 4.1. -/
theorem deepSet_symSet {S : ℂ → ℕ} (hS : poissonSup S < ⊤) {c : ℝ} (hc : 0 < c)
    (hs : OutsideLogStrip S c) : DeepSet (min (c / 40) (1 / 4)) (symSet S) where
  pos := lt_min (by positivity) (by norm_num)
  le := min_le_right _ _
  fin := (poissonSup_symSet_le S).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hS)
  deep := by
    have key : ∀ l, S l ≠ 0 → Deep (min (c / 40) (1 / 4)) l := fun l hl => by
      have h1 : c * Real.log (eC + ‖l‖) ≤ -l.im := hs l hl
      have h2 := one_le_log_e_add l
      have h3 := min_le_left (c / 40) (1 / 4)
      unfold Deep
      nlinarith
    intro l hl
    rcases symSet_ne hl with h | h
    · exact key l h
    · simpa using deep_neg_conj (key _ h)

/-! ### The multiset `Γ` -/

namespace MassData

variable {ε ℓ : ℝ} {S : ℂ → ℕ}

/-- The new point `φ(t_n)`. -/
def pt (h : MassData ε ℓ S) (n : ℤ) : ℂ := cphi ε (h.node n)

theorem pt_injective (h : MassData ε ℓ S) : Function.Injective h.pt := fun m n hmn => by
  have := cphi_injOn h.pos h.le (by simp : (h.node m : ℂ).im ≤ 0)
    (by simp : (h.node n : ℂ).im ≤ 0) hmn
  exact h.node_injective (ofReal_injective this)

/-- The multiset `Γ = Λ ⊔ {φ(t_n) : n ∈ ℤ}`. -/
def gam (h : MassData ε ℓ S) (z : ℂ) : ℕ := S z + (range h.pt).indicator 1 z

theorem le_gam (h : MassData ε ℓ S) (z : ℂ) : S z ≤ h.gam z := Nat.le_add_right _ _

theorem gam_low (h : MassData ε ℓ S) : InLowerHalfPlane h.gam := fun z hz => by
  by_cases h1 : S z = 0
  · by_cases h2 : z ∈ range h.pt
    · obtain ⟨n, rfl⟩ := h2
      exact cphi_ofReal_im_neg h.pos _
    · simp [gam, h1, h2] at hz
  · exact h.low z h1

theorem pt_neg (h : MassData ε ℓ S) (hs : IsSymmetric S) (n : ℤ) : h.pt (-n) = -conj (h.pt n) := by
  have := cphi_neg_conj ε (z := (h.node n : ℂ)) (by simp)
  rw [conj_ofReal] at this
  rw [pt, pt, h.node_neg hs, ofReal_neg, this]

theorem gam_symm (h : MassData ε ℓ S) (hs : IsSymmetric S) : IsSymmetric h.gam := fun z => by
  have key : ∀ w, w ∈ range h.pt → -conj w ∈ range h.pt := by
    rintro _ ⟨n, rfl⟩; exact ⟨-n, h.pt_neg hs n⟩
  have h1 : -conj z ∈ range h.pt ↔ z ∈ range h.pt :=
    ⟨fun hz => by simpa using key _ hz, key z⟩
  rw [gam, gam, hs]
  by_cases h2 : z ∈ range h.pt
  · rw [indicator_of_mem h2, indicator_of_mem (h1.2 h2)]; rfl
  · rw [indicator_of_notMem h2, indicator_of_notMem (mt h1.1 h2)]

/-- `P_Γ = P_Λ + ∑ K_x(t_n)`. -/
theorem poisson_gam (h : MassData ε ℓ S) (x : ℝ) :
    poisson h.gam x = poisson S x + ENNReal.ofReal (∑' n : ℤ, cKr ε x (h.node n)) := by
  have h1 : ∑' z : ℂ, (((range h.pt).indicator 1 z : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) =
      ∑' n : ℤ, ENNReal.ofReal (cKr ε x (h.node n)) := by
    have e : ∀ z : ℂ, (((range h.pt).indicator 1 z : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) =
        (range h.pt).indicator (fun z => ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2)) z :=
      fun z => by by_cases hz : z ∈ range h.pt <;> simp [hz]
    simp_rw [e]
    rw [← tsum_subtype, tsum_range (fun z => ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2))
      h.pt_injective]
    refine tsum_congr fun n => ?_
    rw [cKr_eq_pker, pker, pt, abs_of_neg (cphi_ofReal_im_neg h.pos _)]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => (cKr_pos h.pos x _).le) (h.summable_node x), ← h1,
    poisson, poisson, ← _root_.tsum_add]
  refine tsum_congr fun z => ?_
  rw [gam, Nat.cast_add, add_mul]

theorem poisson_gam_lt_top (h : MassData ε ℓ S) (x : ℝ) : poisson h.gam x < ⊤ := by
  rw [h.poisson_gam]
  exact ENNReal.add_lt_top.2 ⟨(h.poisson_ne_top x).lt_top, ENNReal.ofReal_lt_top⟩

/-- The function `Q` of Theorem 1.1 for the multiset `Γ`, `m = 0`. -/
theorem phaseQ_gam (h : MassData ε ℓ S) : phaseQ h.gam 0 ℓ = h.massQ := by
  ext x
  rw [phaseQ, h.poisson_gam, ENNReal.toReal_add (h.poisson_ne_top x) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (tsum_nonneg fun n => (cKr_pos h.pos x _).le), massQ]
  simp; ring

end MassData

/-- The choice of the length: `ℓ = 24 D(Λ) + 36 (40/c + 4)`. -/
theorem massData_symSet {S : ℂ → ℕ} (hS : poissonSup S < ⊤) {c : ℝ} (hc : 0 < c)
    (hs : OutsideLogStrip S c) :
    MassData (min (c / 40) (1 / 4)) (24 * (poissonSup S).toReal + 36 * (40 / c + 4))
      (symSet S) where
  toDeepSet := deepSet_symSet hS hc hs
  sup_le := by
    have := dsup_symSet_le hS
    have : 0 < 40 / c := by positivity
    linarith
  big := by
    have h0 : 0 ≤ (poissonSup S).toReal := ENNReal.toReal_nonneg
    have h1 : 0 < 40 / c := by positivity
    rcases min_choice (c / 40) (1 / 4) with h | h
    · rw [h]
      have h2 : 40 / c * (c / 40) = 1 := by field_simp
      nlinarith [mul_nonneg h0 hc.le]
    · rw [h]; linarith

end HalfLine
