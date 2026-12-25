module

public import HalfLine.PerturbRealize
public import HalfLine.Spectrum

/-!
# Lemma 6.1

Realization of a perturbation of the Dirichlet spectrum: `realize_main` is the theorem `realize`
of `Challenge.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- **Lemma 6.1**. The sequence `a_j = π k_j` may be finite or infinite. -/
theorem realize_main {ι : Type} [Nonempty ι] (k : ι → ℕ) (d : ι → ℝ) (hk : Function.Injective k)
    (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j) (hd2 : Summable fun j => d j ^ 2)
    (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧
      (∀ z : ℂ, 0 ≤ z.im → jostFunction q z ≠ 0) ∧ IsPerturbation q k d ∧
      spectrumDN q = {E | ∃ n : ℕ, E = Real.pi ^ 2 * (n + 1 / 2) ^ 2} ∧
      ∃ α : ι → ℝ,
        (∀ j, Real.pi * k j - Real.pi / 2 < α j ∧ α j < Real.pi * k j ∧
          (Real.pi * k j) ^ 2 - α j ^ 2 = 2 * d j /
            (1 + ∑' i : {i // i ≠ j}, 2 * d i / (α j ^ 2 - (Real.pi * k i) ^ 2))) ∧
        spectrumDD q = {E | ∃ n : ℕ, 0 < n ∧ n ∉ Set.range k ∧ E = Real.pi ^ 2 * n ^ 2} ∪
          Set.range fun j => α j ^ 2 := by
  have hs := pert_summable hk hd hd2
  obtain ⟨q, hq, hE, hℓ, hF⟩ := pert_exists hk hk0 hd hd2 hsmall
  choose α hα using exists_pertR_zero hk hk0 hd hs hsmall
  refine ⟨q, hq, hE, hℓ, ?_, pert_isPerturbation hk hk0 hd hd2 hF,
    spectrumDN_pert hq hℓ hF, α, fun j => ⟨(hα j).1, (hα j).2.1, ?_⟩,
    spectrumDD_pert hk hk0 hd hd2 hsmall hq hℓ hF hα⟩
  · intro z hz
    rw [hF]
    exact pertF_ne_zero hd hs hsmall hz
  · refine pert_shift hk hk0 hd hd2 j ?_ (hα j).2.1 (hα j).2.2
    linarith [(hα j).1, pi_le_pole hk0 j, Real.pi_pos]

end HalfLine
