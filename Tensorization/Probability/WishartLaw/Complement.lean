module

public import Tensorization.Probability.WishartLaw.Pushforward
public import Tensorization.Probability.WishartLaw.GaussianSpectral

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder
open Tensorization Tensorization.HaarGaussian

noncomputable section

/-- Fixed-input complementary outputs are the transpose of normalized Gaussian Gram. -/
theorem randomComplementOutputFixedInput_map {n D : ℕ} (hn : 0 < n) (χ : CSphere n) :
    Measure.map (randomComplementOutputFixedInput χ) (randomUnitaryMeasure n D) =
      Measure.map densityStateTranspose (normalizedGaussianGramMeasure n D) := by
  rw [← randomComplementGramFixedInput_map hn χ,
    Measure.map_map measurable_densityStateTranspose
      (measurable_randomComplementGramFixedInput hn χ)]
  rfl

/-- Independent-input complementary outputs are the transpose of normalized Gaussian Gram. -/
theorem randomComplementOutput_map {n D : ℕ} (hn : 0 < n) :
    Measure.map randomComplementOutput (randomUnitaryInputMeasure n D) =
      Measure.map densityStateTranspose (normalizedGaussianGramMeasure n D) := by
  rw [← randomComplementGram_map hn,
    Measure.map_map measurable_densityStateTranspose measurable_randomComplementGram]
  rfl

/-- The complementary output has the Wishart spectral law on permutation-invariant events. -/
theorem randomComplementOutput_spectral_apply {n D : ℕ}
    (hn : D + 1 ≤ n) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) (hperm : IsPermutationInvariant s) :
    Measure.map (fun q => densitySpectrum (randomComplementOutput q))
      (randomUnitaryInputMeasure n D) s =
        wishartSpectralMeasure n D s := by
  have hnpos : 0 < n := by omega
  let e : DensityState (D + 1) ≃ᵐ DensityState (D + 1) :=
    { toFun := densityStateTranspose
      invFun := densityStateTranspose
      left_inv := fun ρ => by
        apply Subtype.ext
        exact Matrix.transpose_transpose ρ.1
      right_inv := fun ρ => by
        apply Subtype.ext
        exact Matrix.transpose_transpose ρ.1
      measurable_toFun := measurable_densityStateTranspose
      measurable_invFun := measurable_densityStateTranspose }
  have houter : AEMeasurable densitySpectrum
      (Measure.map randomComplementOutput (randomUnitaryInputMeasure n D)) := by
    rw [randomComplementOutput_map hnpos]
    apply e.measurableEmbedding.aemeasurable_map_iff.mpr
    convert aemeasurable_densitySpectrum hn using 1
    funext ρ
    exact densitySpectrum_transpose ρ
  have houterT : AEMeasurable densitySpectrum
      (Measure.map densityStateTranspose (normalizedGaussianGramMeasure n D)) := by
    rw [← randomComplementOutput_map hnpos]
    exact houter
  have h₁ := AEMeasurable.map_map_of_aemeasurable
    (μ := randomUnitaryInputMeasure n D) (f := randomComplementOutput)
    (g := densitySpectrum) houter measurable_randomComplementOutput.aemeasurable
  have h₃ := AEMeasurable.map_map_of_aemeasurable
    (μ := normalizedGaussianGramMeasure n D) (f := densityStateTranspose)
    (g := densitySpectrum) houterT measurable_densityStateTranspose.aemeasurable
  have h₄ : Measure.map (densitySpectrum ∘ densityStateTranspose)
      (normalizedGaussianGramMeasure n D) =
      Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) := by
    apply Measure.map_congr
    filter_upwards [] with ρ
    exact densitySpectrum_transpose ρ
  have h₂ : Measure.map densitySpectrum (Measure.map randomComplementOutput
      (randomUnitaryInputMeasure n D)) =
      Measure.map densitySpectrum (Measure.map densityStateTranspose
        (normalizedGaussianGramMeasure n D)) :=
    congrArg (Measure.map densitySpectrum) (randomComplementOutput_map hnpos)
  have hchain := h₁.symm.trans (h₂.trans (h₃.trans h₄))
  exact (congrArg (fun μ : Measure (ProbabilitySimplex (D + 1)) => μ s) hchain).trans
    (normalizedGaussianGram_spectral_apply hn hs hperm)

end

end Tensorization.WishartLaw
