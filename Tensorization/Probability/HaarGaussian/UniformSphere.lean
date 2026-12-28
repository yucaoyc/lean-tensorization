module

public import Tensorization.Probability.HaarGaussian.Types
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory
open scoped ENNReal

noncomputable section

noncomputable def sphereSurface (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (Metric.sphere (0 : E) 1) :=
  (volume : Measure E).toSphere

noncomputable def sphereProbability (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (Metric.sphere (0 : E) 1) :=
  (sphereSurface E Set.univ)⁻¹ • sphereSurface E

abbrev complexSphereMeasure (N : ℕ) := sphereProbability (CVector N)

theorem sphereSurface_ne_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] : sphereSurface E Set.univ ≠ 0 := by
  apply Measure.measure_univ_ne_zero.mpr
  exact Measure.toSphere_ne_zero (volume : Measure E)

theorem sphereSurface_univ_lt_top (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : sphereSurface E Set.univ < ∞ := by
  change (volume : Measure E).toSphere Set.univ < ∞
  rw [Measure.toSphere_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top

theorem sphereProbability_univ (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] : sphereProbability E Set.univ = 1 := by
  simp only [sphereProbability, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (sphereSurface_ne_zero E)
    (ne_of_lt (sphereSurface_univ_lt_top E))

noncomputable instance instIsProbabilityMeasureSphereProbability (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    IsProbabilityMeasure (sphereProbability E) where
  measure_univ := sphereProbability_univ E

theorem complexSphereMeasure_univ {N : ℕ} (hN : 0 < N) :
    complexSphereMeasure N Set.univ = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact sphereProbability_univ (CVector N)

end

end Tensorization.HaarGaussian
