module

public import Tensorization.Probability.HaarGaussian.Types
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory TopologicalSpace

noncomputable section

instance instCompactSpaceMatrixUnitary (N : ℕ) : CompactSpace (MatrixUnitary N) := by
  apply isCompact_iff_compactSpace.mp
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
      isCompact_closedBall (0 : ℂ) 1) isClosed_unitary ?_
  intro U hU i _ j _
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    entry_norm_bound_of_unitary hU i j

noncomputable def unitaryHaarReference (N : ℕ) : PositiveCompacts (MatrixUnitary N) :=
  ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by simp⟩⟩

noncomputable def unitaryHaar (N : ℕ) : Measure (MatrixUnitary N) :=
  Measure.haarMeasure (unitaryHaarReference N)

theorem unitaryHaar_univ {N : ℕ} : unitaryHaar N Set.univ = 1 := by
  exact Measure.haarMeasure_self

noncomputable instance instIsProbabilityMeasureUnitaryHaar (N : ℕ) :
    IsProbabilityMeasure (unitaryHaar N) where
  measure_univ := unitaryHaar_univ

noncomputable instance instIsHaarMeasureUnitaryHaar (N : ℕ) :
    Measure.IsHaarMeasure (unitaryHaar N) := by
  unfold unitaryHaar
  infer_instance

theorem unitaryHaar_map_mul_left {N : ℕ} (V : MatrixUnitary N) :
    Measure.map (V * ·) (unitaryHaar N) = unitaryHaar N := by
  exact map_mul_left_eq_self (unitaryHaar N) V

theorem unitaryHaar_map_mul_right {N : ℕ} (V : MatrixUnitary N) :
    Measure.map (· * V) (unitaryHaar N) = unitaryHaar N := by
  have : Measure.IsHaarMeasure (Measure.map (· * V) (unitaryHaar N)) :=
    Measure.isHaarMeasure_map_mul_right (unitaryHaar N) V
  have : IsProbabilityMeasure (Measure.map (· * V) (unitaryHaar N)) :=
    ⟨by
      rw [Measure.map_apply (measurable_mul_const V) MeasurableSet.univ,
        Set.preimage_univ, unitaryHaar_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem unitaryHaar_map_inv {N : ℕ} :
    Measure.map Inv.inv (unitaryHaar N) = unitaryHaar N := by
  have : Measure.IsMulRightInvariant (unitaryHaar N) :=
    ⟨fun V => unitaryHaar_map_mul_right V⟩
  have : Measure.IsHaarMeasure (Measure.map Inv.inv (unitaryHaar N)) := by
    change Measure.IsHaarMeasure (unitaryHaar N).inv
    exact
      { toIsFiniteMeasureOnCompacts := inferInstance
        toIsMulLeftInvariant := inferInstance
        toIsOpenPosMeasure := inferInstance }
  have : IsProbabilityMeasure (Measure.map Inv.inv (unitaryHaar N)) :=
    ⟨by
      rw [Measure.map_apply measurable_inv MeasurableSet.univ,
        Set.preimage_univ, unitaryHaar_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end

end Tensorization.HaarGaussian
