module

public import Tensorization.Probability.WishartLaw.CanonicalChart

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius Polynomial Topology Pointwise
open Tensorization Tensorization.HaarGaussian

noncomputable section

noncomputable def spectralOrbitChart {D : ℕ} (V : MatrixUnitary (D + 1))
    (O : Set (OffDiagonalCoords (D + 1))) :
    OpenPartialHomeomorph (OffDiagonalCoords (D + 1) × DiagonalPhase (D + 1))
      (MatrixUnitary (D + 1)) :=
  match D with
  | 0 => emptySpectralOrbitChart
  | 1 => if V = (1 : MatrixUnitary 2) ∧ O = O_z then
      d2SpectralOrbitChart
    else emptySpectralOrbitChart
  | n + 2 => if O = canonicalChartDomain (n + 2 + 1) then
      canonicalSectionPhaseLeftChart V
    else emptySpectralOrbitChart

@[simp] theorem spectralOrbitChart_d2 :
    spectralOrbitChart (1 : MatrixUnitary 2) O_z = d2SpectralOrbitChart := by
  simp [spectralOrbitChart]

@[simp] theorem d2_spectralOrbitChart_source :
    (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source = O_z ×ˢ Set.univ := by
  rw [spectralOrbitChart_d2]
  rfl

@[simp] theorem d2_spectralOrbitChart_target :
    (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target = d2UnitaryTarget := by
  rw [spectralOrbitChart_d2]
  rfl

theorem d2_spectralOrbitChart_forward {p : OffDiagonalCoords 2 × DiagonalPhase 2}
    (_hp : p ∈ (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source) :
    spectralOrbitChart (1 : MatrixUnitary 2) O_z p =
      offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2 := by
  rw [spectralOrbitChart_d2]
  exact d2SpectralOrbitChart_forward p

theorem d2_spectralOrbitChart_continuousOn :
    ContinuousOn (spectralOrbitChart (1 : MatrixUnitary 2) O_z)
      (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source := by
  rw [spectralOrbitChart_d2]
  exact continuous_d2ChartForward.continuousOn

theorem d2_spectralOrbitChart_symm_continuousOn :
    ContinuousOn (spectralOrbitChart (1 : MatrixUnitary 2) O_z).symm
      (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target := by
  rw [spectralOrbitChart_d2]
  exact continuousOn_d2ChartSymm

theorem d2_spectralOrbitChart_apply_symm_apply {U : MatrixUnitary 2}
    (hU : U ∈ (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target) :
    spectralOrbitChart (1 : MatrixUnitary 2) O_z
      ((spectralOrbitChart (1 : MatrixUnitary 2) O_z).symm U) = U := by
  rw [spectralOrbitChart_d2] at hU ⊢
  exact d2SpectralOrbitChart.right_inv hU

theorem d2_spectralOrbitChart_symm_apply_apply {p : OffDiagonalCoords 2 × DiagonalPhase 2}
    (hp : p ∈ (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source) :
    (spectralOrbitChart (1 : MatrixUnitary 2) O_z).symm
      (spectralOrbitChart (1 : MatrixUnitary 2) O_z p) = p := by
  rw [spectralOrbitChart_d2] at hp ⊢
  exact d2ChartSymm_forward hp

theorem measurableSet_d2_spectralOrbitChart_source :
    MeasurableSet (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source := by
  rw [d2_spectralOrbitChart_source]
  exact isOpen_O_z.measurableSet.prod MeasurableSet.univ

theorem measurableSet_d2_spectralOrbitChart_target :
    MeasurableSet (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target := by
  rw [d2_spectralOrbitChart_target]
  exact isOpen_d2UnitaryTarget.measurableSet

theorem d2_spectralOrbitChart_aemeasurable
    (μ : Measure (OffDiagonalCoords 2 × DiagonalPhase 2)) :
    AEMeasurable (spectralOrbitChart (1 : MatrixUnitary 2) O_z)
      (μ.restrict (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source) :=
  d2_spectralOrbitChart_continuousOn.aemeasurable measurableSet_d2_spectralOrbitChart_source

theorem d2_spectralOrbitChart_symm_aemeasurable (μ : Measure (MatrixUnitary 2)) :
    AEMeasurable (spectralOrbitChart (1 : MatrixUnitary 2) O_z).symm
      (μ.restrict (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target) :=
  d2_spectralOrbitChart_symm_continuousOn.aemeasurable measurableSet_d2_spectralOrbitChart_target

theorem d2_spectralOrbitChart_source_restrict :
    ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).prod (diagonalPhaseHaar 2) =
      ((volume : Measure (OffDiagonalCoords 2)).prod (diagonalPhaseHaar 2)).restrict
        (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source := by
  rw [d2_spectralOrbitChart_source, Measure.restrict_prod_eq_prod_univ]

theorem d2_spectralOrbitChart_aemeasurable_prod :
    AEMeasurable (spectralOrbitChart (1 : MatrixUnitary 2) O_z)
      (((volume : Measure (OffDiagonalCoords 2)).restrict O_z).prod (diagonalPhaseHaar 2)) := by
  rw [d2_spectralOrbitChart_source_restrict]
  exact d2_spectralOrbitChart_aemeasurable _

theorem d2_spectralOrbitChart_aemeasurable_weighted_prod :
    AEMeasurable (spectralOrbitChart (1 : MatrixUnitary 2) O_z)
      ((((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
        (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))).prod
          (diagonalPhaseHaar 2)) := by
  have hf : Measurable (fun A : OffDiagonalCoords 2 =>
      ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖)) :=
    (ENNReal.continuous_ofReal.comp (continuous_sinc₂.comp
      (continuous_norm.comp offdiagComplexLinearEquiv.continuous))).measurable
  rw [prod_withDensity_left hf]
  exact d2_spectralOrbitChart_aemeasurable_prod.mono_ac
    (withDensity_absolutelyContinuous _ _)


@[simp] theorem spectralOrbitChart_d0 (V : MatrixUnitary 1)
    (O : Set (OffDiagonalCoords 1)) :
    spectralOrbitChart (D := 0) V O = emptySpectralOrbitChart := rfl

theorem spectralOrbitChart_d2_eq_empty {V : MatrixUnitary 2}
    {O : Set (OffDiagonalCoords 2)} (h : ¬(V = (1 : MatrixUnitary 2) ∧ O = O_z)) :
    spectralOrbitChart (D := 1) V O = emptySpectralOrbitChart := by
  simp [spectralOrbitChart, h]

/-- The canonical branch on the named controlled domain in dimension at least three. -/
@[simp] theorem spectralOrbitChart_canonical {n : ℕ} (V : MatrixUnitary (n + 2 + 1)) :
    spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1)) =
      canonicalSectionPhaseLeftChart V := by
  simp [spectralOrbitChart]

theorem spectralOrbitChart_eq_empty_of_ne_canonical {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) {O : Set (OffDiagonalCoords (n + 2 + 1))}
    (hO : O ≠ canonicalChartDomain (n + 2 + 1)) :
    spectralOrbitChart (D := n + 2) V O = emptySpectralOrbitChart := by
  simp [spectralOrbitChart, hO]

@[simp] theorem canonical_spectralOrbitChart_source {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1))).source =
      canonicalChartDomain (n + 2 + 1) ×ˢ
        (Set.univ : Set (DiagonalPhase (n + 2 + 1))) := by
  rw [spectralOrbitChart_canonical]
  exact canonicalSectionPhaseLeftChart_source V

@[simp] theorem canonical_spectralOrbitChart_target {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1))).target =
      (fun U : MatrixUnitary (n + 2 + 1) => V * U) ''
        (canonicalSectionPhaseChart (n + 2 + 1)).target := by
  rw [spectralOrbitChart_canonical]
  exact canonicalSectionPhaseLeftChart_target V

theorem canonical_spectralOrbitChart_forward {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1))
    {p : OffDiagonalCoords (n + 2 + 1) × DiagonalPhase (n + 2 + 1)}
    (_hp : p ∈ (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).source) :
    spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1)) p =
      V * offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2 := by
  rw [spectralOrbitChart_canonical]
  simpa only [mul_assoc] using canonicalSectionPhaseLeftChart_forward_eq V p.1 p.2

theorem canonical_spectralOrbitChart_continuousOn {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    ContinuousOn (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1)))
      (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1))).source := by
  rw [spectralOrbitChart_canonical]
  exact canonicalSectionPhaseLeftChart_continuousOn V

theorem canonical_spectralOrbitChart_symm_continuousOn {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    ContinuousOn (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).symm
      (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1))).target := by
  rw [spectralOrbitChart_canonical]
  exact canonicalSectionPhaseLeftChart_continuousOn_symm V

theorem canonical_spectralOrbitChart_apply_symm_apply {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) {U : MatrixUnitary (n + 2 + 1)}
    (hU : U ∈ (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).target) :
    spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1))
      ((spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1))).symm U) = U := by
  rw [spectralOrbitChart_canonical] at hU ⊢
  exact canonicalSectionPhaseLeftChart_apply_symm_apply V hU

theorem canonical_spectralOrbitChart_symm_apply_apply {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1))
    {p : OffDiagonalCoords (n + 2 + 1) × DiagonalPhase (n + 2 + 1)}
    (hp : p ∈ (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).source) :
    (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1))).symm
      (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1)) p) = p := by
  rw [spectralOrbitChart_canonical] at hp ⊢
  exact canonicalSectionPhaseLeftChart_symm_apply_apply V hp

theorem canonical_spectralOrbitChart_open_target {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    IsOpen (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).target := by
  rw [spectralOrbitChart_canonical]
  exact canonicalSectionPhaseLeftChart_open_target V

theorem canonical_spectralOrbitChart_target_phase_invariant {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) {U : MatrixUnitary (n + 2 + 1)}
    (hU : U ∈ (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).target) (r : DiagonalPhase (n + 2 + 1)) :
    U * diagonalPhaseMatrix r ∈ (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).target := by
  rw [spectralOrbitChart_canonical] at hU ⊢
  exact canonicalSectionPhaseLeftChart_target_phase_invariant V hU r

theorem measurableSet_canonical_spectralOrbitChart_source {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    MeasurableSet (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).source := by
  rw [canonical_spectralOrbitChart_source]
  exact (isOpen_canonicalChartDomain (n + 2 + 1)).measurableSet.prod MeasurableSet.univ

theorem measurableSet_canonical_spectralOrbitChart_target {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    MeasurableSet (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).target :=
  (canonical_spectralOrbitChart_open_target V).measurableSet

theorem canonical_spectralOrbitChart_aemeasurable {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1))
    (μ : Measure (OffDiagonalCoords (n + 2 + 1) × DiagonalPhase (n + 2 + 1))) :
    AEMeasurable (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1)))
      (μ.restrict (spectralOrbitChart (D := n + 2) V
        (canonicalChartDomain (n + 2 + 1))).source) := by
  rw [spectralOrbitChart_canonical]
  exact aemeasurable_canonicalSectionPhaseLeftChart V μ

theorem canonical_spectralOrbitChart_symm_aemeasurable {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) (μ : Measure (MatrixUnitary (n + 2 + 1))) :
    AEMeasurable (spectralOrbitChart (D := n + 2) V
      (canonicalChartDomain (n + 2 + 1))).symm
      (μ.restrict (spectralOrbitChart (D := n + 2) V
        (canonicalChartDomain (n + 2 + 1))).target) := by
  rw [spectralOrbitChart_canonical]
  exact aemeasurable_canonicalSectionPhaseLeftChart_symm V μ

theorem canonical_spectralOrbitChart_source_restrict {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    ((volume : Measure (OffDiagonalCoords (n + 2 + 1))).restrict
      (canonicalChartDomain (n + 2 + 1))).prod (diagonalPhaseHaar (n + 2 + 1)) =
      ((volume : Measure (OffDiagonalCoords (n + 2 + 1))).prod
        (diagonalPhaseHaar (n + 2 + 1))).restrict
        (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1))).source := by
  rw [canonical_spectralOrbitChart_source, Measure.restrict_prod_eq_prod_univ]

theorem canonical_spectralOrbitChart_aemeasurable_prod {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    AEMeasurable (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1)))
      (((volume : Measure (OffDiagonalCoords (n + 2 + 1))).restrict
        (canonicalChartDomain (n + 2 + 1))).prod (diagonalPhaseHaar (n + 2 + 1))) := by
  rw [canonical_spectralOrbitChart_source_restrict]
  exact canonical_spectralOrbitChart_aemeasurable V _

theorem canonical_spectralOrbitChart_aemeasurable_weighted_prod {n : ℕ}
    (V : MatrixUnitary (n + 2 + 1)) :
    AEMeasurable (spectralOrbitChart (D := n + 2) V (canonicalChartDomain (n + 2 + 1)))
      ((((volume : Measure (OffDiagonalCoords (n + 2 + 1))).restrict
        (canonicalChartDomain (n + 2 + 1))).withDensity
          (fun A => ENNReal.ofReal |(offdiagDexpT A).det|)).prod
            (diagonalPhaseHaar (n + 2 + 1))) := by
  have hf : Measurable (fun A : OffDiagonalCoords (n + 2 + 1) =>
      ENNReal.ofReal |(offdiagDexpT A).det|) := measurable_canonicalWeight
  rw [prod_withDensity_left hf]
  exact (canonical_spectralOrbitChart_aemeasurable_prod V).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem d2_sectionPhase_eq_withDensity
    (hO_zne : O_z.Nonempty) (hO_zopen : IsOpen O_z)
    (hO_zfinite : (volume : Measure (OffDiagonalCoords 2)) O_z < ∞)
    (hsource : (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source = O_z ×ˢ Set.univ)
    (hforward : ∀ p ∈ (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source,
      spectralOrbitChart (1 : MatrixUnitary 2) O_z p =
        offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map (spectralOrbitChart (1 : MatrixUnitary 2) O_z)
        ((((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
          (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))).prod
          (diagonalPhaseHaar 2)) =
        c • (unitaryHaar 2).restrict (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target := by
  rw [spectralOrbitChart_d2] at hsource hforward ⊢
  exact d2SpectralOrbitChart_sectionPhase_eq_withDensity hO_zne hO_zopen hO_zfinite hsource hforward

theorem d2_local_haar_restrict_sinc
    (hO_zne : O_z.Nonempty) (hO_zopen : IsOpen O_z)
    (hO_zfinite : (volume : Measure (OffDiagonalCoords 2)) O_z < ∞)
    (hsource : (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source = O_z ×ˢ Set.univ)
    (hforward : ∀ p ∈ (spectralOrbitChart (1 : MatrixUnitary 2) O_z).source,
      spectralOrbitChart (1 : MatrixUnitary 2) O_z p =
        offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map (Prod.fst ∘ (spectralOrbitChart (1 : MatrixUnitary 2) O_z).symm)
        ((unitaryHaar 2).restrict (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target) =
        c • ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
          (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖)) := by
  rw [spectralOrbitChart_d2] at hsource hforward ⊢
  exact d2SpectralOrbitChart_local_haar_restrict_sinc hO_zne hO_zopen hO_zfinite hsource hforward

end

end Tensorization.WishartLaw
