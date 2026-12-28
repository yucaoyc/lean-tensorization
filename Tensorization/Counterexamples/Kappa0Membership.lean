module

public import Tensorization.ChiSquare.Half
public import Tensorization.Core.MeanAlpha
public import Tensorization.Counterexamples.Kappa0

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder

/-- The weight `κ₀(x) = (1 + x⁻¹) / 2` belongs to the shared class `K`.
Operator antitonicity follows from antitonicity of inversion; the other fields
are the positivity, normalization, and inversion symmetry of `meanAlphaWeight`. -/
noncomputable def kappa0Weight : WeightFunction where
  toFun := meanAlphaWeight 0
  positive hx := meanAlphaWeight_pos 0 hx
  neg_operatorMonotone := by
    intro n
    apply (matrixAntitone_iff_matrixMonotone_neg (meanAlphaWeight 0)).mp
    have hconst : MatrixAntitone n (fun _ : ℝ => (1 : ℝ)) := by
      intro A B hA hB _
      rw [← hA.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq,
        cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint,
        cfc_const_one ℝ B hB.isHermitian.isSelfAdjoint]
    have hanti := matrixAntitone_const_mul
      (matrixAntitone_add hconst (matrixAntitone_inv_id n))
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
    apply matrixAntitone_congr_on hanti
    intro x _
    rw [meanAlphaWeight_zero]
    ring
  normalized := by norm_num [meanAlphaWeight_zero]
  inversion hx := meanAlphaWeight_mul_self 0 hx

@[simp] theorem kappa0Weight_toFun : kappa0Weight.toFun = meanAlphaWeight 0 := rfl

/-- On Hermitian perturbations, the shared chi-square form at `kappa0Weight`
is the explicit `kappa0Form` used by the 2026 counterexample. -/
theorem chiSqForm_kappa0Weight {n : ℕ} {σ A : CMatrix n}
    (hσ : σ.PosDef) (hA : A.IsHermitian) :
    chiSqForm kappa0Weight.toFun σ A = kappa0Form σ A := by
  rw [← meanAlphaForm_zero hσ hA, chiSqForm_eq_spectral _ hσ,
    meanAlphaForm_eq_spectral 0 hσ]
  rfl

/-- The original `kappa_0` state coefficient agrees with the shared chi-square
coefficient at `kappa0Weight` for positive-definite input and output references. -/
theorem stateSDPI_eq_chiSqStateSDPI_kappa0Weight {n : ℕ}
    (E : QuantumChannel n n) {σ : CMatrix n}
    (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) :
    stateSDPI E σ = chiSqStateSDPI kappa0Weight E σ := by
  unfold stateSDPI chiSqStateSDPI
  congr 1
  have hform (ρ : CMatrix n) (hρ : IsDensity ρ) :
      chiSqForm kappa0Weight.toFun (E.apply σ) (E.apply (ρ - σ)) /
          chiSqForm kappa0Weight.toFun σ (ρ - σ) =
        kappa0Form (E.apply σ) (E.apply (ρ - σ)) / kappa0Form σ (ρ - σ) := by
    have hdiff : (ρ - σ).IsHermitian := hρ.1.isHermitian.sub hσ.isHermitian
    have hEdiff : (E.apply (ρ - σ)).IsHermitian := by
      rw [E.map_sub]
      exact (E.apply_posSemidef hρ.1).isHermitian.sub hEσ.isHermitian
    rw [chiSqForm_kappa0Weight hEσ hEdiff, chiSqForm_kappa0Weight hσ hdiff]
  ext r
  constructor
  · rintro ⟨ρ, hρ, hne, rfl⟩
    exact ⟨ρ, hρ, hne, (hform ρ hρ).symm⟩
  · rintro ⟨ρ, hρ, hne, rfl⟩
    exact ⟨ρ, hρ, hne, hform ρ hρ⟩

namespace Counterexamples

/-- The explicit 2026 counterexample expressed for a member of the shared
weight-function class `K`. The original `stateSDPI` target remains unchanged. -/
theorem kappa0_tensorization_counterexample_in_K :
    chiSqStateSDPI kappa0Weight
      ((amplitudeDamping (9 / 10 : ℝ) (by norm_num)).tensor
        (amplitudeDamping (9 / 10 : ℝ) (by norm_num)))
      (tensorMatrix (qubitSigma (1 / 2 : ℝ)) (qubitSigma (1 / 2 : ℝ))) >
    chiSqStateSDPI kappa0Weight
      (amplitudeDamping (9 / 10 : ℝ) (by norm_num)) (qubitSigma (1 / 2 : ℝ)) := by
  have hσ := qubitSigma_isFullRankDensity (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hσσ := tensorMatrix_isFullRankDensity hσ hσ
  have hout := amplitudeDamping_reference_isFullRankDensity
    (γ := (9 / 10 : ℝ)) (s := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have houtTensor :
      (((amplitudeDamping (9 / 10 : ℝ) (by norm_num)).tensor
        (amplitudeDamping (9 / 10 : ℝ) (by norm_num))).apply
        (tensorMatrix (qubitSigma (1 / 2 : ℝ)) (qubitSigma (1 / 2 : ℝ)))).PosDef := by
    rw [QuantumChannel.apply_tensor]
    exact (tensorMatrix_isFullRankDensity hout hout).2
  rw [← stateSDPI_eq_chiSqStateSDPI_kappa0Weight _ hσσ.2 houtTensor,
    ← stateSDPI_eq_chiSqStateSDPI_kappa0Weight _ hσ.2 hout.2]
  exact kappa0_tensorization_counterexample

end Counterexamples

end

end Tensorization
