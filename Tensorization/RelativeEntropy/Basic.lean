module

public import Tensorization.Core.Conjugate
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-- The maximally mixed matrix on `Fin N`; at `N = 0` this total definition is zero. -/
noncomputable def maximallyMixed (N : ℕ) : CMatrix N :=
  (N : ℝ)⁻¹ • (1 : CMatrix N)

/-- Von Neumann entropy, using the total Hermitian functional calculus and `0 * log 0 = 0`. -/
noncomputable def vonNeumannEntropy {n : ℕ} (ρ : CMatrix n) : ℝ :=
  (Matrix.trace (hermitianCFC Real.negMulLog ρ)).re

/-- The total spectral matrix logarithm. -/
noncomputable def matrixLog {n : ℕ} (σ : CMatrix n) : CMatrix n :=
  hermitianCFC Real.log σ

/-- Umegaki relative entropy in the paper's finite, full-rank-reference regime
(arXiv:2608.13204, `eqn::qre`). -/
noncomputable def quantumRelativeEntropy {n : ℕ} (ρ σ : CMatrix n) : ℝ :=
  (Matrix.trace (hermitianCFC (fun x : ℝ => x * Real.log x) ρ)).re -
    (Matrix.trace (ρ * matrixLog σ)).re

/-- The original state-based KL SDPI supremum from arXiv:2608.13204. -/
noncomputable def klStateSDPI {n m : ℕ}
    (E : QuantumChannel n m) (σ : CMatrix n) : ℝ :=
  sSup {r : ℝ | ∃ ρ : CMatrix n,
    IsDensity ρ ∧ ρ ≠ σ ∧
    r = quantumRelativeEntropy (E.apply ρ) (E.apply σ) /
      quantumRelativeEntropy ρ σ}

/-- The trace of a total spectral function is the sum over eigenvalues, including multiplicity. -/
theorem hermitianCFC_trace_re {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (Matrix.trace (hermitianCFC f A)).re = ∑ i, f (hA.eigenvalues i) := by
  rw [hermitianCFC_eq f hA]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Function.comp_def]

/-- On positive-definite matrices the total spectral logarithm is Mathlib's `CFC.log`. -/
theorem matrixLog_eq_cfc_log {n : ℕ} {σ : CMatrix n} (hσ : σ.PosDef) :
    matrixLog σ = CFC.log σ := by
  rw [matrixLog, hermitianCFC_eq _ hσ.isHermitian]
  exact (hσ.isHermitian.cfc_eq Real.log).symm

@[simp] theorem maximallyMixed_zero : maximallyMixed 0 = 0 := by
  simp [maximallyMixed]

theorem hermitianCFC_smul_one {n : ℕ} (r : ℝ) (f : ℝ → ℝ) :
    hermitianCFC f (r • (1 : CMatrix n)) = f r • (1 : CMatrix n) := by
  have h : (r • (1 : CMatrix n)).IsHermitian :=
    Matrix.isHermitian_one.smul (by rfl : IsSelfAdjoint r)
  rw [hermitianCFC_eq _ h, ← h.cfc_eq]
  change cfc f (r • (1 : CMatrix n)) = f r • (1 : CMatrix n)
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
  exact cfc_algebraMap r f

@[simp] theorem matrixLog_maximallyMixed (N : ℕ) :
    matrixLog (maximallyMixed N) = Real.log (N : ℝ)⁻¹ • (1 : CMatrix N) := by
  exact hermitianCFC_smul_one (N : ℝ)⁻¹ Real.log

/-- The zero-dimensional maximally mixed matrix is not a density matrix. -/
theorem not_isDensity_maximallyMixed_zero : ¬IsDensity (maximallyMixed 0) := by
  intro h
  have ht := h.2
  simp at ht

/-- Positive-dimensional maximally mixed matrices are density matrices. -/
theorem isDensity_maximallyMixed {N : ℕ} (hN : 0 < N) : IsDensity (maximallyMixed N) := by
  refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg N)), ?_⟩
  simp [maximallyMixed, Matrix.trace_smul, Complex.real_smul, (Nat.cast_ne_zero.mpr hN.ne')]

/-- Positive-dimensional maximally mixed matrices have full rank. -/
theorem isFullRankDensity_maximallyMixed {N : ℕ} (hN : 0 < N) :
    IsFullRankDensity (maximallyMixed N) :=
  ⟨isDensity_maximallyMixed hN,
    Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr hN))⟩

/-- Flattened tensor products of maximally mixed matrices use the canonical product reindexing. -/
@[simp] theorem tensorMatrix_maximallyMixed (m n : ℕ) :
    tensorMatrix (maximallyMixed m) (maximallyMixed n) = maximallyMixed (m * n) := by
  simp only [maximallyMixed, tensorMatrix_smul_left, tensorMatrix_smul_right,
    tensorMatrix_one, smul_smul, Nat.cast_mul]
  congr 1
  rw [mul_inv_rev]

namespace IsDensity

/-- Eigenvalues of a density matrix sum to one. -/
theorem sum_eigenvalues {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) :
    ∑ i, hρ.1.isHermitian.eigenvalues i = 1 := by
  have hsumC : (∑ i, (hρ.1.isHermitian.eigenvalues i : ℂ)) = 1 := by
    calc
      _ = Matrix.trace ρ := hρ.1.isHermitian.trace_eq_sum_eigenvalues.symm
      _ = 1 := hρ.2
  exact_mod_cast hsumC

/-- Every eigenvalue of a density matrix is at most one. -/
theorem eigenvalues_le_one {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) (i : Fin n) :
    hρ.1.isHermitian.eigenvalues i ≤ 1 := by
  rw [← hρ.sum_eigenvalues]
  exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- A density matrix forces positive dimension. -/
theorem pos_dimension {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst n
  simpa using hρ.2

/-- The real spectrum of a density matrix lies in `[0,1]`. -/
theorem spectrum_subset_Icc {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) :
    spectrum ℝ ρ ⊆ Set.Icc 0 1 := by
  rw [hρ.1.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro x ⟨i, rfl⟩
  exact ⟨hρ.1.eigenvalues_nonneg i, hρ.eigenvalues_le_one i⟩

end IsDensity

/-- The spectral formula for von Neumann entropy. -/
theorem vonNeumannEntropy_eq_sum_negMulLog_eigenvalues {n : ℕ}
    (ρ : CMatrix n) (hρ : ρ.IsHermitian) :
    vonNeumannEntropy ρ = ∑ i, Real.negMulLog (hρ.eigenvalues i) :=
  hermitianCFC_trace_re hρ Real.negMulLog

/-- The first relative-entropy trace is minus entropy. -/
theorem quantumRelativeEntropy_eq_neg_entropy_sub {n : ℕ} {ρ σ : CMatrix n}
    (hρ : ρ.IsHermitian) : quantumRelativeEntropy ρ σ =
      -vonNeumannEntropy ρ - (Matrix.trace (ρ * matrixLog σ)).re := by
  rw [quantumRelativeEntropy, hermitianCFC_trace_re hρ,
    vonNeumannEntropy_eq_sum_negMulLog_eigenvalues ρ hρ]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Relative entropy against a maximally mixed reference. -/
theorem quantumRelativeEntropy_maximallyMixed {N : ℕ} (hN : 0 < N)
    {ρ : CMatrix N} (hρ : IsDensity ρ) :
    quantumRelativeEntropy ρ (maximallyMixed N) = Real.log N - vonNeumannEntropy ρ := by
  rw [quantumRelativeEntropy_eq_neg_entropy_sub hρ.1.isHermitian, matrixLog_maximallyMixed]
  have htrace : (Matrix.trace (ρ * (Real.log (N : ℝ)⁻¹ • (1 : CMatrix N)))).re =
      Real.log (N : ℝ)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ.2]
    simp only [Complex.real_smul, mul_one, Complex.ofReal_re]
  rw [htrace, Real.log_inv]
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  nlinarith

/-- Entropy of a positive-dimensional maximally mixed matrix. -/
theorem vonNeumannEntropy_maximallyMixed {N : ℕ} (hN : 0 < N) :
    vonNeumannEntropy (maximallyMixed N) = Real.log N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [vonNeumannEntropy, maximallyMixed, hermitianCFC_smul_one]
  simp only [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Fintype.card_fin]
  rw [Real.negMulLog, Real.log_inv]
  field_simp [hNR.ne']

/-- The uniform-reference identity for two equal tensor factors, including the exact
`log (N * N) = 2 * log N` normalization. -/
theorem quantumRelativeEntropy_tensor_maximallyMixed {N : ℕ} (hN : 0 < N)
    {ρ : CMatrix (N * N)} (hρ : IsDensity ρ) :
    quantumRelativeEntropy ρ (tensorMatrix (maximallyMixed N) (maximallyMixed N)) =
      2 * Real.log N - vonNeumannEntropy ρ := by
  rw [tensorMatrix_maximallyMixed, quantumRelativeEntropy_maximallyMixed (Nat.mul_pos hN hN) hρ]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Nat.cast_mul, Real.log_mul hNR hNR]
  ring

/-- Density spectra give continuity of entropy on the compact state set. -/
theorem continuousOn_vonNeumannEntropy (n : ℕ) :
    ContinuousOn vonNeumannEntropy (stateSet n) := by
  have hcfc : ContinuousOn (fun ρ : CMatrix n => cfc Real.negMulLog ρ) (stateSet n) :=
    ContinuousOn.cfc' (A := CMatrix n) isCompact_Icc Real.negMulLog continuousOn_id
      (fun _ hρ => hρ.spectrum_subset_Icc)
      (fun _ hρ => hρ.1.isHermitian.isSelfAdjoint)
      Real.continuous_negMulLog.continuousOn
  have htr : ContinuousOn (fun ρ : CMatrix n => (Matrix.trace (cfc Real.negMulLog ρ)).re)
      (stateSet n) :=
    Complex.continuous_re.comp_continuousOn (continuous_id.matrix_trace.comp_continuousOn hcfc)
  apply htr.congr
  intro ρ hρ
  change IsDensity ρ at hρ
  rw [vonNeumannEntropy, hermitianCFC_eq _ hρ.1.isHermitian, ← hρ.1.isHermitian.cfc_eq]

/-- Entropy is nonnegative on density matrices, including those with zero eigenvalues. -/
theorem vonNeumannEntropy_nonneg {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) :
    0 ≤ vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues ρ hρ.1.isHermitian]
  exact Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg (hρ.1.eigenvalues_nonneg i) (hρ.eigenvalues_le_one i)

/-- Unitary conjugation preserves spectral entropy. -/
theorem vonNeumannEntropy_unitary_conjugate {n : ℕ} {ρ : CMatrix n}
    (hρ : ρ.IsHermitian) (U : unitary (CMatrix n)) :
    vonNeumannEntropy ((U : CMatrix n) * ρ * ((star U : unitary (CMatrix n)) : CMatrix n)) = vonNeumannEntropy ρ := by
  have hUρ : ((U : CMatrix n) * ρ * ((star U : unitary (CMatrix n)) : CMatrix n)).IsHermitian :=
    hρ.isSelfAdjoint.map (Unitary.conjStarAlgAut ℝ (CMatrix n) U)
  rw [vonNeumannEntropy, hermitianCFC_eq _ hUρ, ← hUρ.cfc_eq,
    cfc_unitary_conjugate U hρ, vonNeumannEntropy, hermitianCFC_eq _ hρ]
  simp [Matrix.trace_mul_cycle]

/-- Entrywise complex conjugation preserves spectral entropy. -/
theorem vonNeumannEntropy_matrixConj {n : ℕ} (ρ : CMatrix n) :
    vonNeumannEntropy (matrixConj ρ) = vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy, ← matrixConj_hermitianCFC, matrixConj_trace]
  rfl

/-- Entrywise complex conjugation preserves quantum relative entropy. -/
theorem quantumRelativeEntropy_matrixConj {n : ℕ} (ρ σ : CMatrix n) :
    quantumRelativeEntropy (matrixConj ρ) (matrixConj σ) = quantumRelativeEntropy ρ σ := by
  simp only [quantumRelativeEntropy, matrixLog, ← matrixConj_hermitianCFC,
    ← matrixConj_mul, matrixConj_trace, Complex.conj_re]

/-- The spectral product identity `ρ log ρ = hermitianCFC (x log x) ρ`. -/
theorem hermitianCFC_mul_log_eq {n : ℕ} {ρ : CMatrix n} (hρ : ρ.IsHermitian) :
    hermitianCFC (fun x : ℝ => x * Real.log x) ρ = ρ * matrixLog ρ := by
  rw [hermitianCFC_eq _ hρ, matrixLog, hermitianCFC_eq _ hρ,
    ← hρ.cfc_eq, ← hρ.cfc_eq]
  calc
    cfc (fun x : ℝ => x * Real.log x) ρ =
        cfc (fun x : ℝ => x) ρ * cfc Real.log ρ :=
      cfc_mul (fun x : ℝ => x) Real.log ρ
        (continuousOn_matrix_spectrum ρ _) (continuousOn_matrix_spectrum ρ _)
    _ = ρ * cfc Real.log ρ := by rw [cfc_id' ℝ ρ hρ.isSelfAdjoint]

/-- Self-divergence vanishes for every Hermitian matrix, with no full-rank hypothesis. -/
theorem quantumRelativeEntropy_self {n : ℕ} {ρ : CMatrix n} (hρ : ρ.IsHermitian) :
    quantumRelativeEntropy ρ ρ = 0 := by
  rw [quantumRelativeEntropy, ← hermitianCFC_mul_log_eq hρ]
  exact sub_self _

end

end Tensorization
