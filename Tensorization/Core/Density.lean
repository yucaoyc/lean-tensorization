module

public import Tensorization.Core.Kraus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Tensorization

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

/-- The set of density matrices in a fixed finite-dimensional matrix algebra. -/
def stateSet (n : ℕ) : Set (CMatrix n) := {ρ | IsDensity ρ}

@[simp] theorem mem_stateSet {n : ℕ} {ρ : CMatrix n} :
    ρ ∈ stateSet n ↔ IsDensity ρ := Iff.rfl

/-- Density matrices form a closed set: both positivity and the trace-one
condition are closed in the entrywise matrix topology. -/
theorem isClosed_stateSet (n : ℕ) : IsClosed (stateSet n) := by
  have htrace : IsClosed {ρ : CMatrix n | Matrix.trace ρ = 1} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  exact isClosed_setOfPred_posSemidef.inter htrace

namespace IsDensity

/-- Positivity makes diagonal entries nonnegative real numbers. -/
theorem diag_re_nonneg {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) (i : Fin n) :
    0 ≤ (ρ i i).re :=
  (Complex.nonneg_iff.mp hρ.1.diag_nonneg).1

/-- The real diagonal entries sum to one. -/
theorem sum_diag_re {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) :
    ∑ i, (ρ i i).re = 1 := by
  have h := congrArg Complex.re hρ.2
  simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using h

/-- Every diagonal entry of a density matrix has norm at most one. -/
theorem diag_norm_le_one {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) (i : Fin n) :
    ‖ρ i i‖ ≤ 1 := by
  calc
    ‖ρ i i‖ = (ρ i i).re := (Complex.re_eq_norm.mpr hρ.1.diag_nonneg).symm
    _ ≤ ∑ j, (ρ j j).re :=
      Finset.single_le_sum (fun j _ => hρ.diag_re_nonneg j) (Finset.mem_univ i)
    _ = 1 := hρ.sum_diag_re

/-- A positive two-by-two principal minor bounds an off-diagonal entry by the
product of the corresponding diagonal entries. -/
theorem normSq_apply_le_diag_re_mul_diag_re {n : ℕ} {ρ : CMatrix n}
    (hρ : IsDensity ρ) (i j : Fin n) :
    Complex.normSq (ρ i j) ≤ (ρ i i).re * (ρ j j).re := by
  let e : Fin 2 → Fin n := ![i, j]
  let B : CMatrix 2 := ρ.submatrix e e
  have hB : B.PosSemidef := hρ.1.submatrix e
  have hji : ρ j i = (starRingEnd ℂ) (ρ i j) := by
    have h := congr_fun (congr_fun hρ.1.isHermitian.eq j) i
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using h.symm
  have hprod : ρ i j * ρ j i = (Complex.normSq (ρ i j) : ℂ) := by
    rw [hji, mul_comm, ← Complex.normSq_eq_conj_mul_self]
  have hdet := (Complex.nonneg_iff.mp hB.det_nonneg).1
  rw [Matrix.det_fin_two] at hdet
  change 0 ≤ (ρ i i * ρ j j - ρ i j * ρ j i).re at hdet
  have him_i : (ρ i i).im = 0 := (Complex.nonneg_iff.mp hρ.1.diag_nonneg).2.symm
  have him_j : (ρ j j).im = 0 := (Complex.nonneg_iff.mp hρ.1.diag_nonneg).2.symm
  simp only [hprod, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    him_i, him_j, mul_zero, sub_zero] at hdet
  linarith

/-- Every entry of a density matrix has complex norm at most one. -/
theorem norm_apply_le_one {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) (i j : Fin n) :
    ‖ρ i j‖ ≤ 1 := by
  have hi : (ρ i i).re ≤ 1 := by
    rw [Complex.re_eq_norm.mpr hρ.1.diag_nonneg]
    exact hρ.diag_norm_le_one i
  have hj : (ρ j j).re ≤ 1 := by
    rw [Complex.re_eq_norm.mpr hρ.1.diag_nonneg]
    exact hρ.diag_norm_le_one j
  have hsq : ‖ρ i j‖ ^ 2 ≤ (1 : ℝ) := by
    rw [Complex.sq_norm]
    calc
      Complex.normSq (ρ i j) ≤ (ρ i i).re * (ρ j j).re :=
        hρ.normSq_apply_le_diag_re_mul_diag_re i j
      _ ≤ 1 * 1 := mul_le_mul hi hj (hρ.diag_re_nonneg j) zero_le_one
      _ = 1 := one_mul 1
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq

/-- The Frobenius norm of an `n`-dimensional density matrix is at most `n`. -/
theorem frobenius_norm_le {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) : ‖ρ‖ ≤ n := by
  rw [Matrix.frobenius_norm_def]
  have hsum : (∑ i, ∑ j, ‖ρ i j‖ ^ (2 : ℝ)) ≤ (n * n : ℕ) := by
    calc
      (∑ i, ∑ j, ‖ρ i j‖ ^ (2 : ℝ)) ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa using Real.rpow_le_rpow (norm_nonneg _) (hρ.norm_apply_le_one i j)
          (by norm_num : (0 : ℝ) ≤ 2)
      _ = (n * n : ℕ) := by simp
  calc
    (∑ i, ∑ j, ‖ρ i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ((n * n : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hsum (by norm_num)
    _ = n := by
      rw [← Real.sqrt_eq_rpow]
      simp [← pow_two, Real.sqrt_sq (Nat.cast_nonneg n)]

end IsDensity

/-- The state set is bounded in the Frobenius norm. -/
theorem isBounded_stateSet (n : ℕ) : Bornology.IsBounded (stateSet n) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨n, ?_⟩
  intro ρ hρ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hρ.frobenius_norm_le

/-- Finite-dimensional density matrices form a compact set. -/
theorem isCompact_stateSet (n : ℕ) : IsCompact (stateSet n) :=
  (isCompact_closedBall (0 : CMatrix n) n).of_isClosed_subset
    (isClosed_stateSet n) (by
      intro ρ hρ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hρ.frobenius_norm_le)

/-- Positive semidefiniteness is preserved by flattened Kronecker products. -/
theorem tensorMatrix_posSemidef {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) : (tensorMatrix σ τ).PosSemidef := by
  simpa [tensorMatrix, Matrix.reindex_apply] using
    (hσ.kronecker hτ).submatrix (tensorFinEquiv m n)

/-- Positive-definiteness is preserved by flattened Kronecker products. -/
theorem tensorMatrix_posDef {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : σ.PosDef) (hτ : τ.PosDef) : (tensorMatrix σ τ).PosDef := by
  simpa [tensorMatrix, Matrix.reindex_apply] using
    (hσ.kronecker hτ).submatrix (tensorFinEquiv m n).injective

/-- Density matrices are closed under flattened tensor products. -/
theorem tensorMatrix_isDensity {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : IsDensity σ) (hτ : IsDensity τ) : IsDensity (tensorMatrix σ τ) := by
  refine ⟨tensorMatrix_posSemidef hσ.1 hτ.1, ?_⟩
  rw [tensorMatrix_trace, hσ.2, hτ.2, mul_one]

/-- Full-rank density matrices are closed under flattened tensor products. -/
theorem tensorMatrix_isFullRankDensity {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : IsFullRankDensity σ) (hτ : IsFullRankDensity τ) :
    IsFullRankDensity (tensorMatrix σ τ) :=
  ⟨tensorMatrix_isDensity hσ.1 hτ.1, tensorMatrix_posDef hσ.2 hτ.2⟩

/-- Reindexing along an equivalence preserves positive semidefiniteness and trace,
hence density. -/
theorem isDensity_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {ρ : CMatrix m}
    (hρ : IsDensity ρ) : IsDensity (Matrix.reindex e e ρ) := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.reindex_apply] using hρ.1.submatrix e.symm
  · change (∑ i : Fin n, ρ (e.symm i) (e.symm i)) = 1
    exact (e.symm.sum_comp (fun k : Fin m => ρ k k)).trans hρ.2

/-- Reindexing along an equivalence preserves full-rank density. -/
theorem isFullRankDensity_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {ρ : CMatrix m}
    (hρ : IsFullRankDensity ρ) : IsFullRankDensity (Matrix.reindex e e ρ) := by
  refine ⟨isDensity_reindex e hρ.1, ?_⟩
  simpa only [Matrix.reindex_apply] using hρ.2.submatrix e.symm.injective

end Tensorization
