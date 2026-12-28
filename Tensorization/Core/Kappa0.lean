module

public import Tensorization.Core.Matrix
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder Matrix

/-- The `kappa_0` quadratic form used in `prop::chisq` in arXiv:2608.13204. -/
noncomputable def kappa0Form {n : ℕ} (σ H : CMatrix n) : ℝ :=
  (Matrix.trace (H * H * σ⁻¹)).re

private theorem trace_kappa0Form {n : ℕ} {σ H : CMatrix n} (hH : H.IsHermitian) :
    Matrix.trace (H * H * σ⁻¹) = Matrix.trace (H * σ⁻¹ * Hᴴ) := by
  calc
    Matrix.trace (H * H * σ⁻¹) = Matrix.trace (H * σ⁻¹ * H) :=
      (Matrix.trace_mul_cycle H σ⁻¹ H).symm
    _ = Matrix.trace (H * σ⁻¹ * Hᴴ) := by rw [hH.eq]

private theorem kappa0Form_posSemidef {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) : (H * σ⁻¹ * Hᴴ).PosSemidef :=
  hσ.inv.posSemidef.mul_mul_conjTranspose_same H

/-- The two-sided superoperator expression for `kappa_0`. -/
theorem kappa0Form_eq_symmetrized {n : ℕ} {σ H : CMatrix n}
    (_hσ : IsFullRankDensity σ) (_hH : H.IsHermitian) :
    kappa0Form σ H =
      (Matrix.trace ((1 / 2 : ℂ) •
        (H * (H * σ⁻¹) + (H * σ⁻¹) * H))).re := by
  unfold kappa0Form
  congr 1
  simp only [Matrix.trace_smul, Matrix.trace_add, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle H σ⁻¹ H]
  ring

/-- The trace defining `kappa0Form` is real for a positive-definite reference
state and a Hermitian perturbation. -/
theorem kappa0Form_trace_im {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) (hH : H.IsHermitian) :
    (Matrix.trace (H * H * σ⁻¹)).im = 0 := by
  rw [trace_kappa0Form hH]
  exact (Complex.nonneg_iff.mp (kappa0Form_posSemidef (H := H) hσ).trace_nonneg).2.symm

theorem kappa0Form_nonneg {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) (hH : H.IsHermitian) : 0 ≤ kappa0Form σ H := by
  unfold kappa0Form
  rw [trace_kappa0Form hH]
  exact (Complex.nonneg_iff.mp (kappa0Form_posSemidef (H := H) hσ).trace_nonneg).1

private theorem kappa0Form_conjugate_ne_zero {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) (hH : H ≠ 0) : H * σ⁻¹ * Hᴴ ≠ 0 := by
  classical
  intro hzero
  apply hH
  have hcols : ∀ i : Fin n, Hᴴ *ᵥ Pi.single i 1 = 0 := by
    intro i
    by_contra hne
    have hpos := hσ.inv.re_dotProduct_pos hne
    have heq : star (Hᴴ *ᵥ Pi.single i 1) ⬝ᵥ
        (σ⁻¹ *ᵥ (Hᴴ *ᵥ Pi.single i 1)) = 0 := by
      calc
        _ = star (Pi.single i (1 : ℂ)) ⬝ᵥ
            ((H * σ⁻¹ * Hᴴ) *ᵥ Pi.single i 1) := by
          simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_vecMul, Matrix.conjTranspose_conjTranspose]
        _ = 0 := by rw [hzero]; simp
    rw [heq] at hpos
    exact (lt_irrefl 0 hpos)
  have hct : Hᴴ = 0 := Matrix.ext_of_mulVec_single fun i => by
    simpa using hcols i
  rw [← Matrix.conjTranspose_conjTranspose H, hct, Matrix.conjTranspose_zero]

theorem kappa0Form_pos {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) (hH : H.IsHermitian) (hne : H ≠ 0) :
    0 < kappa0Form σ H := by
  have hcore := kappa0Form_posSemidef (H := H) hσ
  have hcore_ne := kappa0Form_conjugate_ne_zero hσ hne
  have htr := hcore.trace_nonneg
  have htr_ne : Matrix.trace (H * σ⁻¹ * Hᴴ) ≠ 0 := by
    intro htr_zero
    exact hcore_ne (hcore.trace_eq_zero_iff.mp htr_zero)
  have hre : 0 ≤ (Matrix.trace (H * σ⁻¹ * Hᴴ)).re :=
    (Complex.nonneg_iff.mp htr).1
  have him : (Matrix.trace (H * σ⁻¹ * Hᴴ)).im = 0 :=
    (Complex.nonneg_iff.mp htr).2.symm
  have hre_ne : (Matrix.trace (H * σ⁻¹ * Hᴴ)).re ≠ 0 := by
    intro hre_zero
    apply htr_ne
    apply Complex.ext
    · simpa using hre_zero
    · simpa using him
  unfold kappa0Form
  rw [trace_kappa0Form hH]
  exact lt_of_le_of_ne hre (Ne.symm hre_ne)

theorem kappa0Form_ne_zero {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) (hH : H.IsHermitian) (hne : H ≠ 0) :
    kappa0Form σ H ≠ 0 :=
  (kappa0Form_pos hσ hH hne).ne'

@[simp] theorem kappa0Form_zero {n : ℕ} (σ : CMatrix n) :
    kappa0Form σ 0 = 0 := by
  simp [kappa0Form]

/-- Real scaling of the perturbation scales `kappa0Form` quadratically. -/
theorem kappa0Form_smul {n : ℕ} (σ H : CMatrix n) (t : ℝ) :
    kappa0Form σ (t • H) = t ^ 2 * kappa0Form σ H := by
  simp [kappa0Form, smul_smul, Matrix.trace_smul, pow_two, mul_assoc]

end

end Tensorization
