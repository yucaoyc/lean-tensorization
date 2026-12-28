module

public import Tensorization.Core.Matrix

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder Matrix

def pauliX : CMatrix 2 := !![0, 1; 1, 0]
def pauliY : CMatrix 2 := !![0, -Complex.I; Complex.I, 0]
def pauliZ : CMatrix 2 := !![1, 0; 0, -1]

def qubitSigma (s : ℝ) : CMatrix 2 :=
  !![(1 + s) / 2, 0; 0, (1 - s) / 2]

theorem pauliX_sq : pauliX * pauliX = (1 : CMatrix 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_sq : pauliY * pauliY = (1 : CMatrix 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliY, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem pauliZ_sq : pauliZ * pauliZ = (1 : CMatrix 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

theorem qubitSigma_eq_diagonal (s : ℝ) :
    qubitSigma s = Matrix.diagonal
      ![(((1 + s) / 2 : ℝ) : ℂ), (((1 - s) / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitSigma, Matrix.diagonal]

theorem qubitSigma_isFullRankDensity {s : ℝ}
    (hs₀ : -1 < s) (hs₁ : s < 1) : IsFullRankDensity (qubitSigma s) := by
  have hpos : (qubitSigma s).PosDef := by
    rw [qubitSigma_eq_diagonal]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · simpa using Complex.zero_lt_real.mpr (show (0 : ℝ) < (1 + s) / 2 by linarith)
    · simpa using Complex.zero_lt_real.mpr (show (0 : ℝ) < (1 - s) / 2 by linarith)
  refine ⟨⟨hpos.posSemidef, ?_⟩, hpos⟩
  rw [qubitSigma_eq_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_add]
  norm_cast
  ring

/-- The `X ⊗ X - Y ⊗ Y` witness in arXiv:2608.13204, `prop::chisq`. -/
def bipartiteWitness : CMatrix (2 * 2) :=
  tensorMatrix pauliX pauliX - tensorMatrix pauliY pauliY

theorem bipartiteWitness_sq :
    bipartiteWitness * bipartiteWitness =
      2 • (1 + tensorMatrix pauliZ pauliZ) := by
  have hXY : tensorMatrix (Complex.I • pauliZ) (Complex.I • pauliZ) =
      -tensorMatrix pauliZ pauliZ := by
    rw [tensorMatrix_smul_left, tensorMatrix_smul_right, smul_smul]
    simp [Complex.I_mul_I]
  have hYX : tensorMatrix ((-Complex.I) • pauliZ) ((-Complex.I) • pauliZ) =
      -tensorMatrix pauliZ pauliZ := by
    rw [tensorMatrix_smul_left, tensorMatrix_smul_right, smul_smul]
    simp [Complex.I_mul_I]
  simp only [bipartiteWitness, sub_mul, mul_sub, tensorMatrix_mul,
    pauliX_sq, pauliY_sq, pauliX_mul_pauliY, pauliY_mul_pauliX, hXY, hYX,
    tensorMatrix_one, sub_neg_eq_add, two_smul, smul_add]
  abel

theorem bipartiteWitness_isHermitian : bipartiteWitness.IsHermitian := by
  change bipartiteWitnessᴴ = bipartiteWitness
  rw [bipartiteWitness, Matrix.conjTranspose_sub,
    tensorMatrix_conjTranspose, tensorMatrix_conjTranspose]
  rw [pauliX_isHermitian, pauliY_isHermitian]

@[simp] theorem bipartiteWitness_trace : Matrix.trace bipartiteWitness = 0 := by
  rw [bipartiteWitness, Matrix.trace_sub, tensorMatrix_trace, tensorMatrix_trace]
  norm_num [pauliX, pauliY, Matrix.trace, Fin.sum_univ_two]

theorem bipartiteWitness_ne_zero : bipartiteWitness ≠ 0 := by
  intro h
  have hentry := congr_fun (congr_fun h (0 : Fin (2 * 2))) (3 : Fin (2 * 2))
  norm_num [bipartiteWitness, tensorMatrix, tensorFinEquiv, finProdFinEquiv,
    Fin.divNat, Fin.modNat, pauliX, pauliY] at hentry

end

end Tensorization
