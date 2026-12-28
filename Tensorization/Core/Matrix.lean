module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Tensorization

open scoped ComplexOrder Kronecker Matrix

abbrev CMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsDensity {n : ℕ} (A : CMatrix n) : Prop :=
  A.PosSemidef ∧ Matrix.trace A = 1

def IsFullRankDensity {n : ℕ} (A : CMatrix n) : Prop :=
  IsDensity A ∧ A.PosDef

/-- The canonical quotient/remainder reindexing of a flattened finite product. -/
def tensorFinEquiv (m n : ℕ) : Fin (m * n) ≃ Fin m × Fin n :=
  finProdFinEquiv.symm

/-- The Kronecker product on flattened finite products. -/
def tensorMatrix {m n : ℕ} (A : CMatrix m) (B : CMatrix n) : CMatrix (m * n) :=
  Matrix.reindex (tensorFinEquiv m n).symm (tensorFinEquiv m n).symm (A ⊗ₖ B)

@[simp] theorem tensorMatrix_apply {m n : ℕ} (A : CMatrix m) (B : CMatrix n)
    (i j : Fin (m * n)) :
    tensorMatrix A B i j =
      A ((tensorFinEquiv m n) i).1 ((tensorFinEquiv m n) j).1 *
        B ((tensorFinEquiv m n) i).2 ((tensorFinEquiv m n) j).2 :=
  rfl

@[simp] theorem tensorMatrix_zero_left {m n : ℕ} (B : CMatrix n) :
    tensorMatrix (0 : CMatrix m) B = 0 := by
  ext
  simp

@[simp] theorem tensorMatrix_zero_right {m n : ℕ} (A : CMatrix m) :
    tensorMatrix A (0 : CMatrix n) = 0 := by
  ext
  simp

@[simp] theorem tensorMatrix_add_left {m n : ℕ} (A₁ A₂ : CMatrix m) (B : CMatrix n) :
    tensorMatrix (A₁ + A₂) B = tensorMatrix A₁ B + tensorMatrix A₂ B := by
  ext
  simp [add_mul]

@[simp] theorem tensorMatrix_add_right {m n : ℕ} (A : CMatrix m) (B₁ B₂ : CMatrix n) :
    tensorMatrix A (B₁ + B₂) = tensorMatrix A B₁ + tensorMatrix A B₂ := by
  ext
  simp [mul_add]

@[simp] theorem tensorMatrix_neg_left {m n : ℕ} (A : CMatrix m) (B : CMatrix n) :
    tensorMatrix (-A) B = -tensorMatrix A B := by
  ext
  simp

@[simp] theorem tensorMatrix_neg_right {m n : ℕ} (A : CMatrix m) (B : CMatrix n) :
    tensorMatrix A (-B) = -tensorMatrix A B := by
  ext
  simp

@[simp] theorem tensorMatrix_sub_left {m n : ℕ} (A₁ A₂ : CMatrix m) (B : CMatrix n) :
    tensorMatrix (A₁ - A₂) B = tensorMatrix A₁ B - tensorMatrix A₂ B := by
  ext
  simp [sub_mul]

@[simp] theorem tensorMatrix_sub_right {m n : ℕ} (A : CMatrix m) (B₁ B₂ : CMatrix n) :
    tensorMatrix A (B₁ - B₂) = tensorMatrix A B₁ - tensorMatrix A B₂ := by
  ext
  simp [mul_sub]

theorem tensorMatrix_smul_left {R : Type*} [SMul R ℂ] [IsScalarTower R ℂ ℂ]
    {m n : ℕ} (r : R) (A : CMatrix m) (B : CMatrix n) :
    tensorMatrix (r • A) B = r • tensorMatrix A B := by
  ext
  simp [smul_mul_assoc]

theorem tensorMatrix_smul_right {R : Type*} [SMul R ℂ] [SMulCommClass R ℂ ℂ]
    {m n : ℕ} (r : R) (A : CMatrix m) (B : CMatrix n) :
    tensorMatrix A (r • B) = r • tensorMatrix A B := by
  ext
  simp [mul_smul_comm]

@[simp] theorem tensorMatrix_one (m n : ℕ) :
    tensorMatrix (1 : CMatrix m) (1 : CMatrix n) = 1 := by
  ext i j
  simp [tensorMatrix, Matrix.one_apply]

theorem tensorMatrix_mul {m n : ℕ} (A C : CMatrix m) (B D : CMatrix n) :
    tensorMatrix A B * tensorMatrix C D = tensorMatrix (A * C) (B * D) := by
  change (Matrix.reindexRingEquiv ℂ (tensorFinEquiv m n).symm) (A ⊗ₖ B) *
    (Matrix.reindexRingEquiv ℂ (tensorFinEquiv m n).symm) (C ⊗ₖ D) =
      (Matrix.reindexRingEquiv ℂ (tensorFinEquiv m n).symm) ((A * C) ⊗ₖ (B * D))
  rw [← map_mul, Matrix.mul_kronecker_mul]

@[simp] theorem tensorMatrix_trace {m n : ℕ} (A : CMatrix m) (B : CMatrix n) :
    Matrix.trace (tensorMatrix A B) = Matrix.trace A * Matrix.trace B := by
  change (∑ i : Fin (m * n),
    (A ⊗ₖ B) ((tensorFinEquiv m n) i) ((tensorFinEquiv m n) i)) =
      Matrix.trace A * Matrix.trace B
  calc
    _ = ∑ ij : Fin m × Fin n, (A ⊗ₖ B) ij ij :=
      (tensorFinEquiv m n).sum_comp _
    _ = Matrix.trace A * Matrix.trace B := Matrix.trace_kronecker A B

@[simp] theorem tensorMatrix_inv {m n : ℕ} (A : CMatrix m) (B : CMatrix n) :
    (tensorMatrix A B)⁻¹ = tensorMatrix A⁻¹ B⁻¹ := by
  rw [tensorMatrix, tensorMatrix, Matrix.inv_reindex, Matrix.inv_kronecker]

@[simp] theorem tensorMatrix_conjTranspose {m n : ℕ} (A : CMatrix m) (B : CMatrix n) :
    (tensorMatrix A B)ᴴ = tensorMatrix Aᴴ Bᴴ := by
  rw [tensorMatrix, tensorMatrix, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker]

/-- The canonical associativity equivalence for flattened finite products. -/
def tensorFinAssoc (m n p : ℕ) : Fin ((m * n) * p) ≃ Fin (m * (n * p)) :=
  (tensorFinEquiv (m * n) p).trans
    (((tensorFinEquiv m n).prodCongr (Equiv.refl (Fin p))).trans
      ((Equiv.prodAssoc (Fin m) (Fin n) (Fin p)).trans
        (((Equiv.refl (Fin m)).prodCongr (tensorFinEquiv n p).symm).trans
          (tensorFinEquiv m (n * p)).symm)))

/-- Flattened Kronecker products cohere with canonical associativity reindexing. -/
theorem tensorMatrix_assoc {m n p : ℕ}
    (A : CMatrix m) (B : CMatrix n) (C : CMatrix p) :
    Matrix.reindex (tensorFinAssoc m n p) (tensorFinAssoc m n p)
      (tensorMatrix (tensorMatrix A B) C) = tensorMatrix A (tensorMatrix B C) := by
  let reindexLeft : Fin ((m * n) * p) → (Fin m × Fin n) × Fin p := fun i =>
    (tensorFinEquiv m n).prodCongr (Equiv.refl (Fin p)) (tensorFinEquiv (m * n) p i)
  ext i j
  have h := congr_fun (congr_fun (Matrix.kronecker_assoc A B C)
    (Equiv.prodAssoc (Fin m) (Fin n) (Fin p)
      (reindexLeft ((tensorFinAssoc m n p).symm i))))
    (Equiv.prodAssoc (Fin m) (Fin n) (Fin p)
      (reindexLeft ((tensorFinAssoc m n p).symm j)))
  simpa [tensorMatrix, tensorFinAssoc, Matrix.reindex_apply, reindexLeft] using h

end Tensorization
