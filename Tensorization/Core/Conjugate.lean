module

public import Tensorization.Core.Density
public import Tensorization.Core.OperatorMonotone

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder Kronecker Matrix

/-- Entrywise complex conjugation, also meaningful for rectangular Kraus operators. -/
def matrixConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ :=
  A.map (starRingEnd ℂ)

@[simp] theorem matrixConj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i j) : matrixConj A i j = (starRingEnd ℂ) (A i j) := rfl

@[simp] theorem matrixConj_zero {m n : ℕ} :
    matrixConj (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  ext
  simp

@[simp] theorem matrixConj_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    matrixConj (A + B) = matrixConj A + matrixConj B := by
  ext
  simp

@[simp] theorem matrixConj_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixConj (-A) = -matrixConj A := by
  ext
  simp

@[simp] theorem matrixConj_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    matrixConj (A - B) = matrixConj A - matrixConj B := by
  ext
  simp

@[simp] theorem matrixConj_smul {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixConj (r • A) = r • matrixConj A := by
  ext i j
  simp [Complex.real_smul]

@[simp] theorem matrixConj_one {n : ℕ} : matrixConj (1 : CMatrix n) = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp] theorem matrixConj_mul {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    matrixConj (A * B) = matrixConj A * matrixConj B := by
  exact Matrix.map_mul

@[simp] theorem matrixConj_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixConj Aᴴ = (matrixConj A)ᴴ := by
  exact Matrix.conjTranspose_map _ (fun _ => by simp)

@[simp] theorem matrixConj_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixConj Aᵀ = (matrixConj A)ᵀ := rfl

@[simp] theorem matrixConj_matrixConj {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) : matrixConj (matrixConj A) = A := by
  ext
  simp

/-- Entrywise conjugation is injective. -/
theorem matrixConj_injective {m n : ℕ} :
    Function.Injective (@matrixConj m n) :=
  Function.LeftInverse.injective matrixConj_matrixConj

/-- Entrywise conjugation is surjective. -/
theorem matrixConj_surjective {m n : ℕ} :
    Function.Surjective (@matrixConj m n) :=
  Function.LeftInverse.surjective matrixConj_matrixConj

@[simp] theorem matrixConj_eq_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ} :
    matrixConj A = matrixConj B ↔ A = B := matrixConj_injective.eq_iff

@[simp] theorem matrixConj_list_sum {m n : ℕ}
    (l : List (Matrix (Fin m) (Fin n) ℂ)) :
    matrixConj l.sum = (l.map matrixConj).sum := by
  induction l with
  | nil => simp
  | cons A l ih => simp [ih]

@[simp] theorem matrixConj_trace {n : ℕ} (A : CMatrix n) :
    Matrix.trace (matrixConj A) = (starRingEnd ℂ) (Matrix.trace A) :=
  (AddMonoidHom.map_trace (starRingEnd ℂ) A).symm

/-- Entrywise conjugation is the transpose of the conjugate transpose. -/
theorem matrixConj_eq_conjTranspose_transpose {n : ℕ} (A : CMatrix n) :
    matrixConj A = Aᴴᵀ := by
  ext
  rfl

/-- Entrywise conjugation preserves Hermitian matrices. -/
theorem matrixConj_isHermitian {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian) :
    (matrixConj A).IsHermitian := by
  change (matrixConj A)ᴴ = matrixConj A
  rw [← matrixConj_conjTranspose, hA.eq]

/-- Entrywise conjugation preserves positive semidefiniteness. -/
theorem matrixConj_posSemidef {n : ℕ} {A : CMatrix n} (hA : A.PosSemidef) :
    (matrixConj A).PosSemidef := by
  rw [matrixConj_eq_conjTranspose_transpose]
  exact hA.conjTranspose.transpose

/-- Entrywise conjugation preserves positive definiteness. -/
theorem matrixConj_posDef {n : ℕ} {A : CMatrix n} (hA : A.PosDef) :
    (matrixConj A).PosDef := by
  rw [matrixConj_eq_conjTranspose_transpose]
  exact hA.conjTranspose.transpose

/-- Entrywise conjugation preserves density matrices. -/
theorem matrixConj_isDensity {n : ℕ} {ρ : CMatrix n} (hρ : IsDensity ρ) :
    IsDensity (matrixConj ρ) := by
  refine ⟨matrixConj_posSemidef hρ.1, ?_⟩
  rw [matrixConj_trace, hρ.2, map_one]

/-- Entrywise conjugation preserves full-rank density matrices. -/
theorem matrixConj_isFullRankDensity {n : ℕ} {ρ : CMatrix n}
    (hρ : IsFullRankDensity ρ) : IsFullRankDensity (matrixConj ρ) :=
  ⟨matrixConj_isDensity hρ.1, matrixConj_posDef hρ.2⟩

@[simp] theorem matrixConj_tensorMatrix {m n : ℕ} (A : CMatrix m) (B : CMatrix n) :
    matrixConj (tensorMatrix A B) = tensorMatrix (matrixConj A) (matrixConj B) := by
  ext
  simp

/-- Entrywise conjugation as a real star-algebra equivalence. -/
def matrixConjStarAlgEquiv (n : ℕ) : CMatrix n ≃⋆ₐ[ℝ] CMatrix n where
  __ := Complex.conjAe.mapMatrix
  map_smul' r A := matrixConj_smul r A
  map_star' A := by
    change matrixConj Aᴴ = (matrixConj A)ᴴ
    exact matrixConj_conjTranspose A

@[simp] theorem matrixConjStarAlgEquiv_apply {n : ℕ} (A : CMatrix n) :
    matrixConjStarAlgEquiv n A = matrixConj A := rfl

/-- Entrywise conjugation is continuous in the finite matrix topology. -/
theorem continuous_matrixConj {m n : ℕ} : Continuous (@matrixConj m n) := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_conj.comp (continuous_id.matrix_elem i j)

/-- The real star-algebra equivalence given by entrywise conjugation commutes
with the continuous functional calculus of a Hermitian matrix. -/
theorem matrixConj_cfc {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    matrixConj (cfc f A) = cfc f (matrixConj A) := by
  have hAc : (matrixConj A).IsHermitian := matrixConj_isHermitian hA
  exact (matrixConjStarAlgEquiv n).toStarAlgHom.map_cfc f A
    (continuousOn_matrix_spectrum A f) continuous_matrixConj
    hA.isSelfAdjoint hAc.isSelfAdjoint

/-- The total Hermitian functional calculus commutes with entrywise conjugation. -/
theorem matrixConj_hermitianCFC {n : ℕ} (f : ℝ → ℝ) (A : CMatrix n) :
    matrixConj (hermitianCFC f A) = hermitianCFC f (matrixConj A) := by
  by_cases hA : A.IsHermitian
  · have hAc : (matrixConj A).IsHermitian := matrixConj_isHermitian hA
    rw [hermitianCFC_eq _ hA, hermitianCFC_eq _ hAc, ← hA.cfc_eq, ← hAc.cfc_eq]
    exact matrixConj_cfc hA f
  · have hAc : ¬(matrixConj A).IsHermitian := by
      intro h
      apply hA
      have h' := matrixConj_isHermitian h
      simpa only [matrixConj_matrixConj] using h'
    simp [hermitianCFC, hA, hAc]

namespace QuantumChannel

@[simp] theorem matrixConj_tensorRect {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    matrixConj (tensorRect A B) = tensorRect (matrixConj A) (matrixConj B) := by
  ext
  simp [tensorRect, Matrix.reindex_apply]

/-- The channel whose Kraus operators are the entrywise conjugates of the
original Kraus operators. -/
def conjugate {n m : ℕ} (E : QuantumChannel n m) : QuantumChannel n m where
  kraus := E.kraus.map matrixConj
  tracePreserving := by
    have h := congrArg matrixConj E.tracePreserving
    rw [matrixConj_list_sum, matrixConj_one] at h
    simpa only [List.map_map, Function.comp_def, matrixConj_mul,
      matrixConj_conjTranspose] using h

/-- Conjugating the input and output identifies channel application with the
action of the channel with conjugated Kraus operators. -/
@[simp] theorem conjugate_apply {n m : ℕ} (E : QuantumChannel n m) (X : CMatrix n) :
    E.conjugate.apply (matrixConj X) = matrixConj (E.apply X) := by
  simp only [conjugate, apply, List.map_map, Function.comp_def]
  rw [matrixConj_list_sum]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro K _
  simp only [matrixConj_mul, matrixConj_conjTranspose]

/-- Channel conjugation is involutive. -/
@[simp] theorem conjugate_conjugate {n m : ℕ} (E : QuantumChannel n m) :
    E.conjugate.conjugate = E := by
  cases E
  simp [conjugate, List.map_map, Function.comp_def]

/-- Conjugation commutes with the Kraus tensor product of channels. -/
@[simp] theorem conjugate_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂) :
    E₁.conjugate.tensor E₂.conjugate = (E₁.tensor E₂).conjugate := by
  cases E₁
  cases E₂
  simp [conjugate, tensor, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]

/-- Conjugate tensor channels act by conjugating the original tensor action. -/
@[simp] theorem conjugate_tensor_apply {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (X : CMatrix (n₁ * n₂)) :
    (E₁.conjugate.tensor E₂.conjugate).apply (matrixConj X) =
      matrixConj ((E₁.tensor E₂).apply X) := by
  rw [conjugate_tensor, conjugate_apply]

end QuantumChannel

end

end Tensorization
