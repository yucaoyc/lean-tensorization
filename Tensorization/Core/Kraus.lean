module

public import Tensorization.Core.Matrix
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder Kronecker Matrix

/-- A finite-dimensional quantum channel presented by Kraus operators. -/
structure QuantumChannel (n m : ℕ) where
  kraus : List (Matrix (Fin m) (Fin n) ℂ)
  tracePreserving :
    (kraus.map fun K => K.conjTranspose * K).sum = 1

namespace QuantumChannel

/-- The action of a Kraus channel on a matrix. -/
def apply {n m : ℕ} (E : QuantumChannel n m) (X : CMatrix n) : CMatrix m :=
  (E.kraus.map fun (K : Matrix (Fin m) (Fin n) ℂ) => K * X * K.conjTranspose).sum

@[simp] theorem map_zero {n m : ℕ} (E : QuantumChannel n m) :
    E.apply 0 = 0 := by
  simp [apply]

@[simp] theorem map_add {n m : ℕ} (E : QuantumChannel n m) (X Y : CMatrix n) :
    E.apply (X + Y) = E.apply X + E.apply Y := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, List.sum_map_add]

@[simp] theorem map_neg {n m : ℕ} (E : QuantumChannel n m) (X : CMatrix n) :
    E.apply (-X) = -E.apply X := by
  simp only [apply, Matrix.mul_neg, Matrix.neg_mul, List.sum_neg, List.map_map]
  rfl

@[simp] theorem map_sub {n m : ℕ} (E : QuantumChannel n m) (X Y : CMatrix n) :
    E.apply (X - Y) = E.apply X - E.apply Y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, map_add, map_neg]

@[simp] theorem map_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ]
    [SMulCommClass R ℂ ℂ] [IsScalarTower R ℂ ℂ]
    {n m : ℕ} (E : QuantumChannel n m) (r : R) (X : CMatrix n) :
    E.apply (r • X) = r • E.apply X := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, List.smul_sum, List.map_map]
  rfl

/-- Channel application is continuous in the finite matrix topology. -/
theorem continuous_apply {n m : ℕ} (E : QuantumChannel n m) :
    Continuous E.apply := by
  unfold QuantumChannel.apply
  generalize E.kraus = l
  induction l with
  | nil =>
      simpa only [List.map_nil, List.sum_nil] using
        (continuous_const : Continuous fun _ : CMatrix n => (0 : CMatrix m))
  | cons K l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (by fun_prop : Continuous fun X : CMatrix n => K * X * Kᴴ).add ih

@[simp] theorem trace_apply {n m : ℕ} (E : QuantumChannel n m) (X : CMatrix n) :
    Matrix.trace (E.apply X) = Matrix.trace X := by
  rw [apply, Matrix.trace_list_sum, List.map_map]
  calc
    (E.kraus.map fun K => Matrix.trace (K * X * K.conjTranspose)).sum =
        (E.kraus.map fun (K : Matrix (Fin m) (Fin n) ℂ) =>
          Matrix.trace (K.conjTranspose * K * X)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro K _
      exact Matrix.trace_mul_cycle K X Kᴴ
    _ = Matrix.trace (E.kraus.map fun (K : Matrix (Fin m) (Fin n) ℂ) =>
        K.conjTranspose * K * X).sum := by
      rw [Matrix.trace_list_sum, List.map_map]
      rfl
    _ = Matrix.trace ((E.kraus.map fun (K : Matrix (Fin m) (Fin n) ℂ) =>
        K.conjTranspose * K).sum * X) := by
      rw [List.sum_map_mul_right]
    _ = Matrix.trace X := by rw [E.tracePreserving, Matrix.one_mul]

/-- Every Kraus channel is positive. -/
theorem apply_posSemidef {n m : ℕ} (E : QuantumChannel n m) {X : CMatrix n}
    (hX : X.PosSemidef) : (E.apply X).PosSemidef := by
  rw [apply]
  apply (Matrix.PosSemidef.addSubmonoid (Fin m) ℂ).list_sum_mem
  intro Y hY
  obtain ⟨K, _, rfl⟩ := List.mem_map.mp hY
  exact hX.mul_mul_conjTranspose_same K

/-- The identity channel on an `n`-dimensional matrix algebra. -/
def identity (n : ℕ) : QuantumChannel n n where
  kraus := [1]
  tracePreserving := by simp

@[simp] theorem identity_apply {n : ℕ} (X : CMatrix n) :
    (identity n).apply X = X := by
  simp [identity, apply]

def tensorRect {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℂ :=
  Matrix.reindex (tensorFinEquiv m₁ m₂).symm (tensorFinEquiv n₁ n₂).symm (A ⊗ₖ B)

private theorem tensorRect_conjTranspose {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (tensorRect A B)ᴴ = tensorRect Aᴴ Bᴴ := by
  rw [tensorRect, tensorRect, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker]

private theorem tensorRect_mul {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (C : Matrix (Fin n₁) (Fin p₁) ℂ)
    (B : Matrix (Fin m₂) (Fin n₂) ℂ) (D : Matrix (Fin n₂) (Fin p₂) ℂ) :
    tensorRect A B * tensorRect C D = tensorRect (A * C) (B * D) := by
  change (Matrix.reindexLinearEquiv ℂ ℂ (tensorFinEquiv m₁ m₂).symm
      (tensorFinEquiv n₁ n₂).symm) (A ⊗ₖ B) *
    (Matrix.reindexLinearEquiv ℂ ℂ (tensorFinEquiv n₁ n₂).symm
      (tensorFinEquiv p₁ p₂).symm) (C ⊗ₖ D) =
    (Matrix.reindexLinearEquiv ℂ ℂ (tensorFinEquiv m₁ m₂).symm
      (tensorFinEquiv p₁ p₂).symm) ((A * C) ⊗ₖ (B * D))
  rw [Matrix.reindexLinearEquiv_mul, Matrix.mul_kronecker_mul]

private theorem tensor_completeness_right {n₁ m₁ n₂ m₂ : ℕ}
    (K₁ : Matrix (Fin m₁) (Fin n₁) ℂ)
    (l₂ : List (Matrix (Fin m₂) (Fin n₂) ℂ)) :
    ((l₂.map fun K₂ => tensorRect K₁ K₂).map fun T => Tᴴ * T).sum =
      tensorMatrix (K₁ᴴ * K₁) (l₂.map fun K₂ => K₂ᴴ * K₂).sum := by
  induction l₂ with
  | nil => simp
  | cons K₂ l₂ ih =>
      simp only [List.map_cons, List.sum_cons, tensorRect_conjTranspose,
        tensorRect_mul, ih, tensorMatrix_add_right]
      rfl

private theorem tensor_completeness {n₁ m₁ n₂ m₂ : ℕ}
    (l₁ : List (Matrix (Fin m₁) (Fin n₁) ℂ))
    (l₂ : List (Matrix (Fin m₂) (Fin n₂) ℂ)) :
    ((l₁.flatMap fun K₁ => l₂.map fun K₂ => tensorRect K₁ K₂).map
      fun T => Tᴴ * T).sum =
        tensorMatrix (l₁.map fun K₁ => K₁ᴴ * K₁).sum
          (l₂.map fun K₂ => K₂ᴴ * K₂).sum := by
  induction l₁ with
  | nil => simp
  | cons K₁ l₁ ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        tensor_completeness_right, ih, List.map_cons, List.sum_cons,
        tensorMatrix_add_left]

/-- The tensor product of two channels, with pairwise tensor products of Kraus operators. -/
def tensor {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂) :
    QuantumChannel (n₁ * n₂) (m₁ * m₂) where
  kraus := E₁.kraus.flatMap fun K₁ => E₂.kraus.map fun K₂ => tensorRect K₁ K₂
  tracePreserving := by
    rw [tensor_completeness, E₁.tracePreserving, E₂.tracePreserving,
      tensorMatrix_one]

private theorem tensor_apply_right {n₁ m₁ n₂ m₂ : ℕ}
    (K₁ : Matrix (Fin m₁) (Fin n₁) ℂ)
    (l₂ : List (Matrix (Fin m₂) (Fin n₂) ℂ))
    (A : CMatrix n₁) (B : CMatrix n₂) :
    ((l₂.map fun K₂ => tensorRect K₁ K₂).map
      fun T => T * tensorMatrix A B * Tᴴ).sum =
        tensorMatrix (K₁ * A * K₁ᴴ) (l₂.map fun K₂ => K₂ * B * K₂ᴴ).sum := by
  induction l₂ with
  | nil => simp
  | cons K₂ l₂ ih =>
      simp only [List.map_cons, List.sum_cons, tensorRect_conjTranspose]
      change tensorRect K₁ K₂ * tensorRect A B * tensorRect K₁ᴴ K₂ᴴ +
          ((l₂.map fun K₂ => tensorRect K₁ K₂).map
            fun T => T * tensorMatrix A B * Tᴴ).sum = _
      rw [tensorRect_mul, tensorRect_mul, ih, tensorMatrix_add_right]
      rfl

private theorem tensor_apply_sum {n₁ m₁ n₂ m₂ : ℕ}
    (l₁ : List (Matrix (Fin m₁) (Fin n₁) ℂ))
    (l₂ : List (Matrix (Fin m₂) (Fin n₂) ℂ))
    (A : CMatrix n₁) (B : CMatrix n₂) :
    ((l₁.flatMap fun K₁ => l₂.map fun K₂ => tensorRect K₁ K₂).map
      fun T => T * tensorMatrix A B * Tᴴ).sum =
        tensorMatrix (l₁.map fun K₁ => K₁ * A * K₁ᴴ).sum
          (l₂.map fun K₂ => K₂ * B * K₂ᴴ).sum := by
  induction l₁ with
  | nil => simp
  | cons K₁ l₁ ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        tensor_apply_right, ih, List.map_cons, List.sum_cons,
        tensorMatrix_add_left]

@[simp] theorem apply_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (A : CMatrix n₁) (B : CMatrix n₂) :
    (E₁.tensor E₂).apply (tensorMatrix A B) =
      tensorMatrix (E₁.apply A) (E₂.apply B) := by
  exact tensor_apply_sum E₁.kraus E₂.kraus A B

theorem tensorMatrix_single {n₁ n₂ : ℕ}
    (i₁ j₁ : Fin n₁) (i₂ j₂ : Fin n₂) (a b : ℂ) :
    tensorMatrix (Matrix.single i₁ j₁ a) (Matrix.single i₂ j₂ b) =
      Matrix.single ((tensorFinEquiv n₁ n₂).symm (i₁, i₂))
        ((tensorFinEquiv n₁ n₂).symm (j₁, j₂)) (a * b) := by
  rw [tensorMatrix, Matrix.single_kronecker_single]
  ext i j
  simp [Matrix.reindex_apply, Matrix.single, Equiv.symm_apply_eq]

/-- Tensor-channel actions on arbitrary global matrices are determined by the
factor actions on arbitrary local matrices. -/
theorem tensor_apply_ext {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ F₁ : QuantumChannel n₁ m₁) (E₂ F₂ : QuantumChannel n₂ m₂)
    (h₁ : ∀ A, E₁.apply A = F₁.apply A) (h₂ : ∀ B, E₂.apply B = F₂.apply B)
    (X : CMatrix (n₁ * n₂)) :
    (E₁.tensor E₂).apply X = (F₁.tensor F₂).apply X := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => simp [hX, hY]
  | h_std_basis i j x =>
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (tensorFinEquiv n₁ n₂).symm.surjective i
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (tensorFinEquiv n₁ n₂).symm.surjective j
      have hs := tensorMatrix_single i₁ j₁ i₂ j₂ x 1
      simp only [mul_one] at hs
      rw [← hs, apply_tensor, apply_tensor, h₁, h₂]

/-- Ampliation by an identity channel on a `k`-dimensional system. -/
def ampliate {n m : ℕ} (k : ℕ) (E : QuantumChannel n m) :
    QuantumChannel (k * n) (k * m) :=
  (identity k).tensor E

/-- Complete positivity in the finite Kraus/ampliation characterization. -/
theorem completelyPositive {n m : ℕ} (E : QuantumChannel n m) (k : ℕ)
    {X : CMatrix (k * n)} (hX : X.PosSemidef) :
    ((E.ampliate k).apply X).PosSemidef :=
  apply_posSemidef _ hX

end QuantumChannel

end

end Tensorization
