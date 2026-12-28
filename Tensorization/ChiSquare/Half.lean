module

public import Tensorization.ChiSquare.Variational
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.MatrixAlgebra

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix Kronecker InnerProductSpace
open scoped ComplexStarModule TensorProduct
open Module

section HalfWeight

open scoped Matrix.Norms.L2Operator

private theorem cfc_extendPH_sqrt {n : ℕ} {A : CMatrix n} (hA : A.PosDef) :
    hA.isHermitian.cfc (extendPH (fun x : PH => Real.sqrt x)) = A ^ (1 / 2 : ℝ) := by
  rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, ← hA.isHermitian.cfc_eq]
  apply cfc_congr
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [extendPH_of_pos (fun x : PH => Real.sqrt x) ⟨_, hA.eigenvalues_pos i⟩]
  simpa using Real.sqrt_eq_rpow (hA.isHermitian.eigenvalues i)

set_option maxHeartbeats 800000 in
private theorem operatorMonotone_extendPH_sqrt :
    OperatorMonotone (extendPH (fun x : PH => Real.sqrt x)) := by
  intro n A B hA hB hAB
  rw [cfc_extendPH_sqrt hA, cfc_extendPH_sqrt hB]
  exact CFC.rpow_le_rpow (by constructor <;> norm_num) hAB

private theorem operatorAntitone_kappaHalf : OperatorAntitone kappaHalf := by
  have hanti := operatorAntitone_inv_of_monotone operatorMonotone_extendPH_sqrt
    (fun x => Real.sqrt_pos.mpr x.property)
  intro n
  apply matrixAntitone_congr_on (hanti n)
  intro x hx
  rw [extendPH_of_pos (fun x : PH => (Real.sqrt x)⁻¹) ⟨x, hx⟩]
  rw [kappaHalf, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

/-- The inverse-square-root weight `κ₁/₂` belongs to the paper's class `K`.
All fields are proved internally using square-root operator monotonicity and
inversion antitonicity. -/
noncomputable def kappaHalfWeight : WeightFunction where
  toFun := kappaHalf
  positive hx := Real.rpow_pos_of_pos hx _
  neg_operatorMonotone := by
    intro n
    exact (matrixAntitone_iff_matrixMonotone_neg kappaHalf).mp
      (operatorAntitone_kappaHalf n)
  normalized := by simp [kappaHalf]
  inversion {x} hx := by
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    rw [kappaHalf, kappaHalf, Real.rpow_neg hx.le,
      Real.rpow_neg (inv_nonneg.mpr hx.le), Real.inv_rpow hx.le, inv_inv,
      ← Real.sqrt_eq_rpow]
    calc
      x * (Real.sqrt x)⁻¹ = (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
        rw [Real.mul_self_sqrt hx.le]
      _ = Real.sqrt x := by field_simp [hs.ne']

@[simp] theorem kappaHalfWeight_toFun : kappaHalfWeight.toFun = kappaHalf := rfl

end HalfWeight

theorem isFullRankDensity_tensor {n₁ n₂ : ℕ} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂) :
    IsFullRankDensity (tensorMatrix σ₁ σ₂) := by
  refine ⟨⟨tensorMatrix_posSemidef hσ₁.1.1 hσ₂.1.1, ?_⟩,
    tensorMatrix_posDef hσ₁.2 hσ₂.2⟩
  rw [tensorMatrix_trace, hσ₁.1.2, hσ₂.1.2, mul_one]

private theorem IsFullRankDensity.ne_zero {n : ℕ} {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) : σ ≠ 0 := by
  intro hzero
  have htrace := hσ.1.2
  rw [hzero, Matrix.trace_zero] at htrace
  exact zero_ne_one htrace

theorem tensorMatrix_ne_zero {n₁ n₂ : ℕ} {A : CMatrix n₁} {B : CMatrix n₂}
    (hA : A ≠ 0) (hB : B ≠ 0) : tensorMatrix A B ≠ 0 := by
  classical
  obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra h
    apply hB
    ext k l
    by_contra hkl
    exact h ⟨k, l, hkl⟩
  intro hzero
  apply hA
  ext i j
  change A i j = 0
  have hentry := congr_fun (congr_fun hzero
    ((tensorFinEquiv n₁ n₂).symm (i, k)))
    ((tensorFinEquiv n₁ n₂).symm (j, l))
  simp only [tensorMatrix_apply, Equiv.apply_symm_apply, Matrix.zero_apply] at hentry
  exact (mul_eq_zero.mp hentry).resolve_right hkl

theorem tensorMatrix_isHermitian {n₁ n₂ : ℕ} {A : CMatrix n₁} {B : CMatrix n₂}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (tensorMatrix A B).IsHermitian := by
  change (tensorMatrix A B)ᴴ = tensorMatrix A B
  rw [tensorMatrix_conjTranspose, hA.eq, hB.eq]

/-- First partial-product identity for the weighted quadratic form. -/
theorem chiSqForm_tensor_left {n₁ n₂ : ℕ} (κ : ℝ → ℝ)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂} (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (htr : Matrix.trace σ₂ = 1) (A : CMatrix n₁) :
    chiSqForm κ (tensorMatrix σ₁ σ₂) (tensorMatrix A σ₂) = chiSqForm κ σ₁ A := by
  rw [chiSqForm_eq_trace_Omega _ (tensorMatrix_posDef hσ₁ hσ₂),
    chiSqForm_eq_trace_Omega _ hσ₁, Omega_tensor_left κ hσ₁ hσ₂,
    tensorMatrix_conjTranspose, tensorMatrix_mul, tensorMatrix_trace]
  simp [hσ₂.isHermitian.eq, htr]

/-- Second partial-product identity for the weighted quadratic form. -/
theorem chiSqForm_tensor_right {n₁ n₂ : ℕ} (κ : ℝ → ℝ)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂} (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (htr : Matrix.trace σ₁ = 1) (B : CMatrix n₂) :
    chiSqForm κ (tensorMatrix σ₁ σ₂) (tensorMatrix σ₁ B) = chiSqForm κ σ₂ B := by
  rw [chiSqForm_eq_trace_Omega _ (tensorMatrix_posDef hσ₁ hσ₂),
    chiSqForm_eq_trace_Omega _ hσ₂, Omega_tensor_right κ hσ₁ hσ₂,
    tensorMatrix_conjTranspose, tensorMatrix_mul, tensorMatrix_trace]
  simp [hσ₁.isHermitian.eq, htr]

private theorem chiSq_rayleigh_ratio_mem_tensor_left {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction) (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) {r : ℝ}
    (hr : ∃ A : CMatrix n₁, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E₁.apply σ₁) (E₁.apply A) / chiSqForm κ.toFun σ₁ A) :
    ∃ C : CMatrix (n₁ * n₂), C.IsHermitian ∧ Matrix.trace C = 0 ∧ C ≠ 0 ∧
      r = chiSqForm κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply C) /
          chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) C := by
  obtain ⟨A, hA, htr, hne, rfl⟩ := hr
  refine ⟨tensorMatrix A σ₂, tensorMatrix_isHermitian hA hσ₂.2.isHermitian, ?_,
    tensorMatrix_ne_zero hne hσ₂.ne_zero, ?_⟩
  · rw [tensorMatrix_trace, htr, hσ₂.1.2, zero_mul]
  · simp only [QuantumChannel.apply_tensor]
    rw [chiSqForm_tensor_left κ.toFun hEσ₁.2 hEσ₂.2 hEσ₂.1.2,
      chiSqForm_tensor_left κ.toFun hσ₁.2 hσ₂.2 hσ₂.1.2]

private theorem chiSq_rayleigh_ratio_mem_tensor_right {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction) (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) {r : ℝ}
    (hr : ∃ B : CMatrix n₂, B.IsHermitian ∧ Matrix.trace B = 0 ∧ B ≠ 0 ∧
      r = chiSqForm κ.toFun (E₂.apply σ₂) (E₂.apply B) / chiSqForm κ.toFun σ₂ B) :
    ∃ C : CMatrix (n₁ * n₂), C.IsHermitian ∧ Matrix.trace C = 0 ∧ C ≠ 0 ∧
      r = chiSqForm κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply C) /
          chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) C := by
  obtain ⟨B, hB, htr, hne, rfl⟩ := hr
  refine ⟨tensorMatrix σ₁ B, tensorMatrix_isHermitian hσ₁.2.isHermitian hB, ?_,
    tensorMatrix_ne_zero hσ₁.ne_zero hne, ?_⟩
  · rw [tensorMatrix_trace, hσ₁.1.2, htr, one_mul]
  · simp only [QuantumChannel.apply_tensor]
    rw [chiSqForm_tensor_right κ.toFun hEσ₁.2 hEσ₂.2 hEσ₁.1.2,
      chiSqForm_tensor_right κ.toFun hσ₁.2 hσ₂.2 hσ₁.1.2]

/-- The first local coefficient is a lower bound for the product coefficient. -/
theorem chiSqStateSDPI_tensor_left_le {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction) (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) :
    chiSqStateSDPI κ E₁ σ₁ ≤
      chiSqStateSDPI κ (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) := by
  have hin := isFullRankDensity_tensor hσ₁ hσ₂
  have hout : IsFullRankDensity ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂)) := by
    rw [QuantumChannel.apply_tensor]
    exact isFullRankDensity_tensor hEσ₁ hEσ₂
  rw [chiSqStateSDPI_eq_chiSqRayleighSDPI κ E₁ hσ₁ hEσ₁.2,
    chiSqStateSDPI_eq_chiSqRayleighSDPI κ (E₁.tensor E₂) hin hout.2]
  unfold chiSqRayleighSDPI
  by_cases hne : {r : ℝ | ∃ A : CMatrix n₁, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E₁.apply σ₁) (E₁.apply A) /
        chiSqForm κ.toFun σ₁ A}.Nonempty
  · apply csSup_le hne
    intro r hr
    exact le_csSup (chiSq_rayleigh_ratioSet_bddAbove κ (E₁.tensor E₂) hin.2 hout.2)
      (chiSq_rayleigh_ratio_mem_tensor_left κ E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂ hr)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact chiSqRayleighSDPI_nonneg κ (E₁.tensor E₂) hin.2 hout.2

/-- The second local coefficient is a lower bound for the product coefficient. -/
theorem chiSqStateSDPI_tensor_right_le {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction) (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) :
    chiSqStateSDPI κ E₂ σ₂ ≤
      chiSqStateSDPI κ (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) := by
  have hin := isFullRankDensity_tensor hσ₁ hσ₂
  have hout : IsFullRankDensity ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂)) := by
    rw [QuantumChannel.apply_tensor]
    exact isFullRankDensity_tensor hEσ₁ hEσ₂
  rw [chiSqStateSDPI_eq_chiSqRayleighSDPI κ E₂ hσ₂ hEσ₂.2,
    chiSqStateSDPI_eq_chiSqRayleighSDPI κ (E₁.tensor E₂) hin hout.2]
  unfold chiSqRayleighSDPI
  by_cases hne : {r : ℝ | ∃ B : CMatrix n₂, B.IsHermitian ∧ Matrix.trace B = 0 ∧ B ≠ 0 ∧
      r = chiSqForm κ.toFun (E₂.apply σ₂) (E₂.apply B) /
        chiSqForm κ.toFun σ₂ B}.Nonempty
  · apply csSup_le hne
    intro r hr
    exact le_csSup (chiSq_rayleigh_ratioSet_bddAbove κ (E₁.tensor E₂) hin.2 hout.2)
      (chiSq_rayleigh_ratio_mem_tensor_right κ E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂ hr)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact chiSqRayleighSDPI_nonneg κ (E₁.tensor E₂) hin.2 hout.2

/-- Lower bound for binary `κ₁/₂` tensorization, with no maximizer assumption. -/
theorem chiSquareHalf_tensorization_two_lower_bound {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (σ₁ : CMatrix n₁) (σ₂ : CMatrix n₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) :
    max (chiSqStateSDPI kappaHalfWeight E₁ σ₁)
        (chiSqStateSDPI kappaHalfWeight E₂ σ₂) ≤
      chiSqStateSDPI kappaHalfWeight (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) :=
  max_le (chiSqStateSDPI_tensor_left_le kappaHalfWeight E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂)
    (chiSqStateSDPI_tensor_right_le kappaHalfWeight E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂)

namespace QuantumChannel

private theorem tensorRect_conjTranspose_half {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (tensorRect A B)ᴴ = tensorRect Aᴴ Bᴴ := by
  rw [tensorRect, tensorRect, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker]

private theorem tensorRect_mul_half {n₁ m₁ p₁ n₂ m₂ p₂ : ℕ}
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

private theorem adjoint_tensor_right {n₁ m₁ n₂ m₂ : ℕ}
    (K₁ : Matrix (Fin m₁) (Fin n₁) ℂ)
    (l₂ : List (Matrix (Fin m₂) (Fin n₂) ℂ)) (A : CMatrix m₁) (B : CMatrix m₂) :
    ((l₂.map fun K₂ => tensorRect K₁ K₂).map
      fun T => Tᴴ * tensorMatrix A B * T).sum =
        tensorMatrix (K₁ᴴ * A * K₁) (l₂.map fun K₂ => K₂ᴴ * B * K₂).sum := by
  induction l₂ with
  | nil => simp
  | cons K₂ l₂ ih =>
      simp only [List.map_cons, List.sum_cons, tensorRect_conjTranspose_half]
      change tensorRect K₁ᴴ K₂ᴴ * tensorRect A B * tensorRect K₁ K₂ +
          ((l₂.map fun K₂ => tensorRect K₁ K₂).map
            fun T => Tᴴ * tensorMatrix A B * T).sum = _
      rw [tensorRect_mul_half, tensorRect_mul_half, ih, tensorMatrix_add_right]
      rfl

private theorem adjoint_tensor_sum {n₁ m₁ n₂ m₂ : ℕ}
    (l₁ : List (Matrix (Fin m₁) (Fin n₁) ℂ))
    (l₂ : List (Matrix (Fin m₂) (Fin n₂) ℂ)) (A : CMatrix m₁) (B : CMatrix m₂) :
    ((l₁.flatMap fun K₁ => l₂.map fun K₂ => tensorRect K₁ K₂).map
      fun T => Tᴴ * tensorMatrix A B * T).sum =
        tensorMatrix (l₁.map fun K₁ => K₁ᴴ * A * K₁).sum
          (l₂.map fun K₂ => K₂ᴴ * B * K₂).sum := by
  induction l₁ with
  | nil => simp
  | cons K₁ l₁ ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        adjoint_tensor_right, ih, List.map_cons, List.sum_cons,
        tensorMatrix_add_left]

/-- The Hilbert–Schmidt adjoint of a tensor channel acts factorwise on tensors. -/
@[simp] theorem adjoint_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (A : CMatrix m₁) (B : CMatrix m₂) :
    (E₁.tensor E₂).adjoint (tensorMatrix A B) =
      tensorMatrix (E₁.adjoint A) (E₂.adjoint B) := by
  exact adjoint_tensor_sum E₁.kraus E₂.kraus A B

end QuantumChannel

/-- The inverse half-weight metric also acts factorwise on elementary tensors. -/
theorem OmegaInverse_kappaHalf_tensor {n₁ n₂ : ℕ} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (A : CMatrix n₁) (B : CMatrix n₂) :
    OmegaInverse kappaHalf (tensorMatrix σ₁ σ₂) (tensorMatrix A B) =
      tensorMatrix (OmegaInverse kappaHalf σ₁ A) (OmegaInverse kappaHalf σ₂ B) := by
  have hσ := tensorMatrix_posDef hσ₁ hσ₂
  apply (show Function.Injective (Omega kappaHalf (tensorMatrix σ₁ σ₂)) from
    fun X Y h => by
      have h' := congrArg (fun Z => OmegaInverse kappaHalf (tensorMatrix σ₁ σ₂) Z) h
      calc
        X = OmegaInverse kappaHalf (tensorMatrix σ₁ σ₂)
            (Omega kappaHalf (tensorMatrix σ₁ σ₂) X) :=
          (OmegaInverse_Omega kappaHalfWeight hσ).symm
        _ = OmegaInverse kappaHalf (tensorMatrix σ₁ σ₂)
            (Omega kappaHalf (tensorMatrix σ₁ σ₂) Y) := h'
        _ = Y := OmegaInverse_Omega kappaHalfWeight hσ)
  calc
    _ = tensorMatrix A B := Omega_OmegaInverse kappaHalfWeight hσ
    _ = tensorMatrix (Omega kappaHalf σ₁ (OmegaInverse kappaHalf σ₁ A))
        (Omega kappaHalf σ₂ (OmegaInverse kappaHalf σ₂ B)) :=
      congrArg₂ tensorMatrix (Omega_OmegaInverse kappaHalfWeight hσ₁).symm
        (Omega_OmegaInverse kappaHalfWeight hσ₂).symm
    _ = _ := (Omega_kappaHalf_tensor hσ₁ hσ₂ _ _).symm

/-- `Upsilon` for the half weight tensorizes on elementary tensor directions. -/
theorem Upsilon_kappaHalf_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hEσ₁ : (E₁.apply σ₁).PosDef) (hEσ₂ : (E₂.apply σ₂).PosDef)
    (A : CMatrix n₁) (B : CMatrix n₂) :
    Upsilon kappaHalf (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) (tensorMatrix A B) =
      tensorMatrix (Upsilon kappaHalf E₁ σ₁ A) (Upsilon kappaHalf E₂ σ₂ B) := by
  simp only [Upsilon_apply, QuantumChannel.apply_tensor,
    Omega_kappaHalf_tensor hEσ₁ hEσ₂, QuantumChannel.adjoint_tensor,
    OmegaInverse_kappaHalf_tensor hσ₁ hσ₂]

/-- Strict positivity for every nonzero complex direction, with no Hermitian
hypothesis. The spectral entries are nonnegative and at least one is positive. -/
theorem chiSqForm_pos_general {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) (hA : A ≠ 0) : 0 < chiSqForm κ.toFun σ A := by
  rw [chiSqForm_eq_spectral _ hσ]
  let U := hσ.isHermitian.eigenvectorUnitary
  let B : CMatrix n := star (U : CMatrix n) * A * U
  have hB : B ≠ 0 := by
    intro hzero
    apply hA
    have hUU : (U : CMatrix n) * star (U : CMatrix n) = 1 :=
      Unitary.coe_mul_star_self U
    calc
      A = ((U : CMatrix n) * star (U : CMatrix n)) * A *
          ((U : CMatrix n) * star (U : CMatrix n)) := by rw [hUU]; simp
      _ = (U : CMatrix n) * B * star (U : CMatrix n) := by
        simp only [B, Matrix.mul_assoc]
      _ = 0 := by rw [hzero]; simp
  change 0 < ∑ i, ∑ j, κ.toFun
    (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
      Complex.normSq (B i j) / hσ.isHermitian.eigenvalues j
  obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hB
    ext i j
    exact h i j
  have hterm (i j : Fin n) : 0 ≤ κ.toFun
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
      Complex.normSq (B i j) / hσ.isHermitian.eigenvalues j :=
    div_nonneg
      (mul_nonneg (κ.positive (div_pos (hσ.eigenvalues_pos i)
        (hσ.eigenvalues_pos j))).le (Complex.normSq_nonneg _))
      (hσ.eigenvalues_pos j).le
  apply Finset.sum_pos'
  · intro p _
    exact Finset.sum_nonneg fun q _ => hterm p q
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro q _
      exact hterm i q
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      exact div_pos (mul_pos
        (κ.positive (div_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)))
        (Complex.normSq_pos.mpr hij)) (hσ.eigenvalues_pos j)

/-- The weighted Hilbert–Schmidt inner product on all complex matrix directions. -/
@[instance_reducible] noncomputable def weightedMatrixInnerCore {n : ℕ}
    (κ : WeightFunction) {σ : CMatrix n} (hσ : σ.PosDef) :
    InnerProductSpace.Core ℂ (CMatrix n) where
  inner A B := Matrix.trace (Aᴴ * Omega κ.toFun σ B)
  conj_inner_symm A B := by
    rw [Omega_apply_of_posDef _ hσ, Omega_apply_of_posDef _ hσ]
    exact (unitaryEntrywise_pair_conj _ hσ.isHermitian.eigenvectorUnitary A B).symm
  re_inner_nonneg A := by
    change 0 ≤ (Matrix.trace (Aᴴ * Omega κ.toFun σ A)).re
    rw [← chiSqForm_eq_trace_Omega _ hσ]
    exact chiSqForm_nonneg κ hσ
  add_left A B C := by simp [Matrix.add_mul, Matrix.trace_add]
  smul_left A B r := by simp [Matrix.conjTranspose_smul]
  definite A h := by
    by_contra hne
    have hp := chiSqForm_pos_general κ hσ hne
    rw [chiSqForm_eq_trace_Omega _ hσ] at hp
    exact (lt_irrefl 0 (h ▸ hp))

@[instance_reducible] noncomputable def weightedMatrixNormedAddCommGroup {n : ℕ}
    (κ : WeightFunction) {σ : CMatrix n} (hσ : σ.PosDef) :
    NormedAddCommGroup (CMatrix n) := by
  letI : InnerProductSpace.Core ℂ (CMatrix n) := weightedMatrixInnerCore κ hσ
  exact InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

@[instance_reducible] noncomputable def weightedMatrixInnerProductSpace {n : ℕ}
    (κ : WeightFunction) {σ : CMatrix n} (hσ : σ.PosDef) :
    @InnerProductSpace ℂ (CMatrix n) _
      (weightedMatrixNormedAddCommGroup κ hσ).toSeminormedAddCommGroup := by
  letI : InnerProductSpace.Core ℂ (CMatrix n) := weightedMatrixInnerCore κ hσ
  exact InnerProductSpace.ofCore (𝕜 := ℂ)
    (inferInstance : PreInnerProductSpace.Core ℂ (CMatrix n))

/-- A real basis of self-adjoint elements promotes to a complex basis of the
whole star module. -/
noncomputable def selfAdjointBasisToComplex {A : Type*} [AddCommGroup A]
    [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A] {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (selfAdjoint A)) : Basis ι ℂ A := by
  have hli : LinearIndependent ℂ (fun i => (b i : A)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hre : ∑ j, (g j).re • b j = 0 := by
      apply Subtype.ext
      have h := congrArg (fun x : A => (realPart x : A)) hg
      simpa only [map_sum, map_zero, realPart_smul, selfAdjoint.realPart_coe,
        selfAdjoint.imaginaryPart_coe, smul_zero, sub_zero] using h
    have him : ∑ j, (g j).im • b j = 0 := by
      apply Subtype.ext
      change (selfAdjoint A).subtype (∑ j, (g j).im • b j) =
        (selfAdjoint A).subtype 0
      rw [map_sum, map_zero]
      have hpoint (j : ι) :
          (realPart ((-Complex.I) • (g j • (b j : A))) : A) = (g j).im • (b j : A) := by
        rw [smul_smul]
        simp [realPart_smul, Complex.mul_re]
      calc
        ∑ j, (g j).im • (b j : A) =
            ∑ j, (realPart ((-Complex.I) • (g j • (b j : A))) : A) :=
          Finset.sum_congr rfl fun j _ => (hpoint j).symm
        _ = (realPart ((-Complex.I) • ∑ j, g j • (b j : A)) : A) := by
          rw [Finset.smul_sum, map_sum]
          exact (map_sum (selfAdjoint A).subtype
            (fun j => realPart ((-Complex.I) • (g j • (b j : A)))) Finset.univ).symm
        _ = 0 := by rw [hg]; simp
    have hre_i := (Fintype.linearIndependent_iff.mp b.linearIndependent)
      (fun j => (g j).re) hre i
    have him_i := (Fintype.linearIndependent_iff.mp b.linearIndependent)
      (fun j => (g j).im) him i
    apply Complex.ext <;> simp [hre_i, him_i]
  apply Basis.mk hli
  have hsub : (selfAdjoint A : Set A) ⊆
      Submodule.span ℂ (Set.range fun i => (b i : A)) := by
    intro x hx
    let x' : selfAdjoint A := ⟨x, hx⟩
    have hx' : x' ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx'
    have hxc : ∑ i, (c i : ℂ) • (b i : A) = x := by
      calc
        _ = ((∑ i, c i • b i : selfAdjoint A) : A) := by
          simp
        _ = x := congrArg Subtype.val hc
    rw [← hxc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  rw [← span_selfAdjoint (A := A)]
  exact (Submodule.span_le.mpr hsub).ge

/-- The real submodule of all Hermitian matrices. -/
abbrev HermitianMatrix (n : ℕ) := selfAdjoint (CMatrix n)

private theorem isHermitian_trace_eq_re {n : ℕ} {A : CMatrix n}
    (hA : A.IsHermitian) : Matrix.trace A = ((Matrix.trace A).re : ℂ) := by
  apply Complex.ext
  · rfl
  · change (Matrix.trace A).im = 0
    have h := congrArg Matrix.trace hA.eq
    rw [Matrix.trace_conjTranspose] at h
    have him := congrArg Complex.im h
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith

/-- Explicit orthogonal-coordinate equivalence between a full Hermitian matrix
space and the fixed state direction plus the traceless subspace. -/
noncomputable def hermitianDecompositionEquiv {n : ℕ} {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) :
    (ℝ × HermitianTraceless n) ≃ₗ[ℝ] HermitianMatrix n where
  toFun X := ⟨X.1 • σ + (X.2 : CMatrix n), by
    change (X.1 • σ + (X.2 : CMatrix n))ᴴ = X.1 • σ + (X.2 : CMatrix n)
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hσ.2.isHermitian.eq, X.2.property.1.eq]⟩
  map_add' X Y := by
    apply Subtype.ext
    change (X.1 + Y.1) • σ + ((X.2 : CMatrix n) + (Y.2 : CMatrix n)) =
      (X.1 • σ + (X.2 : CMatrix n)) + (Y.1 • σ + (Y.2 : CMatrix n))
    rw [add_smul]
    abel
  map_smul' r X := by
    apply Subtype.ext
    change (r * X.1) • σ + r • (X.2 : CMatrix n) =
      r • (X.1 • σ + (X.2 : CMatrix n))
    rw [mul_smul, smul_add]
  invFun A := ⟨(Matrix.trace (A : CMatrix n)).re,
    ⟨(A : CMatrix n) - (Matrix.trace (A : CMatrix n)).re • σ, by
      have hAself : IsSelfAdjoint (A : CMatrix n) := A.property
      have hA : (A : CMatrix n).IsHermitian := by
        change (A : CMatrix n)ᴴ = A
        rw [← Matrix.star_eq_conjTranspose]
        exact hAself
      exact hA.sub (by
        change ((Matrix.trace (A : CMatrix n)).re • σ)ᴴ = _
        simp [Matrix.conjTranspose_smul, hσ.2.isHermitian.eq]), by
      have hAself : IsSelfAdjoint (A : CMatrix n) := A.property
      have hA : (A : CMatrix n).IsHermitian := by
        change (A : CMatrix n)ᴴ = A
        rw [← Matrix.star_eq_conjTranspose]
        exact hAself
      rw [Matrix.trace_sub, Matrix.trace_smul, hσ.1.2, isHermitian_trace_eq_re hA]
      simp [Complex.real_smul]⟩⟩
  left_inv X := by
    have htrace : Matrix.trace (X.1 • σ + (X.2 : CMatrix n)) = (X.1 : ℂ) := by
      rw [Matrix.trace_add, Matrix.trace_smul, X.2.property.2, hσ.1.2]
      simp [Complex.real_smul]
    apply Prod.ext
    · change (Matrix.trace (X.1 • σ + (X.2 : CMatrix n))).re = X.1
      rw [htrace]
      rfl
    · apply Subtype.ext
      change X.1 • σ + (X.2 : CMatrix n) -
        (Matrix.trace (X.1 • σ + (X.2 : CMatrix n))).re • σ = X.2
      rw [htrace]
      simp only [Complex.ofReal_re]
      abel
  right_inv A := by
    apply Subtype.ext
    change (Matrix.trace (A : CMatrix n)).re • σ +
      ((A : CMatrix n) - (Matrix.trace (A : CMatrix n)).re • σ) = A
    abel

/-- Extend a traceless basis by the separated reference state. -/
noncomputable def hermitianBasisOfTraceless {n : ℕ} {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) {ι : Type*}
    (b : Basis ι ℝ (HermitianTraceless n)) : Basis (Unit ⊕ ι) ℝ (HermitianMatrix n) :=
  ((Basis.singleton Unit ℝ).prod b).map (hermitianDecompositionEquiv hσ)

@[simp] theorem hermitianBasisOfTraceless_inl {n : ℕ} {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) {ι : Type*} (b : Basis ι ℝ (HermitianTraceless n)) :
    ((hermitianBasisOfTraceless hσ b (Sum.inl ()) : HermitianMatrix n) : CMatrix n) = σ := by
  simp [hermitianBasisOfTraceless, hermitianDecompositionEquiv]

@[simp] theorem hermitianBasisOfTraceless_inr {n : ℕ} {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) {ι : Type*} (b : Basis ι ℝ (HermitianTraceless n)) (i : ι) :
    ((hermitianBasisOfTraceless hσ b (Sum.inr i) : HermitianMatrix n) : CMatrix n) = b i := by
  simp [hermitianBasisOfTraceless, hermitianDecompositionEquiv]

/-- The flattened Kronecker product as a complex-linear equivalence of matrix
tensor products. -/
noncomputable def tensorMatrixLinearEquiv (n₁ n₂ : ℕ) :
    (CMatrix n₁ ⊗[ℂ] CMatrix n₂) ≃ₗ[ℂ] CMatrix (n₁ * n₂) :=
  (kroneckerLinearEquiv (Fin n₁) (Fin n₁) (Fin n₂) (Fin n₂) ℂ).trans
    (Matrix.reindexLinearEquiv ℂ ℂ (tensorFinEquiv n₁ n₂).symm
      (tensorFinEquiv n₁ n₂).symm)

@[simp] theorem tensorMatrixLinearEquiv_tmul {n₁ n₂ : ℕ} (A : CMatrix n₁) (B : CMatrix n₂) :
    tensorMatrixLinearEquiv n₁ n₂ (A ⊗ₜ[ℂ] B) = tensorMatrix A B := rfl

/-- Tensor products of local complex matrix bases form a global complex basis. -/
noncomputable def tensorBasisOfComplex {n₁ n₂ : ℕ} {ι₁ ι₂ : Type*}
    (b₁ : Basis ι₁ ℂ (CMatrix n₁)) (b₂ : Basis ι₂ ℂ (CMatrix n₂)) :
    Basis (ι₁ × ι₂) ℂ (CMatrix (n₁ * n₂)) :=
  (b₁.tensorProduct b₂).map (tensorMatrixLinearEquiv n₁ n₂)

@[simp] theorem tensorBasisOfComplex_apply {n₁ n₂ : ℕ} {ι₁ ι₂ : Type*}
    (b₁ : Basis ι₁ ℂ (CMatrix n₁)) (b₂ : Basis ι₂ ℂ (CMatrix n₂)) (ij : ι₁ × ι₂) :
    tensorBasisOfComplex b₁ b₂ ij = tensorMatrix (b₁ ij.1) (b₂ ij.2) := by
  change tensorMatrixLinearEquiv n₁ n₂ ((b₁.tensorProduct b₂) ij) = _
  rw [Basis.tensorProduct_apply', tensorMatrixLinearEquiv_tmul]

@[simp] theorem selfAdjointBasisToComplex_apply {A : Type*} [AddCommGroup A]
    [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A] {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (selfAdjoint A)) (i : ι) :
    (selfAdjointBasisToComplex b i : A) = b i := by
  simp [selfAdjointBasisToComplex]

private theorem HermitianMatrix_isHermitian {n : ℕ} (A : HermitianMatrix n) :
    (A : CMatrix n).IsHermitian := by
  change (A : CMatrix n)ᴴ = A
  rw [← Matrix.star_eq_conjTranspose]
  exact A.property

/-- On Hermitian directions the complex weighted inner product is the real
weighted pairing embedded in `ℂ`; in particular, its imaginary part vanishes. -/
theorem weightedInner_hermitian_eq {n : ℕ} (κ : WeightFunction) {σ A B : CMatrix n}
    (hσ : σ.PosDef) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.trace (Aᴴ * Omega κ.toFun σ B) = (weightedPair κ.toFun σ A B : ℂ) := by
  apply Complex.ext
  · rfl
  · change (Matrix.trace (Aᴴ * Omega κ.toFun σ B)).im = 0
    have hΩB := Omega_isHermitian κ hσ hB
    have hconj : (starRingEnd ℂ) (Matrix.trace (Aᴴ * Omega κ.toFun σ B)) =
        Matrix.trace (Aᴴ * Omega κ.toFun σ B) := by
      calc
        _ = Matrix.trace ((Aᴴ * Omega κ.toFun σ B)ᴴ) :=
          (Matrix.trace_conjTranspose _).symm
        _ = Matrix.trace (Omega κ.toFun σ B * A) := by
          simp only [Matrix.conjTranspose_mul, hΩB.eq, hA.eq]
        _ = Matrix.trace (A * Omega κ.toFun σ B) := Matrix.trace_mul_comm _ _
        _ = _ := by rw [hA.eq]
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him
    linarith

/-- A nonzero traceless eigenvalue is bounded by the original state-based
coefficient, without any spectral ordering convention. -/
theorem Upsilon_eigenvalue_le_chiSqStateSDPI {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ A : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) (hA : A.IsHermitian) (htr : Matrix.trace A = 0)
    (hne : A ≠ 0) {η : ℝ} (heig : Upsilon κ.toFun E σ A = η • A) :
    η ≤ chiSqStateSDPI κ E σ := by
  have hnum : chiSqForm κ.toFun (E.apply σ) (E.apply A) = η * chiSqForm κ.toFun σ A := by
    rw [← weightedPair_self _ hEσ, ← weightedPair_Upsilon κ E hσ.2,
      heig, weightedPair_smul_right, weightedPair_self _ hσ.2]
  have hle := chiSqForm_le_chiSqStateSDPI_mul κ E hσ hEσ hA htr hne
  rw [hnum] at hle
  exact (mul_le_mul_iff_left₀ (chiSqForm_pos κ hσ.2 hA hne)).mp hle

/-- A finite complex matrix eigenbasis with the fixed state explicitly
separated from the real Hermitian traceless eigenbasis. -/
structure SeparatedUpsilonBasis {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) (σ : CMatrix n) where
  dimension : ℕ
  basis : Basis (Unit ⊕ Fin dimension) ℂ (CMatrix n)
  eigenvalue : (Unit ⊕ Fin dimension) → ℝ
  basis_fixed : basis (Sum.inl ()) = σ
  eigenvalue_fixed : eigenvalue (Sum.inl ()) = 1
  basis_hermitian : ∀ i, (basis i).IsHermitian
  basis_traceless : ∀ j, Matrix.trace (basis (Sum.inr j)) = 0
  basis_ne_zero : ∀ j, basis (Sum.inr j) ≠ 0
  orthonormal : ∀ i j, Matrix.trace ((basis i)ᴴ * Omega κ.toFun σ (basis j)) =
    if i = j then 1 else 0
  eigen : ∀ i, Upsilon κ.toFun E σ (basis i) = eigenvalue i • basis i
  eigenvalue_nonneg : ∀ j, 0 ≤ eigenvalue (Sum.inr j)
  eigenvalue_le : ∀ j, eigenvalue (Sum.inr j) ≤ chiSqStateSDPI κ E σ

/-- Every full-rank input/output pair has a separated weighted Upsilon
eigenbasis. The traceless part is obtained from the real spectral theorem. -/
noncomputable def separatedUpsilonBasis {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) : SeparatedUpsilonBasis κ E σ := by
  let _ := hermitianTracelessNormedAddCommGroup κ hσ.2
  let _ := hermitianTracelessInnerProductSpace κ hσ.2
  let T : HermitianTraceless n →ₗ[ℝ] HermitianTraceless n :=
    { toFun := fun A => upsilonTraceless κ E hσ.2 hEσ A
      map_add' := by
        intro A B
        apply Subtype.ext
        exact (Upsilon κ.toFun E σ).map_add A B
      map_smul' := by
        intro r A
        apply Subtype.ext
        change Upsilon κ.toFun E σ (r • (A : CMatrix n)) = r • Upsilon κ.toFun E σ A
        simp }
  have hT : T.IsSymmetric := by
    intro A B
    change weightedPair κ.toFun σ (Upsilon κ.toFun E σ A) B =
      weightedPair κ.toFun σ A (Upsilon κ.toFun E σ B)
    exact upsilonTraceless_pair κ E hσ.2 hEσ A B
  let d := Module.finrank ℝ (HermitianTraceless n)
  let hd : Module.finrank ℝ (HermitianTraceless n) = d := rfl
  let b := hT.eigenvectorBasis hd
  let br := hermitianBasisOfTraceless hσ b.toBasis
  let bc := selfAdjointBasisToComplex br
  have hbc (i : Unit ⊕ Fin d) : bc i = (br i : CMatrix n) :=
    selfAdjointBasisToComplex_apply br i
  have hbc_inl : bc (Sum.inl ()) = σ := (hbc _).trans (hermitianBasisOfTraceless_inl _ _)
  have hbc_inr (j : Fin d) : bc (Sum.inr j) = b j :=
    (hbc _).trans (hermitianBasisOfTraceless_inr _ _ _)
  have hbne (j : Fin d) : (b j : CMatrix n) ≠ 0 := by
    intro hzero
    apply b.toBasis.ne_zero j
    apply Subtype.ext
    exact hzero
  have heig (j : Fin d) : Upsilon κ.toFun E σ (b j) =
      hT.eigenvalues hd j • (b j : CMatrix n) := by
    have h := congrArg (fun X : HermitianTraceless n => (X : CMatrix n))
      (hT.apply_eigenvectorBasis hd j)
    exact h
  let θ : (Unit ⊕ Fin d) → ℝ := fun i =>
    match i with
    | Sum.inl _ => 1
    | Sum.inr j => hT.eigenvalues hd j
  refine
    { dimension := d
      basis := bc
      eigenvalue := θ
      basis_fixed := hbc_inl
      eigenvalue_fixed := rfl
      basis_hermitian := fun i => by
        rw [hbc i]
        exact HermitianMatrix_isHermitian (br i)
      basis_traceless := fun j => by rw [hbc_inr j]; exact (b j).property.2
      basis_ne_zero := fun j => by rw [hbc_inr j]; exact hbne j
      orthonormal := ?_
      eigen := ?_
      eigenvalue_nonneg := fun j => ?_
      eigenvalue_le := fun j => ?_ }
  · intro i j
    cases i with
    | inl i =>
      cases i
      cases j with
      | inl j =>
        cases j
        simp only [hbc_inl, ite_true]
        rw [weightedInner_hermitian_eq κ hσ.2 hσ.2.isHermitian hσ.2.isHermitian,
          weightedPair_sigma κ hσ.2, hσ.1.2]
        rfl
      | inr j =>
        simp only [hbc_inl, hbc_inr, reduceCtorEq, ite_false]
        rw [weightedInner_hermitian_eq κ hσ.2 hσ.2.isHermitian (b j).property.1,
          weightedPair_sigma κ hσ.2, (b j).property.2]
        rfl
    | inr i =>
      cases j with
      | inl j =>
        cases j
        simp only [hbc_inl, hbc_inr, reduceCtorEq, ite_false]
        rw [weightedInner_hermitian_eq κ hσ.2 (b i).property.1 hσ.2.isHermitian,
          weightedPair_comm κ.toFun hσ.2, weightedPair_sigma κ hσ.2, (b i).property.2]
        rfl
      | inr j =>
        have hb := orthonormal_iff_ite.mp b.orthonormal i j
        change weightedPair κ.toFun σ (b i) (b j) = if i = j then 1 else 0 at hb
        simp only [hbc_inr, Sum.inr.injEq]
        rw [weightedInner_hermitian_eq κ hσ.2 (b i).property.1 (b j).property.1]
        by_cases hij : i = j
        · subst j
          simp at hb
          rw [hb]
          simp
        · simp [hij] at hb
          simp [hij, hb]
  · intro i
    cases i with
    | inl i =>
      cases i
      change Upsilon κ.toFun E σ (bc (Sum.inl ())) = 1 • bc (Sum.inl ())
      rw [hbc_inl, Upsilon_apply_sigma κ E hσ.2 hEσ, one_smul]
    | inr j =>
      change Upsilon κ.toFun E σ (bc (Sum.inr j)) = hT.eigenvalues hd j • bc (Sum.inr j)
      rw [hbc_inr j]
      exact heig j
  · exact (Upsilon_eigenvalue_mem_Icc κ E hσ.2 hEσ (b j).property.1
      (b j).property.2 (hbne j) (heig j)).1
  · exact Upsilon_eigenvalue_le_chiSqStateSDPI κ E hσ hEσ (b j).property.1
      (b j).property.2 (hbne j) (heig j)

/-- Complex self-adjointness of every real spectral weighted metric. -/
theorem weightedInner_conj {n : ℕ} (κ : ℝ → ℝ) {σ A B : CMatrix n}
    (hσ : σ.PosDef) :
    Matrix.trace (Aᴴ * Omega κ σ B) =
      (starRingEnd ℂ) (Matrix.trace (Bᴴ * Omega κ σ A)) := by
  rw [Omega_apply_of_posDef _ hσ, Omega_apply_of_posDef _ hσ]
  exact unitaryEntrywise_pair_conj _ hσ.isHermitian.eigenvectorUnitary A B

/-- Complex form of the Petz pullback identity for Upsilon. -/
theorem weightedInner_Upsilon {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (A B : CMatrix n) :
    Matrix.trace (Aᴴ * Omega κ.toFun σ (Upsilon κ.toFun E σ B)) =
      Matrix.trace ((E.apply A)ᴴ * Omega κ.toFun (E.apply σ) (E.apply B)) := by
  change (Matrix.trace (Aᴴ * Omega κ.toFun σ
    (OmegaInverse κ.toFun σ (E.adjoint (Omega κ.toFun (E.apply σ) (E.apply B)))))) = _
  rw [Omega_OmegaInverse κ hσ, ← E.adjoint_hs]

/-- Upsilon is symmetric for the full complex weighted inner product. -/
theorem Upsilon_inner_comm {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) (A B : CMatrix n) :
    Matrix.trace ((Upsilon κ.toFun E σ A)ᴴ * Omega κ.toFun σ B) =
      Matrix.trace (Aᴴ * Omega κ.toFun σ (Upsilon κ.toFun E σ B)) := by
  calc
    _ = (starRingEnd ℂ) (Matrix.trace (Bᴴ * Omega κ.toFun σ (Upsilon κ.toFun E σ A))) :=
      weightedInner_conj κ.toFun hσ
    _ = (starRingEnd ℂ) (Matrix.trace ((E.apply B)ᴴ * Omega κ.toFun (E.apply σ)
        (E.apply A))) := congrArg _ (weightedInner_Upsilon κ E hσ B A)
    _ = Matrix.trace ((E.apply A)ᴴ * Omega κ.toFun (E.apply σ) (E.apply B)) :=
      (weightedInner_conj κ.toFun hEσ).symm
    _ = _ := (weightedInner_Upsilon κ E hσ A B).symm

/-- The complex weighted pairing of two elementary tensors is the product of
local complex weighted pairings. -/
theorem weightedInner_kappaHalf_tensor {n₁ n₂ : ℕ}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂} (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (A C : CMatrix n₁) (B D : CMatrix n₂) :
    Matrix.trace ((tensorMatrix A B)ᴴ *
      Omega kappaHalf (tensorMatrix σ₁ σ₂) (tensorMatrix C D)) =
    Matrix.trace (Aᴴ * Omega kappaHalf σ₁ C) *
      Matrix.trace (Bᴴ * Omega kappaHalf σ₂ D) := by
  rw [Omega_kappaHalf_tensor hσ₁ hσ₂, tensorMatrix_conjTranspose,
    tensorMatrix_mul, tensorMatrix_trace]

namespace SeparatedUpsilonBasis

/-- Tensor product of two separated complex matrix bases. -/
noncomputable def tensorBasis {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂) :
    Basis ((Unit ⊕ Fin b₁.dimension) × (Unit ⊕ Fin b₂.dimension)) ℂ
      (CMatrix (n₁ * n₂)) :=
  tensorBasisOfComplex b₁.basis b₂.basis

@[simp] theorem tensorBasis_apply {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂) (i) :
    b₁.tensorBasis b₂ i = tensorMatrix (b₁.basis i.1) (b₂.basis i.2) := by
  exact tensorBasisOfComplex_apply _ _ i

/-- Product eigenvalue attached to a tensor basis vector. -/
noncomputable def tensorEigenvalue {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (i : (Unit ⊕ Fin b₁.dimension) × (Unit ⊕ Fin b₂.dimension)) : ℝ :=
  b₁.eigenvalue i.1 * b₂.eigenvalue i.2

theorem tensor_basis_hermitian {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂) (i) :
    (b₁.tensorBasis b₂ i).IsHermitian := by
  rw [tensorBasis_apply]
  exact tensorMatrix_isHermitian (b₁.basis_hermitian _) (b₂.basis_hermitian _)

/-- Tensoring separated bases preserves weighted orthonormality. -/
theorem tensor_orthonormal {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (i j) :
    Matrix.trace ((b₁.tensorBasis b₂ i)ᴴ *
      Omega kappaHalf (tensorMatrix σ₁ σ₂) (b₁.tensorBasis b₂ j)) =
        if i = j then 1 else 0 := by
  rw [tensorBasis_apply, tensorBasis_apply, weightedInner_kappaHalf_tensor hσ₁ hσ₂]
  simp only [← kappaHalfWeight_toFun]
  rw [b₁.orthonormal, b₂.orthonormal]
  by_cases hi : i.1 = j.1
  · by_cases hj : i.2 = j.2
    · have hij : i = j := Prod.ext hi hj
      subst j
      simp
    · have hij : i ≠ j := fun h => hj (congrArg Prod.snd h)
      simp [hi, hj, hij]
  · have hij : i ≠ j := fun h => hi (congrArg Prod.fst h)
    simp [hi, hij]

/-- The tensor basis diagonalizes the tensor Upsilon with product eigenvalues. -/
theorem tensor_eigen {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hEσ₁ : (E₁.apply σ₁).PosDef) (hEσ₂ : (E₂.apply σ₂).PosDef) (i) :
    Upsilon kappaHalf (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) (b₁.tensorBasis b₂ i) =
      b₁.tensorEigenvalue b₂ i • b₁.tensorBasis b₂ i := by
  rw [tensorBasis_apply, Upsilon_kappaHalf_tensor E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂]
  simp only [← kappaHalfWeight_toFun]
  rw [b₁.eigen, b₂.eigen, tensorMatrix_smul_left, tensorMatrix_smul_right, smul_smul]
  simp [tensorEigenvalue]

/-- Every product eigenvalue except the separated fixed/fixed direction is at
most the maximum of the local state coefficients. -/
theorem tensor_eigenvalue_le_max {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂} {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂))
    (i) (hi : i ≠ (Sum.inl (), Sum.inl ())) :
    b₁.tensorEigenvalue b₂ i ≤ max (chiSqStateSDPI kappaHalfWeight E₁ σ₁)
      (chiSqStateSDPI kappaHalfWeight E₂ σ₂) := by
  rcases i with ⟨i, j⟩
  cases i with
  | inl i =>
    cases i
    cases j with
    | inl j => exact (hi rfl).elim
    | inr j =>
      simp only [tensorEigenvalue, b₁.eigenvalue_fixed, one_mul]
      exact (b₂.eigenvalue_le j).trans (le_max_right _ _)
  | inr i =>
    cases j with
    | inl j =>
      cases j
      simp only [tensorEigenvalue, b₂.eigenvalue_fixed, mul_one]
      exact (b₁.eigenvalue_le i).trans (le_max_left _ _)
    | inr j =>
      have hη₁0 := chiSqStateSDPI_nonneg kappaHalfWeight E₁ hσ₁ hEσ₁.2
      have hη₂0 := chiSqStateSDPI_nonneg kappaHalfWeight E₂ hσ₂ hEσ₂.2
      have hη₁1 := chiSqStateSDPI_le_one kappaHalfWeight E₁ hσ₁ hEσ₁.2
      have hη₂1 := chiSqStateSDPI_le_one kappaHalfWeight E₂ hσ₂ hEσ₂.2
      let M := max (chiSqStateSDPI kappaHalfWeight E₁ σ₁)
        (chiSqStateSDPI kappaHalfWeight E₂ σ₂)
      have hM0 : 0 ≤ M := hη₁0.trans (le_max_left _ _)
      have hM1 : M ≤ 1 := max_le hη₁1 hη₂1
      calc
        b₁.tensorEigenvalue b₂ (Sum.inr i, Sum.inr j) =
            b₁.eigenvalue (Sum.inr i) * b₂.eigenvalue (Sum.inr j) := rfl
        _ ≤ M * M := mul_le_mul
          ((b₁.eigenvalue_le i).trans (le_max_left _ _))
          ((b₂.eigenvalue_le j).trans (le_max_right _ _))
          (b₂.eigenvalue_nonneg j) hM0
        _ ≤ M := by simpa using mul_le_of_le_one_right hM0 hM1

end SeparatedUpsilonBasis

set_option maxHeartbeats 800000 in
/-- Weighted quadratic-form upper bound for an arbitrary global Hermitian
traceless direction, using the full tensor eigenbasis. -/
theorem chiSqForm_tensor_le_max {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂))
    {A : CMatrix (n₁ * n₂)} (hA : A.IsHermitian) (htr : Matrix.trace A = 0) :
    chiSqForm kappaHalf ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply A) ≤
      max (chiSqStateSDPI kappaHalfWeight E₁ σ₁)
        (chiSqStateSDPI kappaHalfWeight E₂ σ₂) *
          chiSqForm kappaHalf (tensorMatrix σ₁ σ₂) A := by
  let b₁ := separatedUpsilonBasis kappaHalfWeight E₁ hσ₁ hEσ₁.2
  let b₂ := separatedUpsilonBasis kappaHalfWeight E₂ hσ₂ hEσ₂.2
  let σ := tensorMatrix σ₁ σ₂
  let E := E₁.tensor E₂
  let M := max (chiSqStateSDPI kappaHalfWeight E₁ σ₁)
    (chiSqStateSDPI kappaHalfWeight E₂ σ₂)
  have hσ : σ.PosDef := tensorMatrix_posDef hσ₁.2 hσ₂.2
  have hEσ : (E.apply σ).PosDef := by
    dsimp [E, σ]
    rw [QuantumChannel.apply_tensor]
    exact tensorMatrix_posDef hEσ₁.2 hEσ₂.2
  let _ := weightedMatrixNormedAddCommGroup kappaHalfWeight hσ
  let _ := weightedMatrixInnerProductSpace kappaHalfWeight hσ
  have hON : Orthonormal ℂ (b₁.tensorBasis b₂) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact b₁.tensor_orthonormal b₂ hσ₁.2 hσ₂.2 i j
  let B := (b₁.tensorBasis b₂).toOrthonormalBasis hON
  have hB (i) : B i = b₁.tensorBasis b₂ i := by simp [B]
  let T := Upsilon kappaHalf E σ
  have hT : T.IsSymmetric := by
    intro X Y
    change Matrix.trace ((Upsilon kappaHalf E σ X)ᴴ * Omega kappaHalf σ Y) =
      Matrix.trace (Xᴴ * Omega kappaHalf σ (Upsilon kappaHalf E σ Y))
    exact Upsilon_inner_comm kappaHalfWeight E hσ hEσ X Y
  have hBeig (i) : T (B i) = b₁.tensorEigenvalue b₂ i • B i := by
    rw [hB]
    exact b₁.tensor_eigen b₂ hσ₁.2 hσ₂.2 hEσ₁.2 hEσ₂.2 i
  have hBeigC (i) : T (B i) = (b₁.tensorEigenvalue b₂ i : ℂ) • B i := by
    rw [hBeig]
    ext p q
    simp [Complex.real_smul]
  let fixed : (Unit ⊕ Fin b₁.dimension) × (Unit ⊕ Fin b₂.dimension) :=
    (Sum.inl (), Sum.inl ())
  have hfixed : inner ℂ (B fixed) A = 0 := by
    rw [hB]
    change Matrix.trace ((b₁.tensorBasis b₂ fixed)ᴴ * Omega kappaHalfWeight.toFun σ A) = 0
    rw [SeparatedUpsilonBasis.tensorBasis_apply, b₁.basis_fixed, b₂.basis_fixed]
    rw [weightedInner_hermitian_eq kappaHalfWeight hσ
      (tensorMatrix_isHermitian hσ₁.2.isHermitian hσ₂.2.isHermitian) hA]
    rw [(traceless_iff_weightedPair_sigma kappaHalfWeight hσ hA).mp htr]
    rfl
  have hden : Matrix.trace (Aᴴ * Omega kappaHalf σ A) =
      ∑ i, (Complex.normSq (inner ℂ (B i) A) : ℂ) := by
    change inner ℂ A A = _
    rw [← B.sum_inner_mul_inner A A]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ A (B i) * inner ℂ (B i) A = _
    rw [← inner_conj_symm A (B i)]
    exact Complex.normSq_eq_conj_mul_self.symm
  have hnum : Matrix.trace (Aᴴ * Omega kappaHalf σ (T A)) =
      ∑ i, ((b₁.tensorEigenvalue b₂ i *
        Complex.normSq (inner ℂ (B i) A) : ℝ) : ℂ) := by
    change inner ℂ A (T A) = _
    rw [← B.sum_inner_mul_inner A (T A)]
    apply Finset.sum_congr rfl
    intro i _
    calc
      inner ℂ A (B i) * inner ℂ (B i) (T A) =
          inner ℂ A (B i) * inner ℂ (T (B i)) A := by rw [← hT (B i) A]
      _ = inner ℂ A (B i) * (b₁.tensorEigenvalue b₂ i : ℂ) * inner ℂ (B i) A := by
        rw [hBeigC, inner_smul_left]
        simp [mul_assoc]
      _ = ((b₁.tensorEigenvalue b₂ i *
          Complex.normSq (inner ℂ (B i) A) : ℝ) : ℂ) := by
        rw [← inner_conj_symm A (B i)]
        push_cast
        rw [Complex.normSq_eq_conj_mul_self]
        ring
  have hsum : (∑ i, b₁.tensorEigenvalue b₂ i * Complex.normSq (inner ℂ (B i) A)) ≤
      M * ∑ i, Complex.normSq (inner ℂ (B i) A) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = fixed
    · subst i
      simp [hfixed]
    · exact mul_le_mul_of_nonneg_right
        (b₁.tensor_eigenvalue_le_max b₂ hσ₁ hσ₂ hEσ₁ hEσ₂ i hi)
        (Complex.normSq_nonneg _)
  have hout : chiSqForm kappaHalf (E.apply σ) (E.apply A) =
      ∑ i, b₁.tensorEigenvalue b₂ i * Complex.normSq (inner ℂ (B i) A) := by
    rw [← weightedPair_self kappaHalf hEσ]
    change weightedPair kappaHalfWeight.toFun (E.apply σ) (E.apply A) (E.apply A) = _
    rw [← weightedPair_Upsilon kappaHalfWeight E hσ]
    change (Matrix.trace (Aᴴ * Omega kappaHalf σ (T A))).re = _
    rw [hnum]
    simp
  change chiSqForm kappaHalf (E.apply σ) (E.apply A) ≤ M * chiSqForm kappaHalf σ A
  rw [hout, chiSqForm_eq_trace_Omega _ hσ, hden]
  simpa using hsum

/-- Upper bound for binary half-weight tensorization, transferred from the
spectral quadratic-form estimate to the original state-based coefficient. -/
theorem chiSquareHalf_tensorization_two_upper_bound {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (σ₁ : CMatrix n₁) (σ₂ : CMatrix n₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) :
    chiSqStateSDPI kappaHalfWeight (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) ≤
      max (chiSqStateSDPI kappaHalfWeight E₁ σ₁)
        (chiSqStateSDPI kappaHalfWeight E₂ σ₂) := by
  have hin := isFullRankDensity_tensor hσ₁ hσ₂
  have hout : IsFullRankDensity ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂)) := by
    rw [QuantumChannel.apply_tensor]
    exact isFullRankDensity_tensor hEσ₁ hEσ₂
  rw [chiSqStateSDPI_eq_rayleighSup kappaHalfWeight (E₁.tensor E₂) hin hout.2]
  unfold chiSqRayleighSup
  refine Real.iSup_le (fun X => ?_) ?_
  · have hne : (X.1.1 : CMatrix (n₁ * n₂)) ≠ 0 := by
      intro hzero
      apply X.2
      apply Subtype.ext
      exact hzero
    apply (div_le_iff₀ (chiSqForm_pos kappaHalfWeight hin.2 X.1.2.1 hne)).mpr
    exact chiSqForm_tensor_le_max E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂ X.1.2.1 X.1.2.2
  · exact (chiSqStateSDPI_nonneg kappaHalfWeight E₁ hσ₁ hEσ₁.2).trans (le_max_left _ _)

/-- Binary case (i) of `thm::chisq_tensorize` in arXiv:1904.06562, proved for
arbitrary rectangular quantum channels. -/
theorem chiSquareHalf_tensorization_two {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (σ₁ : CMatrix n₁) (σ₂ : CMatrix n₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) :
    chiSqStateSDPI kappaHalfWeight (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) =
      max (chiSqStateSDPI kappaHalfWeight E₁ σ₁)
        (chiSqStateSDPI kappaHalfWeight E₂ σ₂) :=
  le_antisymm
    (chiSquareHalf_tensorization_two_upper_bound E₁ E₂ σ₁ σ₂ hσ₁ hσ₂ hEσ₁ hEσ₂)
    (chiSquareHalf_tensorization_two_lower_bound E₁ E₂ σ₁ σ₂ hσ₁ hσ₂ hEσ₁ hEσ₂)

end

end Tensorization
