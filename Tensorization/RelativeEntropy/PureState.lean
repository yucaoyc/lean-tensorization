module

public import Tensorization.RelativeEntropy.MinOutput

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder Topology _root_.Matrix

def IsNormalizedVector {n : ℕ} (χ : Fin n → ℂ) : Prop := χ ⬝ᵥ star χ = 1

def vectorProjector {n : ℕ} (χ : Fin n → ℂ) : CMatrix n :=
  Matrix.vecMulVec χ (star χ)

@[simp] theorem vectorProjector_apply {n : ℕ} (χ : Fin n → ℂ) (a b : Fin n) :
    vectorProjector χ a b = χ a * star (χ b) := rfl

theorem isNormalizedVector_star {n : ℕ} {χ : Fin n → ℂ}
    (hχ : IsNormalizedVector χ) : IsNormalizedVector (star χ) := by
  change χ ⬝ᵥ star χ = 1 at hχ
  change star χ ⬝ᵥ star (star χ) = 1
  simpa only [star_star, dotProduct_comm] using hχ

theorem isNormalizedVector_unitary_mulVec {n : ℕ}
    (U : unitary (CMatrix n)) {χ : Fin n → ℂ}
    (hχ : IsNormalizedVector χ) :
    IsNormalizedVector ((U : CMatrix n) *ᵥ χ) := by
  change χ ⬝ᵥ star χ = 1 at hχ
  change (U : CMatrix n) *ᵥ χ ⬝ᵥ star ((U : CMatrix n) *ᵥ χ) = 1
  rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]
  have hU : (U : CMatrix n)ᴴ * (U : CMatrix n) = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self U)
  rw [hU]
  simpa only [Matrix.vecMul_one, dotProduct_comm] using hχ

theorem vectorProjector_star {n : ℕ} (χ : Fin n → ℂ) :
    vectorProjector (star χ) = matrixConj (vectorProjector χ) := by
  ext a b
  simp [vectorProjector_apply, matrixConj_apply, mul_comm]

theorem vectorProjector_unitary_mulVec {n : ℕ}
    (U : unitary (CMatrix n)) (χ : Fin n → ℂ) :
    vectorProjector ((U : CMatrix n) *ᵥ χ) =
      (U : CMatrix n) * vectorProjector χ * (U : CMatrix n)ᴴ := by
  simp only [vectorProjector, Matrix.star_mulVec, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul]

theorem isDensity_vectorProjector {n : ℕ} {χ : Fin n → ℂ}
    (hχ : IsNormalizedVector χ) : IsDensity (vectorProjector χ) := by
  refine ⟨?_, ?_⟩
  · exact Matrix.posSemidef_vecMulVec_self_star χ
  · change Matrix.trace (Matrix.vecMulVec χ (star χ)) = 1
    rw [Matrix.trace_vecMulVec]
    exact hχ

theorem vectorProjector_mul_self {n : ℕ} {χ : Fin n → ℂ}
    (hχ : IsNormalizedVector χ) :
    vectorProjector χ * vectorProjector χ = vectorProjector χ := by
  change Matrix.vecMulVec χ (star χ) * Matrix.vecMulVec χ (star χ) =
    Matrix.vecMulVec χ (star χ)
  rw [Matrix.vecMulVec_mul_vecMulVec]
  have h : star χ ⬝ᵥ χ = 1 := by
    rw [dotProduct_comm]
    exact hχ
  rw [h, one_smul]

theorem isPureState_vectorProjector {n : ℕ} {χ : Fin n → ℂ}
    (hχ : IsNormalizedVector χ) : IsPureState (vectorProjector χ) :=
  ⟨isDensity_vectorProjector hχ, vectorProjector_mul_self hχ⟩

theorem spectralProjection_eq_vectorProjector {n : ℕ}
    (U : unitary (CMatrix n)) (i : Fin n) :
    spectralProjection U i = vectorProjector ((U : CMatrix n) *ᵥ Pi.single i 1) := by
  have hstar : star (Pi.single i (1 : ℂ)) =
      (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    ext j
    simp [Pi.single_apply]
  simp only [spectralProjection, vectorProjector, Unitary.coe_star,
    Matrix.star_eq_conjTranspose]
  rw [show Matrix.single i i (1 : ℂ) =
      Matrix.vecMulVec (Pi.single i 1) (star (Pi.single i 1)) by
    rw [hstar]
    exact Matrix.single_eq_single_vecMulVec_single i i]
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private theorem eigenvalue_eq_zero_or_one_of_idempotent {n : ℕ} {ρ : CMatrix n}
    (hρ : IsDensity ρ) (hproj : ρ * ρ = ρ) (i : Fin n) :
    hρ.1.isHermitian.eigenvalues i = 0 ∨ hρ.1.isHermitian.eigenvalues i = 1 := by
  have hfc : cfc (fun x : ℝ => x ^ 2) ρ = cfc (id : ℝ → ℝ) ρ := by
    rw [cfc_pow_id ρ 2 hρ.1.isHermitian.isSelfAdjoint,
      cfc_id ℝ ρ hρ.1.isHermitian.isSelfAdjoint]
    simpa [pow_two] using hproj
  have heq := eqOn_of_cfc_eq_cfc hfc (continuousOn_matrix_spectrum ρ _)
    (continuousOn_matrix_spectrum ρ _) hρ.1.isHermitian.isSelfAdjoint
  have hi := heq (hρ.1.isHermitian.eigenvalues_mem_spectrum_real i)
  simp only [id_eq] at hi
  have hfactor : hρ.1.isHermitian.eigenvalues i *
      (hρ.1.isHermitian.eigenvalues i - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with hi0 | hi1
  · exact Or.inl hi0
  · exact Or.inr (sub_eq_zero.mp hi1)

theorem isPureState_iff_exists_normalized_vectorProjector {n : ℕ} (ρ : CMatrix n) :
    IsPureState ρ ↔
      ∃ χ : Fin n → ℂ, IsNormalizedVector χ ∧ ρ = vectorProjector χ := by
  constructor
  · intro hρ
    let hH := hρ.1.1.isHermitian
    let r := hH.eigenvalues
    have hr01 : ∀ i, r i = 0 ∨ r i = 1 := fun i =>
      eigenvalue_eq_zero_or_one_of_idempotent hρ.1 hρ.2 i
    have hsum : ∑ i, r i = 1 := hρ.1.sum_eigenvalues
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ i, r i) ≠ 0 by rw [hsum]; exact one_ne_zero)
    have hri : r i = 1 := (hr01 i).resolve_left hi
    have hsum' : r i + ∑ j ∈ Finset.univ.erase i, r j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hsum
    rw [hri] at hsum'
    have herase : ∑ j ∈ Finset.univ.erase i, r j = 0 := by linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hρ.1.1.eigenvalues_nonneg j)).mp herase
    have hrj : ∀ j, j ≠ i → r j = 0 := fun j hji =>
      hzero j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    let χ : Fin n → ℂ := (hH.eigenvectorUnitary : CMatrix n) *ᵥ Pi.single i 1
    have hbasis : IsNormalizedVector (Pi.single i (1 : ℂ)) := by
      change Pi.single i 1 ⬝ᵥ star (Pi.single i 1) = 1
      have hstar : star (Pi.single i (1 : ℂ)) =
          (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
        ext j
        simp [Pi.single_apply]
      rw [hstar, dotProduct_single]
      simp
    have hχ : IsNormalizedVector χ :=
      isNormalizedVector_unitary_mulVec hH.eigenvectorUnitary hbasis
    refine ⟨χ, hχ, ?_⟩
    calc
      ρ = ∑ j, r j • spectralProjection hH.eigenvectorUnitary j :=
        spectral_eq_sum_projection hH
      _ = r i • spectralProjection hH.eigenvectorUnitary i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          rw [hrj j hji, zero_smul]
        · simp
      _ = spectralProjection hH.eigenvectorUnitary i := by rw [hri, one_smul]
      _ = vectorProjector χ := spectralProjection_eq_vectorProjector _ i
  · rintro ⟨χ, hχ, rfl⟩
    exact isPureState_vectorProjector hχ

theorem not_isPureState_zero (ρ : CMatrix 0) : ¬ IsPureState ρ := by
  intro hρ
  exact (Nat.not_lt_zero 0) hρ.1.pos_dimension

theorem isPureState_matrixConj {n : ℕ} {ρ : CMatrix n}
    (hρ : IsPureState ρ) : IsPureState (matrixConj ρ) := by
  obtain ⟨χ, hχ, rfl⟩ := (isPureState_iff_exists_normalized_vectorProjector ρ).mp hρ
  apply (isPureState_iff_exists_normalized_vectorProjector _).mpr
  exact ⟨star χ, isNormalizedVector_star hχ, (vectorProjector_star χ).symm⟩

theorem isPureState_unitary_conjugate {n : ℕ} {ρ : CMatrix n}
    (hρ : IsPureState ρ) (U : unitary (CMatrix n)) :
    IsPureState ((U : CMatrix n) * ρ * (U : CMatrix n)ᴴ) := by
  obtain ⟨χ, hχ, rfl⟩ := (isPureState_iff_exists_normalized_vectorProjector ρ).mp hρ
  apply (isPureState_iff_exists_normalized_vectorProjector _).mpr
  exact ⟨(U : CMatrix n) *ᵥ χ, isNormalizedVector_unitary_mulVec U hχ,
    (vectorProjector_unitary_mulVec U χ).symm⟩

end

end Tensorization
