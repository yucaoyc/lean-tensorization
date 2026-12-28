module

public import Tensorization.RelativeEntropy.PureState
public import Tensorization.RelativeEntropy.RandomUnitary

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder _root_.Matrix

/-- A unitary acting on one tensor factor and entrywise-conjugated on the other
fixes the unnormalized maximally entangled vector. -/
theorem tensorMatrix_mulVec_maximallyEntangledVector {N : ℕ}
    (U : unitary (CMatrix N)) :
    tensorMatrix (U : CMatrix N) (matrixConj (U : CMatrix N)) *ᵥ
      maximallyEntangledVector N = maximallyEntangledVector N := by
  classical
  funext i
  obtain ⟨⟨a, b⟩, rfl⟩ := (tensorFinEquiv N N).symm.surjective i
  simp only [Matrix.mulVec, dotProduct, tensorMatrix_apply,
    Equiv.apply_symm_apply, maximallyEntangledVector, matrixConj_apply]
  calc
    (∑ x : Fin (N * N),
        (U : CMatrix N) a ((tensorFinEquiv N N) x).1 *
          (starRingEnd ℂ) ((U : CMatrix N) b ((tensorFinEquiv N N) x).2) *
          if ((tensorFinEquiv N N) x).1 = ((tensorFinEquiv N N) x).2 then 1 else 0) =
        ∑ p : Fin N × Fin N,
          (U : CMatrix N) a p.1 * (starRingEnd ℂ) ((U : CMatrix N) b p.2) *
            if p.1 = p.2 then 1 else 0 :=
      (tensorFinEquiv N N).sum_comp (fun p : Fin N × Fin N =>
        (U : CMatrix N) a p.1 * (starRingEnd ℂ) ((U : CMatrix N) b p.2) *
          if p.1 = p.2 then 1 else 0)
    _ = ∑ c : Fin N, (U : CMatrix N) a c * star ((U : CMatrix N) b c) := by
      rw [Fintype.sum_prod_type]
      simp
    _ = ((U : CMatrix N) * (U : CMatrix N)ᴴ) a b := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro c _
      rfl
    _ = if a = b then 1 else 0 := by
      have hU : (U : CMatrix N) * (U : CMatrix N)ᴴ = 1 := by
        simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self U
      rw [hU, Matrix.one_apply]

namespace RandomUnitaryData

/-- The unitary acting by `Uᵢ` on the first factor and entrywise conjugation
of `Uⱼ` on the second factor. -/
def pairUnitaryMatrix {N : ℕ} (d : RandomUnitaryData N) (i j : Fin d.D) :
    CMatrix (N * N) :=
  tensorMatrix (d.U i : CMatrix N) (matrixConj (d.U j : CMatrix N))

/-- The pair matrix packaged as a unitary. -/
def pairUnitary {N : ℕ} (d : RandomUnitaryData N) (i j : Fin d.D) :
    unitary (CMatrix (N * N)) where
  val := d.pairUnitaryMatrix i j
  property := by
    have hUi_left : (d.U i : CMatrix N)ᴴ * (d.U i : CMatrix N) = 1 := by
      simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self (d.U i)
    have hUi_right : (d.U i : CMatrix N) * (d.U i : CMatrix N)ᴴ = 1 := by
      simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self (d.U i)
    have hUj_left : (matrixConj (d.U j : CMatrix N))ᴴ *
        matrixConj (d.U j : CMatrix N) = 1 := by
      simpa only [conjugate_U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self (d.conjugate.U j)
    have hUj_right : matrixConj (d.U j : CMatrix N) *
        (matrixConj (d.U j : CMatrix N))ᴴ = 1 := by
      simpa only [conjugate_U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self (d.conjugate.U j)
    constructor
    · change (d.pairUnitaryMatrix i j)ᴴ * d.pairUnitaryMatrix i j = 1
      rw [pairUnitaryMatrix, tensorMatrix_conjTranspose, tensorMatrix_mul,
        hUi_left, hUj_left, tensorMatrix_one]
    · change d.pairUnitaryMatrix i j * (d.pairUnitaryMatrix i j)ᴴ = 1
      rw [pairUnitaryMatrix, tensorMatrix_conjTranspose, tensorMatrix_mul,
        hUi_right, hUj_right, tensorMatrix_one]

@[simp] theorem coe_pairUnitary {N : ℕ} (d : RandomUnitaryData N) (i j : Fin d.D) :
    (d.pairUnitary i j : CMatrix (N * N)) = d.pairUnitaryMatrix i j := rfl

@[simp] theorem pairUnitaryMatrix_conjTranspose {N : ℕ}
    (d : RandomUnitaryData N) (i j : Fin d.D) :
    (d.pairUnitaryMatrix i j)ᴴ =
      tensorMatrix (d.U i : CMatrix N)ᴴ (d.U j : CMatrix N)ᵀ := by
  rw [pairUnitaryMatrix, tensorMatrix_conjTranspose]
  have h : (matrixConj (d.U j : CMatrix N))ᴴ = (d.U j : CMatrix N)ᵀ := by
    ext a b
    simp [matrixConj_apply]
  rw [h]

@[simp] theorem pairUnitary_conjTranspose {N : ℕ}
    (d : RandomUnitaryData N) (i j : Fin d.D) :
    (d.pairUnitary i j : CMatrix (N * N))ᴴ =
      tensorMatrix (d.U i : CMatrix N)ᴴ (d.U j : CMatrix N)ᵀ := by
  rw [coe_pairUnitary, pairUnitaryMatrix_conjTranspose]

/-- The entangled output indexed by a pair of ensemble elements. -/
def pairOutput {N : ℕ} (d : RandomUnitaryData N) (i j : Fin d.D) : CMatrix (N * N) :=
  d.pairUnitaryMatrix i j * maximallyEntangled N * (d.pairUnitaryMatrix i j)ᴴ

/-- Equal ensemble indices preserve the maximally entangled output exactly. -/
@[simp] theorem pairOutput_same {N : ℕ} (d : RandomUnitaryData N) (i : Fin d.D) :
    d.pairOutput i i = maximallyEntangled N := by
  let χ := maximallyEntangledVector N
  have hv : (d.pairUnitary i i : CMatrix (N * N)) *ᵥ χ = χ := by
    simpa only [coe_pairUnitary, pairUnitaryMatrix, χ] using
      tensorMatrix_mulVec_maximallyEntangledVector (d.U i)
  have hproj := vectorProjector_unitary_mulVec (d.pairUnitary i i) χ
  rw [hv] at hproj
  change d.pairUnitaryMatrix i i * ((N : ℝ)⁻¹ • vectorProjector χ) *
    (d.pairUnitaryMatrix i i)ᴴ = (N : ℝ)⁻¹ • vectorProjector χ
  rw [← d.coe_pairUnitary i i, Matrix.mul_smul, Matrix.smul_mul, ← hproj]

/-- Every pair output is pure in positive dimension. -/
theorem isPureState_pairOutput {N : ℕ} (hN : 0 < N) (d : RandomUnitaryData N)
    (i j : Fin d.D) : IsPureState (d.pairOutput i j) := by
  have hpure : IsPureState (maximallyEntangled N) :=
    ⟨isDensity_maximallyEntangled hN, maximallyEntangled_mul_self hN⟩
  simpa only [pairOutput, coe_pairUnitary] using
    isPureState_unitary_conjugate hpure (d.pairUnitary i j)

private theorem tensor_conjugate_apply_tensor {N : ℕ} (d : RandomUnitaryData N)
    (A B : CMatrix N) :
    (d.channel.tensor d.channel.conjugate).apply (tensorMatrix A B) =
      ∑ i, ∑ j, (d.p i * d.p j) •
        (d.pairUnitaryMatrix i j * tensorMatrix A B * (d.pairUnitaryMatrix i j)ᴴ) := by
  have hconj : d.channel.conjugate.apply B =
      ∑ j, d.p j • (matrixConj (d.U j : CMatrix N) * B *
        (matrixConj (d.U j : CMatrix N))ᴴ) := by
    rw [← d.conjugate_channel]
    have h := d.conjugate.channel_apply B
    change d.conjugate.channel.apply B =
      ∑ j, d.p j • (matrixConj (d.U j : CMatrix N) * B *
        (matrixConj (d.U j : CMatrix N))ᴴ) at h
    exact h
  rw [QuantumChannel.apply_tensor, d.channel_apply, hconj]
  simp only [pairUnitaryMatrix, tensorMatrix_conjTranspose, tensorMatrix_mul]
  ext a b
  simp [tensorMatrix_apply, Complex.real_smul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The tensor-conjugate random-unitary channel has the same finite weighted
pair-unitary expansion on every global matrix. -/
theorem tensor_conjugate_apply {N : ℕ}
    (d : RandomUnitaryData N) (X : CMatrix (N * N)) :
    (d.channel.tensor d.channel.conjugate).apply X =
      ∑ i, ∑ j, (d.p i * d.p j) •
        (d.pairUnitaryMatrix i j * X * (d.pairUnitaryMatrix i j)ᴴ) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
      rw [(d.channel.tensor d.channel.conjugate).map_add, hX, hY]
      simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  | h_std_basis i j x =>
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (tensorFinEquiv N N).symm.surjective i
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (tensorFinEquiv N N).symm.surjective j
      have hs := QuantumChannel.tensorMatrix_single i₁ j₁ i₂ j₂ x 1
      simp only [mul_one] at hs
      rw [← hs]
      exact tensor_conjugate_apply_tensor d _ _

end RandomUnitaryData

end

end Tensorization
