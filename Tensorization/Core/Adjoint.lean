module

public import Tensorization.Core.Kraus
public import Tensorization.Core.OperatorMonotone
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix

namespace QuantumChannel

/-- The Hilbert–Schmidt adjoint of a finite Kraus channel. Its input and output
matrix dimensions are reversed relative to the original channel. -/
def adjoint {n m : ℕ} (E : QuantumChannel n m) : CMatrix m →ₗ[ℂ] CMatrix n where
  toFun B := (E.kraus.map fun (K : Matrix (Fin m) (Fin n) ℂ) => Kᴴ * B * K).sum
  map_add' B C := by
    simp only [Matrix.mul_add, Matrix.add_mul, List.sum_map_add]
  map_smul' r B := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, List.smul_sum, List.map_map,
      RingHom.id_apply]
    rfl

@[simp] theorem adjoint_apply {n m : ℕ} (E : QuantumChannel n m) (B : CMatrix m) :
    E.adjoint B = (E.kraus.map fun (K : Matrix (Fin m) (Fin n) ℂ) =>
      Kᴴ * B * K).sum := rfl

@[simp] theorem adjoint_zero {n m : ℕ} (E : QuantumChannel n m) :
    E.adjoint 0 = 0 := E.adjoint.map_zero

@[simp] theorem adjoint_add {n m : ℕ} (E : QuantumChannel n m) (B C : CMatrix m) :
    E.adjoint (B + C) = E.adjoint B + E.adjoint C := E.adjoint.map_add B C

@[simp] theorem adjoint_smul {n m : ℕ} (E : QuantumChannel n m) (r : ℂ)
    (B : CMatrix m) : E.adjoint (r • B) = r • E.adjoint B := E.adjoint.map_smul r B

@[simp] theorem apply_conjTranspose {n m : ℕ} (E : QuantumChannel n m)
    (A : CMatrix n) : E.apply Aᴴ = (E.apply A)ᴴ := by
  simp only [apply, Matrix.conjTranspose_list_sum, List.map_map, Function.comp_def,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

@[simp] theorem adjoint_conjTranspose {n m : ℕ} (E : QuantumChannel n m)
    (B : CMatrix m) : E.adjoint Bᴴ = (E.adjoint B)ᴴ := by
  simp only [adjoint_apply, Matrix.conjTranspose_list_sum, List.map_map, Function.comp_def,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Hilbert–Schmidt adjointness, without assuming that either matrix is Hermitian. -/
theorem adjoint_trace {n m : ℕ} (E : QuantumChannel n m)
    (A : CMatrix n) (B : CMatrix m) :
    Matrix.trace (E.apply A * B) = Matrix.trace (A * E.adjoint B) := by
  rw [apply, adjoint_apply, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
  simp only [Matrix.trace_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro K _
  calc
    Matrix.trace (K * A * Kᴴ * B) = Matrix.trace (K * (A * Kᴴ * B)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((A * Kᴴ * B) * K) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (A * (Kᴴ * B * K)) := by simp only [Matrix.mul_assoc]

/-- The sesquilinear Hilbert–Schmidt adjoint identity used in the resolvent
variational calculation. -/
theorem adjoint_hs {n m : ℕ} (E : QuantumChannel n m)
    (A : CMatrix n) (B : CMatrix m) :
    Matrix.trace ((E.apply A)ᴴ * B) = Matrix.trace (Aᴴ * E.adjoint B) := by
  rw [← apply_conjTranspose, adjoint_trace]

theorem adjoint_posSemidef {n m : ℕ} (E : QuantumChannel n m) {B : CMatrix m}
    (hB : B.PosSemidef) : (E.adjoint B).PosSemidef := by
  rw [adjoint_apply]
  apply (Matrix.PosSemidef.addSubmonoid (Fin n) ℂ).list_sum_mem
  intro X hX
  obtain ⟨K, _, rfl⟩ := List.mem_map.mp hX
  change (Kᴴ * B * K).PosSemidef
  simpa only [Matrix.conjTranspose_conjTranspose] using
    hB.mul_mul_conjTranspose_same Kᴴ

/-- The reversed Kraus representation gives complete positivity of the adjoint. -/
theorem adjoint_completelyPositive {n m : ℕ} (E : QuantumChannel n m) (k : ℕ)
    {X : CMatrix (k * m)} (hX : X.PosSemidef) :
    ((E.ampliate k).adjoint X).PosSemidef :=
  adjoint_posSemidef _ hX

theorem adjoint_unital {n m : ℕ} (E : QuantumChannel n m) : E.adjoint 1 = 1 := by
  simpa only [adjoint_apply, Matrix.mul_one, Matrix.one_mul] using E.tracePreserving

theorem adjoint_isHermitian {n m : ℕ} (E : QuantumChannel n m) {B : CMatrix m}
    (hB : B.IsHermitian) : (E.adjoint B).IsHermitian := by
  change (E.adjoint B)ᴴ = E.adjoint B
  rw [← adjoint_conjTranspose, hB.eq]

/-- The Kadison–Schwarz defect is the explicit Kraus sum of squares. -/
theorem schwarz_identity {n m : ℕ} (E : QuantumChannel n m) (B : CMatrix m) :
    E.adjoint (Bᴴ * B) - (E.adjoint B)ᴴ * E.adjoint B =
      (E.kraus.map fun (K : Matrix (Fin m) (Fin n) ℂ) =>
        (B * K - K * E.adjoint B)ᴴ * (B * K - K * E.adjoint B)).sum := by
  let P := E.adjoint B
  have hterm (K : Matrix (Fin m) (Fin n) ℂ) :
      (B * K - K * P)ᴴ * (B * K - K * P) =
        Kᴴ * (Bᴴ * B) * K - (Kᴴ * Bᴴ * K) * P - Pᴴ * (Kᴴ * B * K) +
          Pᴴ * (Kᴴ * K) * P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hsum :
      (E.kraus.map fun K => (B * K - K * P)ᴴ * (B * K - K * P)).sum =
        (E.kraus.map fun K => Kᴴ * (Bᴴ * B) * K).sum -
          (E.kraus.map fun K => (Kᴴ * Bᴴ * K) * P).sum -
          (E.kraus.map fun K => Pᴴ * (Kᴴ * B * K)).sum +
          (E.kraus.map fun K => Pᴴ * (Kᴴ * K) * P).sum := by
    simp_rw [hterm]
    simp only [sub_eq_add_neg, List.sum_map_add, List.sum_neg, List.map_map,
      Function.comp_def]
  rw [hsum, List.sum_map_mul_right, List.sum_map_mul_left,
    List.sum_map_mul_right, List.sum_map_mul_left]
  change E.adjoint (Bᴴ * B) - Pᴴ * P =
    E.adjoint (Bᴴ * B) - E.adjoint Bᴴ * P - Pᴴ * E.adjoint B +
      Pᴴ * (E.kraus.map fun K => Kᴴ * K).sum * P
  rw [adjoint_conjTranspose, E.tracePreserving]
  noncomm_ring

/-- The right-multiplication Schwarz defect, obtained by applying
`schwarz_identity` to `Bᴴ`. -/
theorem schwarz_right_identity {n m : ℕ} (E : QuantumChannel n m) (B : CMatrix m) :
    E.adjoint (B * Bᴴ) - E.adjoint B * (E.adjoint B)ᴴ =
      (E.kraus.map fun (K : Matrix (Fin m) (Fin n) ℂ) =>
        let C := Kᴴ * B - E.adjoint B * Kᴴ
        C * Cᴴ).sum := by
  simpa only [Matrix.conjTranspose_conjTranspose, adjoint_conjTranspose,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul] using E.schwarz_identity Bᴴ

theorem schwarz {n m : ℕ} (E : QuantumChannel n m) (B : CMatrix m) :
    (E.adjoint B)ᴴ * E.adjoint B ≤ E.adjoint (Bᴴ * B) := by
  rw [Matrix.le_iff, schwarz_identity]
  apply (Matrix.PosSemidef.addSubmonoid (Fin n) ℂ).list_sum_mem
  intro X hX
  obtain ⟨K, _, rfl⟩ := List.mem_map.mp hX
  change ((B * K - K * E.adjoint B)ᴴ * (B * K - K * E.adjoint B)).PosSemidef
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem schwarz_right {n m : ℕ} (E : QuantumChannel n m) (B : CMatrix m) :
    E.adjoint B * (E.adjoint B)ᴴ ≤ E.adjoint (B * Bᴴ) := by
  rw [Matrix.le_iff, schwarz_right_identity]
  apply (Matrix.PosSemidef.addSubmonoid (Fin n) ℂ).list_sum_mem
  intro X hX
  obtain ⟨K, _, rfl⟩ := List.mem_map.mp hX
  change ((Kᴴ * B - E.adjoint B * Kᴴ) * (Kᴴ * B - E.adjoint B * Kᴴ)ᴴ).PosSemidef
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Kraus operators of the Petz recovery map in arXiv:1904.06562,
`eqn::petz_recovery`. -/
noncomputable def petzRecoveryKraus {n m : ℕ} (E : QuantumChannel n m)
    (σ : CMatrix n) (K : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  CFC.sqrt σ * Kᴴ * (CFC.sqrt (E.apply σ))⁻¹

private theorem cfcSqrt_isHermitian {n : ℕ} (A : CMatrix n) :
    (CFC.sqrt A).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private theorem cfcInvSqrt_isHermitian {n : ℕ} (A : CMatrix n) :
    (CFC.sqrt A)⁻¹.IsHermitian :=
  (cfcSqrt_isHermitian A).inv

private theorem invSqrt_mul_mul_invSqrt {n : ℕ} {A : CMatrix n} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  let Q := CFC.sqrt A
  have hQunit : IsUnit Q :=
    CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hA.isStrictlyPositive
  have hQsq : Q * Q = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc
    Q⁻¹ * A * Q⁻¹ = Q⁻¹ * (Q * Q) * Q⁻¹ := by rw [hQsq]
    _ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      have hdet := (Matrix.isUnit_iff_isUnit_det Q).mp hQunit
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- The recovery Kraus operators satisfy the trace-preservation completeness
sum. This is proved independently of adjoint unitality. -/
theorem petzRecovery_tracePreserving {n m : ℕ} (E : QuantumChannel n m)
    (σ : CMatrix n) (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) :
    ((E.kraus.map (petzRecoveryKraus E σ)).map fun R => Rᴴ * R).sum = 1 := by
  let S := CFC.sqrt σ
  let T := (CFC.sqrt (E.apply σ))⁻¹
  have hS : S.IsHermitian := cfcSqrt_isHermitian σ
  have hT : T.IsHermitian := cfcInvSqrt_isHermitian (E.apply σ)
  have hSsq : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hsand : T * E.apply σ * T = 1 := invSqrt_mul_mul_invSqrt hEσ
  have hterm (K : Matrix (Fin m) (Fin n) ℂ) :
      (petzRecoveryKraus E σ K)ᴴ * petzRecoveryKraus E σ K =
        T * (K * σ * Kᴴ) * T := by
    simp only [petzRecoveryKraus, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    change (Tᴴ * (K * Sᴴ)) * (S * Kᴴ * T) = T * (K * σ * Kᴴ) * T
    rw [hT.eq, hS.eq]
    calc
      (T * (K * S)) * (S * Kᴴ * T) = T * (K * (S * S) * Kᴴ) * T := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSsq]
  simp only [List.map_map, Function.comp_def, hterm]
  rw [List.sum_map_mul_right, List.sum_map_mul_left]
  exact hsand

/-- The CPTP Petz recovery channel, with input dimension `m` and output
dimension `n`, recovering `σ` through `E : QuantumChannel n m`. -/
noncomputable def petzRecovery {n m : ℕ} (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) : QuantumChannel m n where
  kraus := E.kraus.map (petzRecoveryKraus E σ)
  tracePreserving := E.petzRecovery_tracePreserving σ hσ hEσ

@[simp] theorem petzRecovery_apply {n m : ℕ} (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) (X : CMatrix m) :
    (E.petzRecovery hσ hEσ).apply X =
      (E.kraus.map fun K => petzRecoveryKraus E σ K * X *
        (petzRecoveryKraus E σ K)ᴴ).sum := by
  simp only [apply, petzRecovery, List.map_map, Function.comp_def]

/-- The Petz recovery channel fixes the reference state, as asserted after
`eqn::petz_recovery` in arXiv:1904.06562. -/
theorem petzRecovery_apply_output {n m : ℕ} (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) :
    (E.petzRecovery hσ hEσ).apply (E.apply σ) = σ := by
  let S := CFC.sqrt σ
  let T := (CFC.sqrt (E.apply σ))⁻¹
  have hS : S.IsHermitian := cfcSqrt_isHermitian σ
  have hT : T.IsHermitian := cfcInvSqrt_isHermitian (E.apply σ)
  have hSsq : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hsand : T * E.apply σ * T = 1 := invSqrt_mul_mul_invSqrt hEσ
  have hterm (K : Matrix (Fin m) (Fin n) ℂ) :
      petzRecoveryKraus E σ K * E.apply σ * (petzRecoveryKraus E σ K)ᴴ =
        S * (Kᴴ * K) * S := by
    simp only [petzRecoveryKraus, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    change (S * Kᴴ * T) * E.apply σ * (Tᴴ * (K * Sᴴ)) = S * (Kᴴ * K) * S
    rw [hT.eq, hS.eq]
    calc
      (S * Kᴴ * T) * E.apply σ * (T * (K * S)) =
          S * (Kᴴ * (T * E.apply σ * T) * K) * S := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hsand]; simp
  rw [petzRecovery_apply]
  simp only [hterm]
  rw [List.sum_map_mul_right, List.sum_map_mul_left, E.tracePreserving]
  simpa only [Matrix.mul_one, Matrix.one_mul] using hSsq

end QuantumChannel

end

end Tensorization
