module

public import Tensorization.Core.OperatorMonotone
public import Tensorization.Core.Kraus
public import Tensorization.Core.Density
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix

/-- The spectral quadratic form for a quantum chi-square weight, from
arXiv:1904.06562. -/
noncomputable def spectralChiSqForm {n : ℕ} (κ : ℝ → ℝ)
    (σ A : CMatrix n) (hσ : σ.PosDef) : ℝ :=
  let U := hσ.isHermitian.eigenvectorUnitary
  let B := (star U : CMatrix n) * A * U
  ∑ i, ∑ j, κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
    Complex.normSq (B i j) / hσ.isHermitian.eigenvalues j

/-- The weighted quantum chi-square quadratic form, zero outside the
positive-definite regime in which the paper defines it. -/
noncomputable def chiSqForm {n : ℕ} (κ : ℝ → ℝ) (σ A : CMatrix n) : ℝ := by
  classical
  exact if hσ : σ.PosDef then spectralChiSqForm κ σ A hσ else 0

theorem chiSqForm_eq_spectral {n : ℕ} (κ : ℝ → ℝ) {σ A : CMatrix n}
    (hσ : σ.PosDef) :
    chiSqForm κ σ A = spectralChiSqForm κ σ A hσ := by
  classical
  rw [chiSqForm, dite_eq_left hσ]

/-- The inverse-square-root weight `κ₁/₂(x)=x^(-1/2)` used in case (i) of
arXiv:1904.06562 `thm::chisq_tensorize`. -/
noncomputable def kappaHalf (x : ℝ) : ℝ := x ^ (-(1 / 2) : ℝ)

/-- Entrywise multiplication by a real coefficient matrix. -/
noncomputable def entrywiseLinearMap {n : ℕ} (c : Fin n → Fin n → ℝ) :
    CMatrix n →ₗ[ℂ] CMatrix n where
  toFun B := Matrix.of fun i j => (c i j : ℂ) * B i j
  map_add' A B := by
    apply Matrix.ext
    intro i j
    simp [mul_add]
  map_smul' r A := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Left/right matrix multiplication as a complex-linear superoperator. -/
noncomputable def leftRightLinearMap {n : ℕ} (L R : CMatrix n) :
    CMatrix n →ₗ[ℂ] CMatrix n where
  toFun A := L * A * R
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp

/-- Entrywise scalar multiplication after conjugation by a unitary. -/
noncomputable def unitaryEntrywise {n : ℕ} (c : Fin n → Fin n → ℝ)
    (U : unitary (CMatrix n)) : CMatrix n →ₗ[ℂ] CMatrix n :=
  leftRightLinearMap (U : CMatrix n) (star U) ∘ₗ entrywiseLinearMap c ∘ₗ
    leftRightLinearMap (star U) (U : CMatrix n)

/-- The spectral entrywise form of `Omega`, bundled as a complex-linear map. -/
noncomputable def spectralOmega {n : ℕ} (κ : ℝ → ℝ) (σ : CMatrix n)
    (hσ : σ.PosDef) : CMatrix n →ₗ[ℂ] CMatrix n :=
  unitaryEntrywise
    (fun i j => κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
      hσ.isHermitian.eigenvalues j) hσ.isHermitian.eigenvectorUnitary

/-- The inverse spectral entrywise map, with reciprocal coefficients. -/
noncomputable def spectralOmegaInverse {n : ℕ} (κ : ℝ → ℝ) (σ : CMatrix n)
    (hσ : σ.PosDef) : CMatrix n →ₗ[ℂ] CMatrix n :=
  unitaryEntrywise
    (fun i j => (κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
      hσ.isHermitian.eigenvalues j)⁻¹) hσ.isHermitian.eigenvectorUnitary

/-- The weighted metric superoperator from arXiv:1904.06562,
totalized by zero outside the positive-definite regime. -/
noncomputable def Omega {n : ℕ} (κ : ℝ → ℝ) (σ : CMatrix n) :
    CMatrix n →ₗ[ℂ] CMatrix n := by
  classical
  exact if hσ : σ.PosDef then spectralOmega κ σ hσ else 0

/-- A totalized inverse companion to `Omega`; on positive-definite inputs it is
`spectralOmegaInverse`. -/
noncomputable def OmegaInverse {n : ℕ} (κ : ℝ → ℝ) (σ : CMatrix n) :
    CMatrix n →ₗ[ℂ] CMatrix n := by
  classical
  exact if hσ : σ.PosDef then spectralOmegaInverse κ σ hσ else 0

/-- The two-sided square-root superoperator `Γ_σ(A)=√σ A √σ`. -/
noncomputable def Gamma {n : ℕ} (σ : CMatrix n) : CMatrix n →ₗ[ℂ] CMatrix n where
  toFun A := CFC.sqrt σ * A * CFC.sqrt σ
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp

@[simp] theorem Omega_apply_of_posDef {n : ℕ} (κ : ℝ → ℝ) {σ A : CMatrix n}
    (hσ : σ.PosDef) : Omega κ σ A = spectralOmega κ σ hσ A := by
  classical
  rw [Omega, dite_eq_left hσ]

@[simp] theorem OmegaInverse_apply_of_posDef {n : ℕ} (κ : ℝ → ℝ) {σ A : CMatrix n}
    (hσ : σ.PosDef) : OmegaInverse κ σ A = spectralOmegaInverse κ σ hσ A := by
  classical
  rw [OmegaInverse, dite_eq_left hσ]

/-- The entry formula defining the weighted metric in the eigenbasis of `σ`. -/
theorem spectralOmega_apply_entry {n : ℕ} (κ : ℝ → ℝ) {σ A : CMatrix n}
    (hσ : σ.PosDef) :
    spectralOmega κ σ hσ A =
      hσ.isHermitian.eigenvectorUnitary *
        (Matrix.of fun i j =>
          ((κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
            hσ.isHermitian.eigenvalues j : ℝ) : ℂ) *
            ((star hσ.isHermitian.eigenvectorUnitary : CMatrix n) * A *
              hσ.isHermitian.eigenvectorUnitary) i j) *
        star hσ.isHermitian.eigenvectorUnitary := rfl

private theorem unitaryEntrywise_trace {n : ℕ} (c : Fin n → Fin n → ℝ)
    (U : unitary (CMatrix n)) (A : CMatrix n) :
    Matrix.trace (Aᴴ * unitaryEntrywise c U A) =
      ∑ i, ∑ j, (c i j : ℂ) *
        Complex.normSq (((star U : CMatrix n) * A * U) i j) := by
  let B := (star U : CMatrix n) * A * U
  let C := unitaryEntrywise c U A
  have hUs : star (U : CMatrix n) * (U : CMatrix n) = 1 :=
    Unitary.coe_star_mul_self U
  have htr : Matrix.trace (Aᴴ * C) = Matrix.trace (Bᴴ *
      (Matrix.of fun i j => (c i j : ℂ) * B i j)) := by
    calc
      Matrix.trace (Aᴴ * C) = Matrix.trace (star (U : CMatrix n) * (Aᴴ * C) * (U : CMatrix n)) := by
        rw [Matrix.trace_mul_cycle]
        have hUU : (U : CMatrix n) * star (U : CMatrix n) = 1 :=
          Unitary.coe_mul_star_self U
        simp only [hUU, Matrix.one_mul]
      _ = _ := by
        let D : CMatrix n := Matrix.of fun i j => (c i j : ℂ) * B i j
        change Matrix.trace (star (U : CMatrix n) * (Aᴴ *
          ((U : CMatrix n) * D * star (U : CMatrix n))) * (U : CMatrix n)) =
            Matrix.trace (Bᴴ * D)
        have hB : Bᴴ = star (U : CMatrix n) * Aᴴ * (U : CMatrix n) := by
          change (star (U : CMatrix n) * A * (U : CMatrix n))ᴴ = _
          simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          exact (Matrix.mul_assoc _ _ _).symm
        have hre : star (U : CMatrix n) * (Aᴴ *
            ((U : CMatrix n) * D * star (U : CMatrix n))) * (U : CMatrix n) =
            (star (U : CMatrix n) * Aᴴ * (U : CMatrix n)) * D *
              (star (U : CMatrix n) * (U : CMatrix n)) := by
          noncomm_ring
        rw [hre, hUs, Matrix.mul_one, hB]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change star (B i j) * ((c i j : ℂ) * B i j) =
    (c i j : ℂ) * Complex.normSq (B i j)
  rw [RCLike.star_def, Complex.normSq_eq_conj_mul_self]
  ring

/-- Two-direction Hilbert–Schmidt pairing with an entrywise multiplier. -/
theorem unitaryEntrywise_trace_pair {n : ℕ} (c : Fin n → Fin n → ℝ)
    (U : unitary (CMatrix n)) (A B : CMatrix n) :
    Matrix.trace (Aᴴ * unitaryEntrywise c U B) =
      ∑ i, ∑ j, (c i j : ℂ) *
        (starRingEnd ℂ) (((star U : CMatrix n) * A * U) i j) *
          (((star U : CMatrix n) * B * U) i j) := by
  let X := (star U : CMatrix n) * A * U
  let Y := (star U : CMatrix n) * B * U
  let C := unitaryEntrywise c U B
  have hUs : star (U : CMatrix n) * (U : CMatrix n) = 1 := Unitary.coe_star_mul_self U
  have htr : Matrix.trace (Aᴴ * C) = Matrix.trace (Xᴴ *
      (Matrix.of fun i j => (c i j : ℂ) * Y i j)) := by
    calc
      Matrix.trace (Aᴴ * C) = Matrix.trace (star (U : CMatrix n) * (Aᴴ * C) *
        (U : CMatrix n)) := by
        rw [Matrix.trace_mul_cycle]
        have hUU : (U : CMatrix n) * star (U : CMatrix n) = 1 :=
          Unitary.coe_mul_star_self U
        simp only [hUU, Matrix.one_mul]
      _ = _ := by
        let D : CMatrix n := Matrix.of fun i j => (c i j : ℂ) * Y i j
        change Matrix.trace (star (U : CMatrix n) * (Aᴴ *
          ((U : CMatrix n) * D * star (U : CMatrix n))) * (U : CMatrix n)) =
            Matrix.trace (Xᴴ * D)
        have hX : Xᴴ = star (U : CMatrix n) * Aᴴ * (U : CMatrix n) := by
          change (star (U : CMatrix n) * A * (U : CMatrix n))ᴴ = _
          simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          exact (Matrix.mul_assoc _ _ _).symm
        have hre : star (U : CMatrix n) * (Aᴴ *
            ((U : CMatrix n) * D * star (U : CMatrix n))) * (U : CMatrix n) =
            (star (U : CMatrix n) * Aᴴ * (U : CMatrix n)) * D *
              (star (U : CMatrix n) * (U : CMatrix n)) := by noncomm_ring
        rw [hre, hUs, Matrix.mul_one, hX]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change star (X i j) * ((c i j : ℂ) * Y i j) =
    (c i j : ℂ) * (starRingEnd ℂ) (X i j) * Y i j
  rw [RCLike.star_def]
  ring

/-- Real entrywise multipliers are self-adjoint for Hilbert–Schmidt pairing. -/
theorem unitaryEntrywise_pair_conj {n : ℕ} (c : Fin n → Fin n → ℝ)
    (U : unitary (CMatrix n)) (A B : CMatrix n) :
    Matrix.trace (Aᴴ * unitaryEntrywise c U B) =
      (starRingEnd ℂ) (Matrix.trace (Bᴴ * unitaryEntrywise c U A)) := by
  rw [unitaryEntrywise_trace_pair, unitaryEntrywise_trace_pair]
  simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- `chiSqForm` is the real Hilbert–Schmidt pairing with `Omega`. This holds for
arbitrary complex matrix directions, not only Hermitian ones. -/
theorem chiSqForm_eq_trace_Omega {n : ℕ} (κ : ℝ → ℝ) {σ A : CMatrix n}
    (hσ : σ.PosDef) :
    chiSqForm κ σ A = (Matrix.trace (Aᴴ * Omega κ σ A)).re := by
  rw [chiSqForm_eq_spectral _ hσ, Omega_apply_of_posDef _ hσ]
  change spectralChiSqForm κ σ A hσ =
    (Matrix.trace (Aᴴ * unitaryEntrywise
      (fun i j => κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j) hσ.isHermitian.eigenvectorUnitary A)).re
  rw [unitaryEntrywise_trace]
  simp only [spectralChiSqForm, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.normSq_apply, zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp] theorem chiSqForm_zero {n : ℕ} (κ : ℝ → ℝ) (σ : CMatrix n) :
    chiSqForm κ σ 0 = 0 := by
  classical
  by_cases hσ : σ.PosDef
  · rw [chiSqForm_eq_trace_Omega _ hσ]
    simp
  · simp [chiSqForm, hσ]

/-- Real scaling of a matrix direction scales its weighted form quadratically. -/
theorem chiSqForm_smul {n : ℕ} (κ : ℝ → ℝ) (σ A : CMatrix n) (t : ℝ) :
    chiSqForm κ σ (t • A) = t ^ 2 * chiSqForm κ σ A := by
  classical
  by_cases hσ : σ.PosDef
  · rw [chiSqForm_eq_trace_Omega _ hσ, chiSqForm_eq_trace_Omega _ hσ]
    have hreal : t • A = (t : ℂ) • A := by
      ext i j
      simp [Complex.real_smul]
    rw [hreal, map_smul, Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp [RCLike.star_def, Complex.mul_re, pow_two]
    ring
  · simp [chiSqForm, hσ]

private theorem unitary_diagonal_entry_eq {n : ℕ} {W : CMatrix n}
    {d e : Fin n → ℝ}
    (h : W * Matrix.diagonal (fun i => (e i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * W) {i j : Fin n}
    (hW : W i j ≠ 0) : d i = e j := by
  have hentry := congr_fun (congr_fun h i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
  have hc : (d i : ℂ) = (e j : ℂ) := by
    apply mul_right_cancel₀ hW
    calc
      (d i : ℂ) * W i j = W i j * (e j : ℂ) := hentry.symm
      _ = (e j : ℂ) * W i j := mul_comm _ _
  exact Complex.ofReal_inj.mp hc

/-- The spectral entrywise construction is independent of the chosen unitary
diagonalization. The transition matrix has zero entries between distinct
eigenvalues, which is the explicit multiplicity argument. -/
theorem unitaryEntrywise_eq_of_diagonalization {n : ℕ} {σ : CMatrix n}
    (f : ℝ → ℝ → ℝ) (U V : unitary (CMatrix n)) (d e : Fin n → ℝ)
    (hU : star (U : CMatrix n) * σ * U = Matrix.diagonal (fun i => (d i : ℂ)))
    (hV : star (V : CMatrix n) * σ * V = Matrix.diagonal (fun i => (e i : ℂ)))
    (A : CMatrix n) :
    unitaryEntrywise (fun i j => f (d i) (d j)) U A =
      unitaryEntrywise (fun i j => f (e i) (e j)) V A := by
  have hUs : star (U : CMatrix n) * (U : CMatrix n) = 1 :=
    Unitary.coe_star_mul_self U
  have hUU : (U : CMatrix n) * star (U : CMatrix n) = 1 :=
    Unitary.coe_mul_star_self U
  have hVs : star (V : CMatrix n) * (V : CMatrix n) = 1 :=
    Unitary.coe_star_mul_self V
  have hVV : (V : CMatrix n) * star (V : CMatrix n) = 1 :=
    Unitary.coe_mul_star_self V
  have hσU : σ * (U : CMatrix n) =
      (U : CMatrix n) * Matrix.diagonal (fun i => (d i : ℂ)) := by
    calc
      σ * (U : CMatrix n) =
          ((U : CMatrix n) * star (U : CMatrix n)) * (σ * U) := by
        rw [hUU, Matrix.one_mul]
      _ = (U : CMatrix n) * (star (U : CMatrix n) * σ * U) := by noncomm_ring
      _ = _ := by rw [hU]
  have hσV : σ * (V : CMatrix n) =
      (V : CMatrix n) * Matrix.diagonal (fun i => (e i : ℂ)) := by
    calc
      σ * (V : CMatrix n) =
          ((V : CMatrix n) * star (V : CMatrix n)) * (σ * V) := by
        rw [hVV, Matrix.one_mul]
      _ = (V : CMatrix n) * (star (V : CMatrix n) * σ * V) := by noncomm_ring
      _ = _ := by rw [hV]
  have hstarU : star (U : CMatrix n) * σ =
      Matrix.diagonal (fun i => (d i : ℂ)) * star (U : CMatrix n) := by
    calc
      star (U : CMatrix n) * σ = (star (U : CMatrix n) * σ) *
          ((U : CMatrix n) * star (U : CMatrix n)) := by rw [hUU, Matrix.mul_one]
      _ = (star (U : CMatrix n) * σ * U) * star (U : CMatrix n) := by noncomm_ring
      _ = _ := by rw [hU]
  let W : CMatrix n := star (U : CMatrix n) * V
  have hW : W * Matrix.diagonal (fun i => (e i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * W := by
    calc
      W * Matrix.diagonal (fun i => (e i : ℂ)) =
          star (U : CMatrix n) * ((V : CMatrix n) *
            Matrix.diagonal (fun i => (e i : ℂ))) := by
        simp only [W, Matrix.mul_assoc]
      _ = star (U : CMatrix n) * (σ * V) := by rw [← hσV]
      _ = (star (U : CMatrix n) * σ) * V := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (d i : ℂ)) * star (U : CMatrix n)) * V := by
        rw [hstarU]
      _ = _ := by simp only [W, Matrix.mul_assoc]
  have hentry (B : CMatrix n) :
      entrywiseLinearMap (fun i j => f (d i) (d j)) (W * B * star W) =
        W * entrywiseLinearMap (fun i j => f (e i) (e j)) B * star W := by
    apply Matrix.ext
    intro i j
    simp only [entrywiseLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : W i k = 0
    · simp [hik]
    by_cases hjl : W j l = 0
    · simp [hjl]
    rw [unitary_diagonal_entry_eq hW hik, unitary_diagonal_entry_eq hW hjl]
    ring
  have hinput : star (U : CMatrix n) * A * U =
      W * (star (V : CMatrix n) * A * V) * star W := by
    symm
    calc
      W * (star (V : CMatrix n) * A * V) * star W =
          star (U : CMatrix n) * ((V : CMatrix n) * star (V : CMatrix n)) * A *
            ((V : CMatrix n) * star (V : CMatrix n)) * U := by
        simp only [W, star_mul, star_star]
        noncomm_ring
      _ = star (U : CMatrix n) * A * U := by rw [hVV]; simp
  calc
    unitaryEntrywise (fun i j => f (d i) (d j)) U A =
        (U : CMatrix n) * entrywiseLinearMap (fun i j => f (d i) (d j))
          (star (U : CMatrix n) * A * U) * star (U : CMatrix n) := rfl
    _ = (U : CMatrix n) * entrywiseLinearMap (fun i j => f (d i) (d j))
        (W * (star (V : CMatrix n) * A * V) * star W) * star (U : CMatrix n) := by
      rw [hinput]
    _ = (U : CMatrix n) * (W * entrywiseLinearMap (fun i j => f (e i) (e j))
        (star (V : CMatrix n) * A * V) * star W) * star (U : CMatrix n) := by
      rw [hentry]
    _ = (V : CMatrix n) * entrywiseLinearMap (fun i j => f (e i) (e j))
        (star (V : CMatrix n) * A * V) * star (V : CMatrix n) := by
      calc
        _ = ((U : CMatrix n) * star (U : CMatrix n)) * (V : CMatrix n) *
            entrywiseLinearMap (fun i j => f (e i) (e j))
              (star (V : CMatrix n) * A * V) * star (V : CMatrix n) *
            ((U : CMatrix n) * star (U : CMatrix n)) := by
          simp only [W, star_mul, star_star]
          noncomm_ring
        _ = _ := by rw [hUU]; simp
    _ = unitaryEntrywise (fun i j => f (e i) (e j)) V A := rfl

/-- The entrywise map with unit coefficients is the identity. -/
theorem unitaryEntrywise_one {n : ℕ} (U : unitary (CMatrix n)) (A : CMatrix n) :
    unitaryEntrywise (fun _ _ => 1) U A = A := by
  have hUU : (U : CMatrix n) * star (U : CMatrix n) = 1 :=
    Unitary.coe_mul_star_self U
  change (U : CMatrix n) * entrywiseLinearMap (fun _ _ => 1)
    (star (U : CMatrix n) * A * (U : CMatrix n)) * star (U : CMatrix n) = A
  have he : entrywiseLinearMap (fun _ _ => 1)
      (star (U : CMatrix n) * A * (U : CMatrix n)) =
      star (U : CMatrix n) * A * (U : CMatrix n) := by
    apply Matrix.ext
    intro i j
    simp [entrywiseLinearMap]
  rw [he]
  calc
    (U : CMatrix n) * (star (U : CMatrix n) * A * (U : CMatrix n)) * star (U : CMatrix n) =
        ((U : CMatrix n) * star (U : CMatrix n)) * A *
          ((U : CMatrix n) * star (U : CMatrix n)) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hUU]; simp

/-- Two entrywise maps in the same unitary basis compose by multiplying their
coefficients. -/
theorem unitaryEntrywise_comp {n : ℕ} (c c' : Fin n → Fin n → ℝ)
    (U : unitary (CMatrix n)) (A : CMatrix n) :
    unitaryEntrywise c' U (unitaryEntrywise c U A) =
      unitaryEntrywise (fun i j => c' i j * c i j) U A := by
  have hUs : star (U : CMatrix n) * (U : CMatrix n) = 1 :=
    Unitary.coe_star_mul_self U
  let B := (star U : CMatrix n) * A * U
  let C := entrywiseLinearMap c B
  change (U : CMatrix n) * entrywiseLinearMap c'
    (star (U : CMatrix n) * ((U : CMatrix n) * C * star (U : CMatrix n)) *
      (U : CMatrix n)) * star (U : CMatrix n) = _
  have hinner : star (U : CMatrix n) *
      ((U : CMatrix n) * C * star (U : CMatrix n)) * (U : CMatrix n) = C := by
    calc
      _ = (star (U : CMatrix n) * (U : CMatrix n)) * C *
          (star (U : CMatrix n) * (U : CMatrix n)) := by noncomm_ring
      _ = C := by rw [hUs]; simp
  rw [hinner]
  change (U : CMatrix n) * entrywiseLinearMap c' C * star (U : CMatrix n) =
    (U : CMatrix n) * entrywiseLinearMap (fun i j => c' i j * c i j) B *
      star (U : CMatrix n)
  apply congrArg (fun X : CMatrix n => (U : CMatrix n) * X * star (U : CMatrix n))
  apply Matrix.ext
  intro i j
  simp [entrywiseLinearMap, C, B, mul_assoc]

/-- Symmetric real coefficients make `unitaryEntrywise` Hermitian-preserving. -/
theorem unitaryEntrywise_isHermitian {n : ℕ} (c : Fin n → Fin n → ℝ)
    (U : unitary (CMatrix n)) (hc : ∀ i j, c i j = c j i)
    {A : CMatrix n} (hA : A.IsHermitian) : (unitaryEntrywise c U A).IsHermitian := by
  let B : CMatrix n := star (U : CMatrix n) * A * U
  have hB : B.IsHermitian := by
    change (star (U : CMatrix n) * A * (U : CMatrix n)).IsHermitian
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.isHermitian_conjTranspose_mul_mul (U : CMatrix n) hA
  have hC : (entrywiseLinearMap c B).IsHermitian := by
    apply Matrix.ext
    intro i j
    have hentry : (starRingEnd ℂ) (B j i) = B i j := by
      have h := congr_fun (congr_fun hB.eq i) j
      simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using h
    simp only [Matrix.conjTranspose_apply, entrywiseLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, star_mul, RCLike.star_def, Complex.conj_ofReal]
    rw [hentry, hc j i]
    ring
  change (U : CMatrix n) * entrywiseLinearMap c B * star (U : CMatrix n) |>.IsHermitian
  simpa only [Matrix.star_eq_conjTranspose] using
    Matrix.isHermitian_mul_mul_conjTranspose (U : CMatrix n) hC

/-- Evaluate `spectralOmega` in any valid unitary diagonalization, not only the
canonical eigenbasis. -/
theorem spectralOmega_eq_of_diagonalization {n : ℕ} (κ : ℝ → ℝ) {σ : CMatrix n}
    (hσ : σ.PosDef) (V : unitary (CMatrix n)) (d : Fin n → ℝ)
    (hV : star (V : CMatrix n) * σ * V = Matrix.diagonal (fun i => (d i : ℂ))) :
    spectralOmega κ σ hσ = unitaryEntrywise
      (fun i j => κ (d i / d j) / d j) V := by
  apply LinearMap.ext
  intro A
  apply unitaryEntrywise_eq_of_diagonalization (σ := σ)
    (fun x y => κ (x / y) / y) hσ.isHermitian.eigenvectorUnitary V
    hσ.isHermitian.eigenvalues d
  · have h := hσ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    convert h using 1 <;> simp [Matrix.star_eq_conjTranspose]
  · exact hV

/-- Left inverse law for the weighted metric and its spectral inverse. -/
theorem OmegaInverse_Omega {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) : OmegaInverse κ.toFun σ (Omega κ.toFun σ A) = A := by
  rw [Omega_apply_of_posDef _ hσ, OmegaInverse_apply_of_posDef _ hσ]
  change unitaryEntrywise _ hσ.isHermitian.eigenvectorUnitary
    (unitaryEntrywise _ hσ.isHermitian.eigenvectorUnitary A) = A
  rw [unitaryEntrywise_comp]
  have hc : (fun i j =>
      (κ.toFun (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j)⁻¹ *
      (κ.toFun (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j)) = (fun _ _ => (1 : ℝ)) := by
    funext i j
    apply inv_mul_cancel₀
    exact (div_pos (κ.positive (div_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)))
      (hσ.eigenvalues_pos j)).ne'
  rw [hc, unitaryEntrywise_one]

/-- Right inverse law for the weighted metric and its spectral inverse. -/
theorem Omega_OmegaInverse {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) : Omega κ.toFun σ (OmegaInverse κ.toFun σ A) = A := by
  rw [Omega_apply_of_posDef _ hσ, OmegaInverse_apply_of_posDef _ hσ]
  change unitaryEntrywise _ hσ.isHermitian.eigenvectorUnitary
    (unitaryEntrywise _ hσ.isHermitian.eigenvectorUnitary A) = A
  rw [unitaryEntrywise_comp]
  have hc : (fun i j =>
      (κ.toFun (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j) *
      (κ.toFun (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j)⁻¹) = (fun _ _ => (1 : ℝ)) := by
    funext i j
    apply mul_inv_cancel₀
    exact (div_pos (κ.positive (div_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)))
      (hσ.eigenvalues_pos j)).ne'
  rw [hc, unitaryEntrywise_one]

/-- The inversion identity for weights gives symmetry of the spectral metric
coefficients, including between repeated eigenvalues. -/
theorem chiSqCoeff_symm {n : ℕ} (κ : WeightFunction) {σ : CMatrix n}
    (hσ : σ.PosDef) (i j : Fin n) :
    κ.toFun (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j =
      κ.toFun (hσ.isHermitian.eigenvalues j / hσ.isHermitian.eigenvalues i) /
        hσ.isHermitian.eigenvalues i := by
  have hi := hσ.eigenvalues_pos i
  have hj := hσ.eigenvalues_pos j
  have h := κ.inversion (x := hσ.isHermitian.eigenvalues i /
    hσ.isHermitian.eigenvalues j) (div_pos hi hj)
  calc
    κ.toFun (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j =
      ((hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
        κ.toFun (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j)) /
          hσ.isHermitian.eigenvalues i := by field_simp
    _ = κ.toFun (hσ.isHermitian.eigenvalues i /
        hσ.isHermitian.eigenvalues j)⁻¹ / hσ.isHermitian.eigenvalues i := by rw [h]
    _ = _ := by rw [inv_div]

/-- `Omega` preserves Hermitian matrices, from `WeightFunction.inversion`. -/
theorem Omega_isHermitian {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) (hA : A.IsHermitian) : (Omega κ.toFun σ A).IsHermitian := by
  rw [Omega_apply_of_posDef _ hσ]
  exact unitaryEntrywise_isHermitian _ _ (chiSqCoeff_symm κ hσ) hA

/-- The inverse weighted metric also preserves Hermitian matrices. -/
theorem OmegaInverse_isHermitian {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) (hA : A.IsHermitian) : (OmegaInverse κ.toFun σ A).IsHermitian := by
  rw [OmegaInverse_apply_of_posDef _ hσ]
  apply unitaryEntrywise_isHermitian _ _ _ hA
  intro i j
  rw [chiSqCoeff_symm κ hσ i j]

/-- The metric sends the reference state to the identity. -/
theorem Omega_apply_sigma {n : ℕ} (κ : WeightFunction) {σ : CMatrix n}
    (hσ : σ.PosDef) : Omega κ.toFun σ σ = 1 := by
  have hU : star (hσ.isHermitian.eigenvectorUnitary : CMatrix n) * σ *
      hσ.isHermitian.eigenvectorUnitary =
        Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) := by
    have h := hσ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    convert h using 1 <;> simp [Matrix.star_eq_conjTranspose]
  have hUU : (hσ.isHermitian.eigenvectorUnitary : CMatrix n) *
      star (hσ.isHermitian.eigenvectorUnitary : CMatrix n) = 1 :=
    Unitary.coe_mul_star_self hσ.isHermitian.eigenvectorUnitary
  rw [Omega_apply_of_posDef _ hσ]
  change (hσ.isHermitian.eigenvectorUnitary : CMatrix n) *
    entrywiseLinearMap _ (star (hσ.isHermitian.eigenvectorUnitary : CMatrix n) * σ *
      (hσ.isHermitian.eigenvectorUnitary : CMatrix n)) *
        star (hσ.isHermitian.eigenvectorUnitary : CMatrix n) = 1
  rw [hU]
  have he : entrywiseLinearMap
      (fun i j => κ.toFun (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j)
      (Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))) = 1 := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [entrywiseLinearMap, Matrix.diagonal, κ.normalized, (hσ.eigenvalues_pos i).ne']
    · simp [entrywiseLinearMap, Matrix.diagonal, hij]
  rw [he, Matrix.mul_one, hUU]

/-- `Gamma` preserves Hermitian matrices. -/
theorem Gamma_isHermitian {n : ℕ} {σ A : CMatrix n} (hA : A.IsHermitian) :
    (Gamma σ A).IsHermitian := by
  have hS : (CFC.sqrt σ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  change (CFC.sqrt σ * A * CFC.sqrt σ).IsHermitian
  simpa only [hS.eq] using Matrix.isHermitian_mul_mul_conjTranspose (CFC.sqrt σ) hA

/-- On positive semidefinite `σ`, `Gamma` sends the identity to `σ`. -/
theorem Gamma_apply_one {n : ℕ} {σ : CMatrix n} (hσ : σ.PosSemidef) :
    Gamma σ 1 = σ := by
  change CFC.sqrt σ * 1 * CFC.sqrt σ = σ
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]

/-- Tensor product of diagonal matrices in the flattened product basis. -/
theorem tensorMatrix_diagonal {m n : ℕ} (d : Fin m → ℂ) (e : Fin n → ℂ) :
    tensorMatrix (Matrix.diagonal d) (Matrix.diagonal e) =
      Matrix.diagonal (fun k => d ((tensorFinEquiv m n) k).1 *
        e ((tensorFinEquiv m n) k).2) := by
  apply Matrix.ext
  intro i j
  by_cases hi : ((tensorFinEquiv m n) i).1 = ((tensorFinEquiv m n) j).1
  · by_cases hj : ((tensorFinEquiv m n) i).2 = ((tensorFinEquiv m n) j).2
    · have hij : i = j := (tensorFinEquiv m n).injective (Prod.ext hi hj)
      subst j
      simp [Matrix.diagonal]
    · have hij : i ≠ j := by
        intro h
        exact hj (congrArg (fun k => ((tensorFinEquiv m n) k).2) h)
      simp [tensorMatrix, Matrix.diagonal, hi, hj, hij]
  · have hij : i ≠ j := by
      intro h
      exact hi (congrArg (fun k => ((tensorFinEquiv m n) k).1) h)
    simp [tensorMatrix, Matrix.diagonal, hi, hij]

/-- The flattened tensor product of two unitary matrices is unitary. -/
noncomputable def tensorUnitary {m n : ℕ} (U : unitary (CMatrix m))
    (V : unitary (CMatrix n)) : unitary (CMatrix (m * n)) where
  val := tensorMatrix U V
  property := by
    have hUs : star (U : CMatrix m) * (U : CMatrix m) = 1 :=
      Unitary.coe_star_mul_self U
    have hUU : (U : CMatrix m) * star (U : CMatrix m) = 1 :=
      Unitary.coe_mul_star_self U
    have hVs : star (V : CMatrix n) * (V : CMatrix n) = 1 :=
      Unitary.coe_star_mul_self V
    have hVV : (V : CMatrix n) * star (V : CMatrix n) = 1 :=
      Unitary.coe_mul_star_self V
    rw [Unitary.mem_iff]
    have hUs' : (U : CMatrix m)ᴴ * (U : CMatrix m) = 1 := hUs
    have hUU' : (U : CMatrix m) * (U : CMatrix m)ᴴ = 1 := hUU
    have hVs' : (V : CMatrix n)ᴴ * (V : CMatrix n) = 1 := hVs
    have hVV' : (V : CMatrix n) * (V : CMatrix n)ᴴ = 1 := hVV
    constructor
    · rw [Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose, tensorMatrix_mul,
        hUs', hVs', tensorMatrix_one]
    · rw [Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose, tensorMatrix_mul,
        hUU', hVV', tensorMatrix_one]

@[simp] theorem tensorUnitary_coe {m n : ℕ} (U : unitary (CMatrix m))
    (V : unitary (CMatrix n)) :
    (tensorUnitary U V : CMatrix (m * n)) = tensorMatrix U V := rfl

@[simp] theorem tensorUnitary_star {m n : ℕ} (U : unitary (CMatrix m))
    (V : unitary (CMatrix n)) :
    star (tensorUnitary U V : CMatrix (m * n)) =
      tensorMatrix (star (U : CMatrix m)) (star (V : CMatrix n)) := by
  change (tensorMatrix (U : CMatrix m) (V : CMatrix n))ᴴ = _
  rw [tensorMatrix_conjTranspose]
  rfl

/-- The tensor of local spectral unitaries diagonalizes a tensor state. -/
theorem tensorMatrix_diagonalization {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : σ.PosDef) (hτ : τ.PosDef) :
    star (tensorUnitary hσ.isHermitian.eigenvectorUnitary
      hτ.isHermitian.eigenvectorUnitary : CMatrix (m * n)) * tensorMatrix σ τ *
        (tensorUnitary hσ.isHermitian.eigenvectorUnitary
          hτ.isHermitian.eigenvectorUnitary : CMatrix (m * n)) =
      Matrix.diagonal (fun k =>
        (hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 : ℂ) *
          (hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2 : ℂ)) := by
  have hσdiag : star (hσ.isHermitian.eigenvectorUnitary : CMatrix m) * σ *
      (hσ.isHermitian.eigenvectorUnitary : CMatrix m) =
        Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) := by
    have h := hσ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    convert h using 1 <;> simp [Matrix.star_eq_conjTranspose]
  have hτdiag : star (hτ.isHermitian.eigenvectorUnitary : CMatrix n) * τ *
      (hτ.isHermitian.eigenvectorUnitary : CMatrix n) =
        Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    convert h using 1 <;> simp [Matrix.star_eq_conjTranspose]
  rw [tensorUnitary_star, tensorUnitary_coe, tensorMatrix_mul, tensorMatrix_mul,
    hσdiag, hτdiag]
  exact tensorMatrix_diagonal _ _

/-- First partial-product law for `Omega`. -/
theorem Omega_tensor_left {m n : ℕ} (κ : ℝ → ℝ) {σ : CMatrix m} {τ : CMatrix n}
    (hσ : σ.PosDef) (hτ : τ.PosDef) (A : CMatrix m) :
    Omega κ (tensorMatrix σ τ) (tensorMatrix A τ) =
      tensorMatrix (Omega κ σ A) 1 := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let V := hτ.isHermitian.eigenvectorUnitary
  let W := tensorUnitary U V
  let d : Fin (m * n) → ℝ := fun k =>
    hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 *
      hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2
  let cσ : Fin m → Fin m → ℝ := fun i j =>
    κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
      hσ.isHermitian.eigenvalues j
  let cT : Fin (m * n) → Fin (m * n) → ℝ := fun k l => κ (d k / d l) / d l
  let B : CMatrix m := star (U : CMatrix m) * A * U
  have hστ := tensorMatrix_posDef hσ hτ
  have hWdiag : star (W : CMatrix (m * n)) * tensorMatrix σ τ * W =
      Matrix.diagonal (fun k => (d k : ℂ)) := by
    simpa only [W, U, V, d, Complex.ofReal_mul] using tensorMatrix_diagonalization hσ hτ
  have hVdiag : star (V : CMatrix n) * τ * V =
      Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) := by
    change star (hτ.isHermitian.eigenvectorUnitary : CMatrix n) * τ *
      (hτ.isHermitian.eigenvectorUnitary : CMatrix n) = _
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    convert h using 1 <;> simp [Matrix.star_eq_conjTranspose]
  have hentries : entrywiseLinearMap cT
      (tensorMatrix B (Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)))) =
        tensorMatrix (entrywiseLinearMap cσ B) 1 := by
    apply Matrix.ext
    intro k l
    by_cases hq : ((tensorFinEquiv m n) k).2 = ((tensorFinEquiv m n) l).2
    · have hμ := hτ.eigenvalues_pos ((tensorFinEquiv m n) k).2
      have hlam := hσ.eigenvalues_pos ((tensorFinEquiv m n) l).1
      have hratio : hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 *
            hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2 /
          (hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) l).1 *
            hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2) =
          hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 /
            hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) l).1 := by
        field_simp [hlam.ne', hμ.ne']
      have hc : cT k l * hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2 =
          cσ ((tensorFinEquiv m n) k).1 ((tensorFinEquiv m n) l).1 := by
        dsimp [cT, cσ, d]
        rw [← hq, hratio]
        field_simp [hlam.ne', hμ.ne']
      simp only [entrywiseLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        tensorMatrix_apply, Matrix.diagonal_apply, Matrix.one_apply, ite_eq_left hq]
      change (cT k l : ℂ) *
        (B ((tensorFinEquiv m n) k).1 ((tensorFinEquiv m n) l).1 *
          (hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2 : ℂ)) =
        ((cσ ((tensorFinEquiv m n) k).1 ((tensorFinEquiv m n) l).1 : ℂ) *
          B ((tensorFinEquiv m n) k).1 ((tensorFinEquiv m n) l).1) * 1
      rw [mul_one]
      calc
        _ = ((cT k l * hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2 : ℝ) : ℂ) *
            B ((tensorFinEquiv m n) k).1 ((tensorFinEquiv m n) l).1 := by
          push_cast
          ring
        _ = _ := by rw [hc]
    · simp [entrywiseLinearMap, Matrix.diagonal, hq]
  rw [Omega_apply_of_posDef _ hστ, spectralOmega_eq_of_diagonalization κ hστ W d hWdiag]
  change (W : CMatrix (m * n)) * entrywiseLinearMap cT
    (star (W : CMatrix (m * n)) * tensorMatrix A τ * W) * star (W : CMatrix (m * n)) = _
  have hinput : star (W : CMatrix (m * n)) * tensorMatrix A τ * W =
      tensorMatrix B (Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ))) := by
    have hVdiag' : (V : CMatrix n)ᴴ * τ * V =
        Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) := hVdiag
    dsimp [W]
    rw [Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose,
      tensorMatrix_mul, tensorMatrix_mul, hVdiag']
    rfl
  rw [hinput, hentries]
  have hout : Omega κ σ A = (U : CMatrix m) * entrywiseLinearMap cσ B *
      star (U : CMatrix m) := by
    rw [Omega_apply_of_posDef _ hσ]
    rfl
  have hVV : (V : CMatrix n) * star (V : CMatrix n) = 1 := Unitary.coe_mul_star_self V
  have hVV' : (V : CMatrix n) * (V : CMatrix n)ᴴ = 1 := hVV
  rw [hout]
  dsimp [W]
  rw [Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose,
    tensorMatrix_mul, tensorMatrix_mul, Matrix.mul_one, hVV']
  simp only [← Matrix.star_eq_conjTranspose]

/-- Second partial-product law for `Omega`. -/
theorem Omega_tensor_right {m n : ℕ} (κ : ℝ → ℝ) {σ : CMatrix m} {τ : CMatrix n}
    (hσ : σ.PosDef) (hτ : τ.PosDef) (B : CMatrix n) :
    Omega κ (tensorMatrix σ τ) (tensorMatrix σ B) =
      tensorMatrix 1 (Omega κ τ B) := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let V := hτ.isHermitian.eigenvectorUnitary
  let W := tensorUnitary U V
  let d : Fin (m * n) → ℝ := fun k =>
    hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 *
      hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2
  let cτ : Fin n → Fin n → ℝ := fun i j =>
    κ (hτ.isHermitian.eigenvalues i / hτ.isHermitian.eigenvalues j) /
      hτ.isHermitian.eigenvalues j
  let cT : Fin (m * n) → Fin (m * n) → ℝ := fun k l => κ (d k / d l) / d l
  let C : CMatrix n := star (V : CMatrix n) * B * V
  have hστ := tensorMatrix_posDef hσ hτ
  have hWdiag : star (W : CMatrix (m * n)) * tensorMatrix σ τ * W =
      Matrix.diagonal (fun k => (d k : ℂ)) := by
    simpa only [W, U, V, d, Complex.ofReal_mul] using tensorMatrix_diagonalization hσ hτ
  have hUdiag : star (U : CMatrix m) * σ * U =
      Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) := by
    change star (hσ.isHermitian.eigenvectorUnitary : CMatrix m) * σ *
      (hσ.isHermitian.eigenvectorUnitary : CMatrix m) = _
    have h := hσ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    convert h using 1 <;> simp [Matrix.star_eq_conjTranspose]
  have hentries : entrywiseLinearMap cT
      (tensorMatrix (Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))) C) =
        tensorMatrix 1 (entrywiseLinearMap cτ C) := by
    apply Matrix.ext
    intro k l
    by_cases hp : ((tensorFinEquiv m n) k).1 = ((tensorFinEquiv m n) l).1
    · have hlam := hσ.eigenvalues_pos ((tensorFinEquiv m n) k).1
      have hμ := hτ.eigenvalues_pos ((tensorFinEquiv m n) l).2
      have hratio : hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 *
            hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2 /
          (hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 *
            hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) l).2) =
          hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).2 /
            hτ.isHermitian.eigenvalues ((tensorFinEquiv m n) l).2 := by
        field_simp [hlam.ne', hμ.ne']
      have hc : cT k l * hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 =
          cτ ((tensorFinEquiv m n) k).2 ((tensorFinEquiv m n) l).2 := by
        dsimp [cT, cτ, d]
        rw [← hp, hratio]
        field_simp [hlam.ne', hμ.ne']
      simp only [entrywiseLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        tensorMatrix_apply, Matrix.diagonal_apply, Matrix.one_apply, ite_eq_left hp]
      change (cT k l : ℂ) *
        ((hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 : ℂ) *
          C ((tensorFinEquiv m n) k).2 ((tensorFinEquiv m n) l).2) =
        1 * ((cτ ((tensorFinEquiv m n) k).2 ((tensorFinEquiv m n) l).2 : ℂ) *
          C ((tensorFinEquiv m n) k).2 ((tensorFinEquiv m n) l).2)
      rw [one_mul]
      calc
        _ = ((cT k l * hσ.isHermitian.eigenvalues ((tensorFinEquiv m n) k).1 : ℝ) : ℂ) *
            C ((tensorFinEquiv m n) k).2 ((tensorFinEquiv m n) l).2 := by
          push_cast
          ring
        _ = _ := by rw [hc]
    · simp [entrywiseLinearMap, Matrix.diagonal, hp]
  rw [Omega_apply_of_posDef _ hστ, spectralOmega_eq_of_diagonalization κ hστ W d hWdiag]
  change (W : CMatrix (m * n)) * entrywiseLinearMap cT
    (star (W : CMatrix (m * n)) * tensorMatrix σ B * W) * star (W : CMatrix (m * n)) = _
  have hinput : star (W : CMatrix (m * n)) * tensorMatrix σ B * W =
      tensorMatrix (Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))) C := by
    have hUdiag' : (U : CMatrix m)ᴴ * σ * U =
        Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) := hUdiag
    dsimp [W]
    rw [Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose,
      tensorMatrix_mul, tensorMatrix_mul, hUdiag']
    rfl
  rw [hinput, hentries]
  have hout : Omega κ τ B = (V : CMatrix n) * entrywiseLinearMap cτ C *
      star (V : CMatrix n) := by
    rw [Omega_apply_of_posDef _ hτ]
    rfl
  have hUU : (U : CMatrix m) * star (U : CMatrix m) = 1 := Unitary.coe_mul_star_self U
  have hUU' : (U : CMatrix m) * (U : CMatrix m)ᴴ = 1 := hUU
  rw [hout]
  dsimp [W]
  rw [Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose,
    tensorMatrix_mul, tensorMatrix_mul, Matrix.mul_one, hUU']
  simp only [← Matrix.star_eq_conjTranspose]

/-- The positive square root in the canonical spectral basis, identified by
uniqueness rather than by equating real and nonnegative-real CFC definitions. -/
theorem cfcSqrt_eq_spectral {n : ℕ} {σ : CMatrix n} (hσ : σ.PosDef) :
    CFC.sqrt σ = (hσ.isHermitian.eigenvectorUnitary : CMatrix n) *
      Matrix.diagonal (fun i => (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ)) *
        star (hσ.isHermitian.eigenvectorUnitary : CMatrix n) := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal (fun i => (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ))
  have hD : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)
  have hS : ((U : CMatrix n) * D * star (U : CMatrix n)).PosSemidef := by
    simpa only [Matrix.star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same (U : CMatrix n)
  apply (CFC.sqrt_eq_iff σ ((U : CMatrix n) * D * star (U : CMatrix n))
    hσ.posSemidef.nonneg hS.nonneg).mpr
  have hUs : star (U : CMatrix n) * (U : CMatrix n) = 1 := Unitary.coe_star_mul_self U
  have hDsq : D * D = Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ) *
      (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_pos i).le]
  calc
    ((U : CMatrix n) * D * star (U : CMatrix n)) *
        ((U : CMatrix n) * D * star (U : CMatrix n)) =
      (U : CMatrix n) * (D * D) * star (U : CMatrix n) := by
        calc
          _ = (U : CMatrix n) * D * (star (U : CMatrix n) * (U : CMatrix n)) * D *
              star (U : CMatrix n) := by noncomm_ring
          _ = _ := by rw [hUs]; simp; simp only [← Matrix.mul_assoc]
    _ = (U : CMatrix n) * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) *
        star (U : CMatrix n) := by rw [hDsq]
    _ = σ := by
      change (hσ.isHermitian.eigenvectorUnitary : CMatrix n) *
        Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) *
          star (hσ.isHermitian.eigenvectorUnitary : CMatrix n) = σ
      have h := hσ.isHermitian.spectral_theorem.symm
      convert h using 1
      simp [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.mul_assoc]

/-- Matrix inverse of the positive square root in the canonical spectral basis. -/
theorem cfcInvSqrt_eq_spectral {n : ℕ} {σ : CMatrix n} (hσ : σ.PosDef) :
    (CFC.sqrt σ)⁻¹ = (hσ.isHermitian.eigenvectorUnitary : CMatrix n) *
      Matrix.diagonal (fun i => (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ)⁻¹) *
        star (hσ.isHermitian.eigenvectorUnitary : CMatrix n) := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal (fun i => (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ))
  have hUs : star (U : CMatrix n) * (U : CMatrix n) = 1 := Unitary.coe_star_mul_self U
  have hUU : (U : CMatrix n) * star (U : CMatrix n) = 1 := Unitary.coe_mul_star_self U
  have hinvU : (U : CMatrix n)⁻¹ = star (U : CMatrix n) := Matrix.inv_eq_right_inv hUU
  have hinvStar : (star (U : CMatrix n))⁻¹ = (U : CMatrix n) := Matrix.inv_eq_right_inv hUs
  have hDinv : D⁻¹ = Matrix.diagonal
      (fun i => (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    change (Matrix.diagonal (fun i => (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ))) *
      Matrix.diagonal (fun i => (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal, (Real.sqrt_pos.mpr (hσ.eigenvalues_pos i)).ne']
    · simp [Matrix.diagonal, hij]
  rw [cfcSqrt_eq_spectral hσ]
  change ((U : CMatrix n) * D * star (U : CMatrix n))⁻¹ = _
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvStar, hinvU, hDinv]
  rw [Matrix.mul_assoc]

/-- Exact scalar form of the half-weight spectral coefficients. -/
theorem kappaHalf_spectral_coeff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kappaHalf (x / y) / y =
      (x ^ (1 / 2 : ℝ))⁻¹ * (y ^ (1 / 2 : ℝ))⁻¹ := by
  have hxp : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hyp : y ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hyy : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
    rw [← Real.rpow_add hy]
    norm_num
  rw [kappaHalf, Real.div_rpow hx.le hy.le, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  field_simp [hxp, hyp, hy.ne']
  nlinarith [hyy]

/-- For `kappaHalf`, `Omega` is inverse-square-root conjugation. -/
theorem Omega_kappaHalf {n : ℕ} {σ A : CMatrix n} (hσ : σ.PosDef) :
    Omega kappaHalf σ A = (CFC.sqrt σ)⁻¹ * A * (CFC.sqrt σ)⁻¹ := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal (fun i => (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ)⁻¹)
  let B : CMatrix n := star (U : CMatrix n) * A * U
  rw [Omega_apply_of_posDef _ hσ, cfcInvSqrt_eq_spectral hσ]
  change (U : CMatrix n) * entrywiseLinearMap _ B * star (U : CMatrix n) =
    ((U : CMatrix n) * D * star (U : CMatrix n)) * A *
      ((U : CMatrix n) * D * star (U : CMatrix n))
  calc
    (U : CMatrix n) * entrywiseLinearMap _ B * star (U : CMatrix n) =
        (U : CMatrix n) * (D * B * D) * star (U : CMatrix n) := by
      apply congrArg (fun X : CMatrix n => (U : CMatrix n) * X * star (U : CMatrix n))
      apply Matrix.ext
      intro i j
      simp only [D, entrywiseLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
      have h := kappaHalf_spectral_coeff (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      change (kappaHalf (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
        hσ.isHermitian.eigenvalues j : ℝ) * B i j = _
      rw [h]
      push_cast
      ring
    _ = _ := by simp only [B, Matrix.mul_assoc]

/-- Square roots preserve the flattened tensor product on positive-definite
states, again by uniqueness of the positive square root. -/
theorem cfcSqrt_tensor {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : σ.PosDef) (hτ : τ.PosDef) :
    CFC.sqrt (tensorMatrix σ τ) = tensorMatrix (CFC.sqrt σ) (CFC.sqrt τ) := by
  have hστ := tensorMatrix_posDef hσ hτ
  have hS : (tensorMatrix (CFC.sqrt σ) (CFC.sqrt τ)).PosSemidef :=
    tensorMatrix_posSemidef
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ))
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ))
  apply (CFC.sqrt_eq_iff (tensorMatrix σ τ) _ hστ.posSemidef.nonneg hS.nonneg).mpr
  rw [tensorMatrix_mul, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self τ hτ.posSemidef.nonneg]

/-- Full tensor law for the half-weight metric. -/
theorem Omega_kappaHalf_tensor {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : σ.PosDef) (hτ : τ.PosDef) (A : CMatrix m) (B : CMatrix n) :
    Omega kappaHalf (tensorMatrix σ τ) (tensorMatrix A B) =
      tensorMatrix (Omega kappaHalf σ A) (Omega kappaHalf τ B) := by
  rw [Omega_kappaHalf (tensorMatrix_posDef hσ hτ), Omega_kappaHalf hσ,
    Omega_kappaHalf hτ, cfcSqrt_tensor hσ hτ, tensorMatrix_inv,
    tensorMatrix_mul, tensorMatrix_mul]

/-- The original state-based coefficient for every weight and rectangular
channel. No upper bound is built into this definition. -/
noncomputable def chiSqStateSDPI {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) (σ : CMatrix n) : ℝ :=
  sSup {r : ℝ | ∃ ρ : CMatrix n,
    IsDensity ρ ∧ ρ ≠ σ ∧
    r = chiSqForm κ.toFun (E.apply σ) (E.apply (ρ - σ)) /
      chiSqForm κ.toFun σ (ρ - σ)}

/-- The Hermitian traceless Rayleigh coefficient associated to
`chiSqStateSDPI`, with the same arbitrary rectangular channel. -/
noncomputable def chiSqRayleighSDPI {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) (σ : CMatrix n) : ℝ :=
  sSup {r : ℝ | ∃ A : CMatrix n,
    A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
    r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A}

end

end Tensorization
