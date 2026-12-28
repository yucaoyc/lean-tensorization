module

public import Tensorization.Probability.WishartLaw.SpectralOrbitChart
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius Polynomial Topology Pointwise
open Tensorization Tensorization.HaarGaussian

noncomputable section

/-- Complex coordinates on the real off-diagonal Euclidean space.  Each upper
matrix entry is identified with its real and imaginary coordinate pair. -/
noncomputable def canonicalOffdiagComplexCoords (d : ℕ) :
    OffDiagonalCoords d ≃ₗᵢ[ℝ] EuclideanSpace ℂ (UpperPair d) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.sigmaEquivProd (UpperPair d) (Fin 2)).symm).trans
    ((LinearIsometryEquiv.piLpCurry ℝ 2 (fun _ : UpperPair d => fun _ : Fin 2 => ℝ)).trans
      (LinearIsometryEquiv.piLpCongrRight 2 fun _ : UpperPair d =>
        Complex.orthonormalBasisOneI.repr.symm))

@[simp] theorem canonicalOffdiagComplexCoords_apply {d : ℕ}
    (A : OffDiagonalCoords d) (ij : UpperPair d) :
    canonicalOffdiagComplexCoords d A ij =
      (A (ij, 0) : ℂ) + (A (ij, 1) : ℂ) * Complex.I := by
  change Complex.orthonormalBasisOneI.repr.symm
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun _ : UpperPair d => fun _ : Fin 2 => ℝ)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.sigmaEquivProd (UpperPair d) (Fin 2)).symm A) ij) = _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  rfl

@[simp] theorem canonicalOffdiagComplexCoords_symm_apply {d : ℕ}
    (z : EuclideanSpace ℂ (UpperPair d)) (ij : UpperPair d) (b : Fin 2) :
    (canonicalOffdiagComplexCoords d).symm z (ij, b) =
      if b = 0 then (z ij).re else (z ij).im := by
  have h := congrArg (fun y : EuclideanSpace ℂ (UpperPair d) => y ij)
    ((canonicalOffdiagComplexCoords d).apply_symm_apply z)
  rw [canonicalOffdiagComplexCoords_apply] at h
  fin_cases b
  · have hr := congrArg Complex.re h
    simpa using hr
  · have hi := congrArg Complex.im h
    simpa using hi

/-- The circle multiplier of the `(i,j)` upper off-diagonal entry under
conjugation by the inverse of a diagonal phase matrix. -/
def canonicalPhaseRatio {d : ℕ} (s : DiagonalPhase d) (ij : UpperPair d) : Circle :=
  (s ij.1.1)⁻¹ * s ij.1.2

/-- Diagonal-phase conjugation, transported to complex off-diagonal coordinates. -/
noncomputable def canonicalComplexPhaseRotation {d : ℕ} (s : DiagonalPhase d) :
    EuclideanSpace ℂ (UpperPair d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (UpperPair d) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun ij : UpperPair d =>
    rotation (canonicalPhaseRatio s ij)

/-- Diagonal-phase conjugation as a real linear isometry of off-diagonal
coordinates. -/
noncomputable def canonicalPhaseConjugation {d : ℕ} (s : DiagonalPhase d) :
    OffDiagonalCoords d ≃ₗᵢ[ℝ] OffDiagonalCoords d :=
  (canonicalOffdiagComplexCoords d).trans
    ((canonicalComplexPhaseRotation s).trans (canonicalOffdiagComplexCoords d).symm)

@[simp] theorem canonicalOffdiagComplexCoords_phaseConjugation {d : ℕ}
    (s : DiagonalPhase d) (A : OffDiagonalCoords d) (ij : UpperPair d) :
    canonicalOffdiagComplexCoords d (canonicalPhaseConjugation s A) ij =
      canonicalPhaseRatio s ij * canonicalOffdiagComplexCoords d A ij := by
  simp [canonicalPhaseConjugation, canonicalComplexPhaseRotation,
    LinearIsometryEquiv.piLpCongrRight_apply]

/-- The same conjugation written directly on the plain function space.  This
form makes its determinant a product of the determinants of complex rotations. -/
def canonicalRawPhaseRotation {d : ℕ} (s : DiagonalPhase d) :
    (UpperPair d → ℂ) →ₗ[ℝ] (UpperPair d → ℂ) :=
  LinearMap.pi fun ij =>
    (rotation (canonicalPhaseRatio s ij)).toLinearEquiv.toLinearMap.comp
      (LinearMap.proj ij)

/-- The raw and Euclidean forms of the phase rotation agree. -/
theorem canonicalComplexPhaseRotation_eq_raw {d : ℕ} (s : DiagonalPhase d) :
    (canonicalComplexPhaseRotation s).toLinearEquiv.toLinearMap =
      let e := WithLp.linearEquiv 2 ℝ (UpperPair d → ℂ)
      e.symm.toLinearMap.comp ((canonicalRawPhaseRotation s).comp e.toLinearMap) := by
  apply LinearMap.ext
  intro z
  apply WithLp.ofLp_injective 2
  funext ij
  change rotation (canonicalPhaseRatio s ij) (z ij) = _
  rfl

@[simp] theorem det_canonicalRawPhaseRotation {d : ℕ} (s : DiagonalPhase d) :
    LinearMap.det (canonicalRawPhaseRotation s) = 1 := by
  rw [canonicalRawPhaseRotation, LinearMap.det_pi]
  apply Finset.prod_eq_one
  intro ij _
  exact det_rotation (canonicalPhaseRatio s ij)

@[simp] theorem det_canonicalComplexPhaseRotation {d : ℕ} (s : DiagonalPhase d) :
    LinearMap.det (canonicalComplexPhaseRotation s).toLinearEquiv.toLinearMap = 1 := by
  rw [canonicalComplexPhaseRotation_eq_raw]
  let e := WithLp.linearEquiv 2 ℝ (UpperPair d → ℂ)
  exact (LinearMap.det_conj (canonicalRawPhaseRotation s) e.symm).trans
    (det_canonicalRawPhaseRotation s)

/-- Diagonal-phase conjugation has determinant one on off-diagonal tangent
coordinates. -/
@[simp] theorem det_canonicalPhaseConjugation {d : ℕ} (s : DiagonalPhase d) :
    LinearMap.det (canonicalPhaseConjugation s).toLinearEquiv.toLinearMap = 1 := by
  let e := (canonicalOffdiagComplexCoords d).toLinearEquiv
  have hmap : (canonicalPhaseConjugation s).toLinearEquiv.toLinearMap =
      e.symm.toLinearMap.comp
        ((canonicalComplexPhaseRotation s).toLinearEquiv.toLinearMap.comp e.toLinearMap) := rfl
  rw [hmap]
  exact (LinearMap.det_conj (canonicalComplexPhaseRotation s).toLinearEquiv.toLinearMap
    e.symm).trans (det_canonicalComplexPhaseRotation s)

@[simp] theorem abs_det_canonicalPhaseConjugation {d : ℕ} (s : DiagonalPhase d) :
    |LinearMap.det (canonicalPhaseConjugation s).toLinearEquiv.toLinearMap| = 1 := by
  rw [det_canonicalPhaseConjugation, abs_one]

/-- The phase conjugation is exactly the off-diagonal projection of conjugation
by the inverse diagonal unitary matrix. -/
theorem offdiagProjection_phaseConjugation {d : ℕ} (s : DiagonalPhase d)
    (M : CMatrix d) :
    offdiagProjectionCLM (star (diagonalPhaseMatrix s : CMatrix d) *
      M * (diagonalPhaseMatrix s : CMatrix d)) =
        canonicalPhaseConjugation s (offdiagProjectionCLM M) := by
  apply (canonicalOffdiagComplexCoords d).injective
  apply WithLp.ofLp_injective 2
  funext ij
  rw [canonicalOffdiagComplexCoords_phaseConjugation]
  let i := ij.1.1
  let j := ij.1.2
  rw [canonicalOffdiagComplexCoords_apply]
  have hstar : star (diagonalPhaseMatrix s : CMatrix d) =
      Matrix.diagonal (fun k => star (s k : ℂ)) := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [diagonalPhaseMatrix_coe]
    · simp [diagonalPhaseMatrix_coe, h, Ne.symm h]
  have hentry : (star (diagonalPhaseMatrix s : CMatrix d) *
      M * (diagonalPhaseMatrix s : CMatrix d)) i j =
        star (s i : ℂ) * M i j * (s j : ℂ) := by
    rw [hstar, diagonalPhaseMatrix_coe, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsi : star (s i : ℂ) = (s i : ℂ)⁻¹ := by
    rw [RCLike.star_def, ← Complex.inv_eq_conj (Circle.norm_coe (s i))]
  simp only [offdiagProjectionCLM_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [Complex.re_add_im, hentry, canonicalOffdiagComplexCoords_apply]
  simp only [offdiagProjectionCLM_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [Complex.re_add_im]
  simp only [canonicalPhaseRatio, Circle.coe_mul, Circle.coe_inv]
  rw [← hsi]
  ring

/-- The continuous-linear version of diagonal-phase conjugation. -/
noncomputable def canonicalPhaseConjugationCLM {d : ℕ} (s : DiagonalPhase d) :
    OffDiagonalCoords d →L[ℝ] OffDiagonalCoords d :=
  (canonicalPhaseConjugation s).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem canonicalPhaseConjugationCLM_apply {d : ℕ} (s : DiagonalPhase d)
    (A : OffDiagonalCoords d) : canonicalPhaseConjugationCLM s A =
      canonicalPhaseConjugation s A := rfl

@[simp] theorem det_canonicalPhaseConjugationCLM {d : ℕ} (s : DiagonalPhase d) :
    (canonicalPhaseConjugationCLM s).det = 1 := det_canonicalPhaseConjugation s

/-- Real coordinates for the left-trivialized unitary tangent space: an
off-diagonal direction and real diagonal-phase angles. -/
abbrev CanonicalTangentCoords (d : ℕ) := OffDiagonalCoords d × (Fin d → ℝ)

/-- Diagonal imaginary part generated by the left-trivialized exponential
derivative.  This term contributes only to the off-diagonal-to-phase block. -/
def canonicalDexpDiagonalLinearMap {d : ℕ} (A : OffDiagonalCoords d) :
    OffDiagonalCoords d →ₗ[ℝ] (Fin d → ℝ) where
  toFun B i := (dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) i i).im
  map_add' B C := by
    funext i
    simp only [map_add, Matrix.add_apply, Complex.add_im, Pi.add_apply]
  map_smul' c B := by
    funext i
    simp [map_smul, Complex.real_smul]

noncomputable def canonicalDexpDiagonalCLM {d : ℕ} (A : OffDiagonalCoords d) :
    OffDiagonalCoords d →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (canonicalDexpDiagonalLinearMap A)

@[simp] theorem canonicalDexpDiagonalCLM_apply {d : ℕ} (A B : OffDiagonalCoords d)
    (i : Fin d) : canonicalDexpDiagonalCLM A B i =
      (dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) i i).im := rfl

/-- The section--phase derivative in left-trivialized tangent coordinates.  The
first component is the diagonal-phase conjugate of `offdiagDexpT A`; the second
is the identity on phase directions plus the diagonal exponential term. -/
def canonicalSectionPhaseJacobianLinearMap {d : ℕ} (A : OffDiagonalCoords d)
    (θ : Fin d → ℝ) : CanonicalTangentCoords d →ₗ[ℝ] CanonicalTangentCoords d where
  toFun δ :=
    (canonicalPhaseConjugationCLM (canonicalAnglePhase θ) (offdiagDexpT A δ.1),
      δ.2 + canonicalDexpDiagonalLinearMap A δ.1)
  map_add' δ ε := by
    apply Prod.ext
    · change canonicalPhaseConjugationCLM (canonicalAnglePhase θ)
        (offdiagDexpT A (δ.1 + ε.1)) = _
      simp only [map_add, Prod.fst_add]
    · change δ.2 + ε.2 + canonicalDexpDiagonalLinearMap A (δ.1 + ε.1) =
        (δ.2 + canonicalDexpDiagonalLinearMap A δ.1) +
          (ε.2 + canonicalDexpDiagonalLinearMap A ε.1)
      simp only [map_add]
      abel
  map_smul' c δ := by
    apply Prod.ext
    · change canonicalPhaseConjugationCLM (canonicalAnglePhase θ)
        (offdiagDexpT A (c • δ.1)) = _
      simp only [map_smul, RingHom.id_apply, Prod.smul_fst]
    · change c • δ.2 + canonicalDexpDiagonalLinearMap A (c • δ.1) =
        c • (δ.2 + canonicalDexpDiagonalLinearMap A δ.1)
      simp only [map_smul, smul_add]

noncomputable def canonicalSectionPhaseJacobian {d : ℕ} (A : OffDiagonalCoords d)
    (θ : Fin d → ℝ) : CanonicalTangentCoords d →L[ℝ] CanonicalTangentCoords d :=
  LinearMap.toContinuousLinearMap (canonicalSectionPhaseJacobianLinearMap A θ)

@[simp] theorem canonicalSectionPhaseJacobian_apply {d : ℕ} (A : OffDiagonalCoords d)
    (θ : Fin d → ℝ) (δ : CanonicalTangentCoords d) :
    canonicalSectionPhaseJacobian A θ δ =
      (canonicalPhaseConjugationCLM (canonicalAnglePhase θ) (offdiagDexpT A δ.1),
        δ.2 + canonicalDexpDiagonalLinearMap A δ.1) := rfl

@[simp] theorem canonicalSectionPhaseJacobian_offdiag {d : ℕ} (A : OffDiagonalCoords d)
    (θ : Fin d → ℝ) (δ : CanonicalTangentCoords d) :
    (canonicalSectionPhaseJacobian A θ δ).1 =
      canonicalPhaseConjugation (canonicalAnglePhase θ) (offdiagDexpT A δ.1) := rfl

/-- The phase block is the identity: a pure phase input is returned unchanged. -/
@[simp] theorem canonicalSectionPhaseJacobian_phase {d : ℕ} (A : OffDiagonalCoords d)
    (θ : Fin d → ℝ) (φ : Fin d → ℝ) :
    canonicalSectionPhaseJacobian A θ (0, φ) = (0, φ) := by
  apply Prod.ext
  · simp
  · simp

/-- The full left-trivialized section--phase determinant is the projected
exponential determinant.  The diagonal term is strictly lower triangular. -/
@[simp] theorem det_canonicalSectionPhaseJacobianLinearMap {d : ℕ}
    (A : OffDiagonalCoords d) (θ : Fin d → ℝ) :
    LinearMap.det (canonicalSectionPhaseJacobianLinearMap A θ) = (offdiagDexpT A).det := by
  let bA := Module.Free.chooseBasis ℝ (OffDiagonalCoords d)
  let bθ := Module.Free.chooseBasis ℝ (Fin d → ℝ)
  let b := bA.prod bθ
  let C := (canonicalPhaseConjugation (canonicalAnglePhase θ)).toLinearEquiv.toLinearMap.comp
    (offdiagDexpT A).toLinearMap
  let B := canonicalDexpDiagonalLinearMap A
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (canonicalSectionPhaseJacobianLinearMap A θ) =
      Matrix.fromBlocks (LinearMap.toMatrix bA bA C) 0
        (LinearMap.toMatrix bA bθ B) 1 := by
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        simp [b, C, LinearMap.toMatrix_apply, canonicalSectionPhaseJacobianLinearMap]
      | inr l =>
        simp [b, LinearMap.toMatrix_apply, canonicalSectionPhaseJacobianLinearMap]
    | inr j =>
      cases v with
      | inl k =>
        simp [b, B, LinearMap.toMatrix_apply, canonicalSectionPhaseJacobianLinearMap]
      | inr l =>
        simp [b, LinearMap.toMatrix_apply, canonicalSectionPhaseJacobianLinearMap,
          Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix bA,
    Matrix.det_one, mul_one]
  exact (LinearMap.det_comp _ _).trans (by
    rw [det_canonicalPhaseConjugation, one_mul])

@[simp] theorem det_canonicalSectionPhaseJacobian {d : ℕ} (A : OffDiagonalCoords d)
    (θ : Fin d → ℝ) : (canonicalSectionPhaseJacobian A θ).det = (offdiagDexpT A).det :=
  det_canonicalSectionPhaseJacobianLinearMap A θ

@[simp] theorem abs_det_canonicalSectionPhaseJacobian {d : ℕ} (A : OffDiagonalCoords d)
    (θ : Fin d → ℝ) : |(canonicalSectionPhaseJacobian A θ).det| =
      |(offdiagDexpT A).det| := by rw [det_canonicalSectionPhaseJacobian]

/-- Left trivialization of an ambient matrix tangent vector at a unitary point. -/
def canonicalLeftTrivialization {d : ℕ} (U : MatrixUnitary d) (M : CMatrix d) : CMatrix d :=
  star (U : CMatrix d) * M

/-- Left multiplication has identity left-trivialized derivative. -/
@[simp] theorem canonicalLeftTrivialization_mul_left {d : ℕ} (V U : MatrixUnitary d)
    (M : CMatrix d) :
    canonicalLeftTrivialization (V * U) ((V : CMatrix d) * M) =
      canonicalLeftTrivialization U M := by
  simp only [canonicalLeftTrivialization, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (V : CMatrix d)) (V : CMatrix d) M,
    Unitary.coe_star_mul_self, Matrix.one_mul]

/-- The ordinary ambient derivative of left multiplication by a fixed unitary. -/
noncomputable def canonicalLeftMulCLM {d : ℕ} (V : MatrixUnitary d) :
    CMatrix d →L[ℝ] CMatrix d :=
  (ContinuousLinearMap.mul ℝ (CMatrix d)) (V : CMatrix d)

@[simp] theorem canonicalLeftMulCLM_apply {d : ℕ} (V : MatrixUnitary d) (M : CMatrix d) :
    canonicalLeftMulCLM V M = (V : CMatrix d) * M := rfl

theorem hasFDerivAt_canonicalLeftMul {d : ℕ} (V : MatrixUnitary d) (M : CMatrix d) :
    HasFDerivAt (fun N : CMatrix d => (V : CMatrix d) * N) (canonicalLeftMulCLM V) M :=
  (canonicalLeftMulCLM V).hasFDerivAt

@[simp] theorem canonicalLeftTrivialization_leftMulCLM {d : ℕ} (V U : MatrixUnitary d)
    (M : CMatrix d) :
    canonicalLeftTrivialization (V * U) (canonicalLeftMulCLM V M) =
      canonicalLeftTrivialization U M := canonicalLeftTrivialization_mul_left V U M

/-- The tangent part of the ambient section--phase derivative, before left
trivialization. -/
theorem canonicalAmbientDerivAt_tangent {d : ℕ} (A δA : OffDiagonalCoords d)
    (θ φ : Fin d → ℝ) :
    canonicalAmbientDerivAtLinearMap (A, θ, (0 : HermitianCoords d))
        (δA, φ, (0 : HermitianCoords d)) =
      NormedSpace.exp (offdiagInputCLM A) *
        (dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM δA) * canonicalAngleMatrix θ +
          canonicalAngleMatrix θ * canonicalAngleDerivCLM φ) := by
  have hK0 : matrixOfHermitianCoords (0 : HermitianCoords d) = 0 :=
    map_zero canonicalHermitianCLM
  change canonicalSectionDerivCLM A δA * canonicalAngleMatrix θ *
      canonicalHermitianFactor 0 +
    NormedSpace.exp (offdiagInputCLM A) * canonicalAngleDerivAtCLM θ φ *
      canonicalHermitianFactor 0 +
    NormedSpace.exp (offdiagInputCLM A) * canonicalAngleMatrix θ *
      canonicalHermitianCLM 0 = _
  simp only [canonicalHermitianFactor, hK0, add_zero, mul_one,
    canonicalSectionDerivCLM_apply, canonicalAngleDerivAtCLM_eq_mul,
    map_zero, mul_zero]
  noncomm_ring

/-- Left-trivializing the actual ambient section--phase derivative gives the
phase-conjugated exponential term plus the identity phase derivative. -/
theorem canonicalLeftTrivialization_sectionPhase {d : ℕ} (A δA : OffDiagonalCoords d)
    (θ φ : Fin d → ℝ) :
    canonicalLeftTrivialization
        (offdiagSpectralUnitary A * diagonalPhaseMatrix (canonicalAnglePhase θ))
        (canonicalAmbientDerivAtLinearMap (A, θ, (0 : HermitianCoords d))
          (δA, φ, (0 : HermitianCoords d))) =
      canonicalAngleMatrix (-θ) *
          dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM δA) * canonicalAngleMatrix θ +
        canonicalAngleDerivCLM φ := by
  let S : CMatrix d := NormedSpace.exp (offdiagInputCLM A)
  let D : CMatrix d := canonicalAngleMatrix θ
  let Dn : CMatrix d := canonicalAngleMatrix (-θ)
  let L : CMatrix d := dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM δA)
  let J : CMatrix d := canonicalAngleDerivCLM φ
  have hSD : NormedSpace.exp (-offdiagInputCLM A) * S = (1 : CMatrix d) := by
    dsimp [S]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (offdiagInputCLM A)).neg_left]
    simp
  have hDnD : Dn * D = (1 : CMatrix d) := canonicalAngleMatrix_neg_mul θ
  have hstarS : star S = NormedSpace.exp (-offdiagInputCLM A) :=
    (spectral_exp_neg_offdiagInput A).symm
  have hstarD : star D = Dn := by simp [D, Dn]
  rw [canonicalAmbientDerivAt_tangent]
  unfold canonicalLeftTrivialization
  have hU : ((offdiagSpectralUnitary A * diagonalPhaseMatrix (canonicalAnglePhase θ) :
      MatrixUnitary d) : CMatrix d) = S * D := by
    simp only [Submonoid.coe_mul, coe_offdiagSpectralUnitary]
    rfl
  rw [hU]
  change star (S * D) * (S * (L * D + D * J)) = Dn * L * D + J
  rw [star_mul, hstarS, hstarD]
  calc
    (Dn * NormedSpace.exp (-offdiagInputCLM A)) * (S * (L * D + D * J)) =
        Dn * ((NormedSpace.exp (-offdiagInputCLM A) * S) * (L * D + D * J)) := by
          simp only [Matrix.mul_assoc]
    _ = Dn * (L * D + D * J) := by rw [hSD, Matrix.one_mul]
    _ = Dn * L * D + (Dn * D) * J := by simp only [mul_add, Matrix.mul_assoc]
    _ = Dn * L * D + J := by rw [hDnD, Matrix.one_mul]

/-- The explicit block map is the coordinate projection of the actual
left-trivialized ambient Fréchet derivative. -/
theorem canonicalSectionPhaseJacobian_eq_projection {d : ℕ} (A δA : OffDiagonalCoords d)
    (θ φ : Fin d → ℝ) :
    canonicalSectionPhaseJacobianLinearMap A θ (δA, φ) =
      (offdiagProjectionCLM (canonicalLeftTrivialization
          (offdiagSpectralUnitary A * diagonalPhaseMatrix (canonicalAnglePhase θ))
          (canonicalAmbientDerivAtLinearMap (A, θ, (0 : HermitianCoords d))
            (δA, φ, (0 : HermitianCoords d)))),
        fun i => (canonicalLeftTrivialization
          (offdiagSpectralUnitary A * diagonalPhaseMatrix (canonicalAnglePhase θ))
          (canonicalAmbientDerivAtLinearMap (A, θ, (0 : HermitianCoords d))
            (δA, φ, (0 : HermitianCoords d))) i i).im) := by
  rw [canonicalLeftTrivialization_sectionPhase]
  let D : CMatrix d := canonicalAngleMatrix θ
  let Dn : CMatrix d := canonicalAngleMatrix (-θ)
  let L : CMatrix d := dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM δA)
  let J : CMatrix d := canonicalAngleDerivCLM φ
  apply Prod.ext
  · change canonicalPhaseConjugation (canonicalAnglePhase θ) (offdiagDexpT A δA) =
      offdiagProjectionCLM (Dn * L * D + J)
    have hDn : Dn = star (diagonalPhaseMatrix (canonicalAnglePhase θ) : CMatrix d) := by
      change Dn = star (canonicalAngleMatrix θ)
      exact (star_canonicalAngleMatrix θ).symm
    have hD : D = (diagonalPhaseMatrix (canonicalAnglePhase θ) : CMatrix d) := rfl
    rw [map_add, hDn, hD, offdiagProjection_phaseConjugation]
    have hJ : offdiagProjectionCLM J = 0 := by
      apply WithLp.ofLp_injective 2
      funext p
      rcases p with ⟨ij, b⟩
      simp [J, offdiagProjectionCLM_apply, canonicalAngleDerivCLM_apply,
        Matrix.diagonal_apply_ne _ (ne_of_lt ij.2)]
    rw [hJ, add_zero]
    rfl
  · funext i
    change φ i + (L i i).im = ((Dn * L * D + J) i i).im
    have hexp : Complex.exp ((-θ i : ℝ) * Complex.I) * Complex.exp ((θ i : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    have hdiag : (Dn * L * D) i i = L i i := by
      simp only [Dn, D, canonicalAngleMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Pi.neg_apply]
      calc
        Complex.exp ((-θ i : ℝ) * Complex.I) * L i i * Complex.exp ((θ i : ℝ) * Complex.I) =
            (Complex.exp ((-θ i : ℝ) * Complex.I) * Complex.exp ((θ i : ℝ) * Complex.I)) * L i i := by
              ring
        _ = L i i := by rw [hexp, one_mul]
    have hJdiag : J i i = (φ i : ℂ) * Complex.I := by
      simp [J, canonicalAngleDerivCLM_apply]
    rw [Matrix.add_apply, hdiag, hJdiag]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    exact add_comm _ _

/-- Inverse of a left-translated chart, written through the canonical identity
chart. -/
@[simp] theorem canonicalSectionPhaseLeftChart_symm_eq {d : ℕ} (V : MatrixUnitary d)
    (U : MatrixUnitary d) :
    (canonicalSectionPhaseLeftChart V).symm U =
      (canonicalSectionPhaseChart d).symm (V⁻¹ * U) := rfl

/-- Re-expression of a left-translated section--phase point under `W⁻¹`. -/
@[simp] theorem canonicalLeftCancel_sectionPhaseLeftForward {d : ℕ} (W V : MatrixUnitary d)
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    W⁻¹ * canonicalSectionPhaseLeftForward V p =
      canonicalSectionPhaseLeftForward (W⁻¹ * V) p := by
  simp [canonicalSectionPhaseLeftForward, mul_assoc]

/-- The two-translate overlap transition.  On the image of `p`, passing from
the `V`-chart to the `W`-chart is exactly the canonical identity-chart inverse
of `(W⁻¹V) * S(A) * D(s)`. -/
theorem canonicalSectionPhaseLeftChart_overlap {d : ℕ} (W V : MatrixUnitary d)
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    (canonicalSectionPhaseLeftChart W).symm (canonicalSectionPhaseLeftChart V p) =
      (canonicalSectionPhaseChart d).symm
        ((W⁻¹ * V) * offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2) := by
  simp only [canonicalSectionPhaseLeftChart_symm_eq, canonicalSectionPhaseLeftChart_forward,
    canonicalSectionPhaseForward_eq, mul_assoc]


/-- Principal real angles of a diagonal-phase point. -/
noncomputable def canonicalPhaseAngles {d : ℕ} (s : DiagonalPhase d) : Fin d → ℝ :=
  fun i => Complex.arg (s i : ℂ)

/-- The half-open fundamental domain for diagonal-phase angle coordinates. -/
def canonicalAngleFundamentalDomain (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi

/-- The interior of the angle fundamental domain, on which the principal-angle
inverse is smooth. -/
def canonicalAngleInterior (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioo (-Real.pi) Real.pi

@[simp] theorem canonicalAnglePhase_phaseAngles {d : ℕ} (s : DiagonalPhase d) :
    canonicalAnglePhase (canonicalPhaseAngles s) = s := by
  funext i
  exact Circle.exp_arg (s i)

theorem canonicalPhaseAngles_mem_fundamentalDomain {d : ℕ} (s : DiagonalPhase d) :
    canonicalPhaseAngles s ∈ canonicalAngleFundamentalDomain d := by
  intro i _
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

theorem canonicalAngleInterior_subset_fundamentalDomain (d : ℕ) :
    canonicalAngleInterior d ⊆ canonicalAngleFundamentalDomain d := by
  intro θ hθ i hi
  exact Set.Ioo_subset_Ioc_self (hθ i hi)

theorem canonicalAnglePhase_injOn_fundamentalDomain {d : ℕ} :
    Set.InjOn (canonicalAnglePhase (d := d)) (canonicalAngleFundamentalDomain d) := by
  intro θ hθ φ hφ h
  funext i
  have hi := congrFun h i
  have hθi := hθ i (Set.mem_univ i)
  have hφi := hφ i (Set.mem_univ i)
  calc
    θ i = Complex.arg (Circle.exp (θ i) : ℂ) := (Circle.arg_exp hθi.1 hθi.2).symm
    _ = Complex.arg (Circle.exp (φ i) : ℂ) := by
      exact congrArg (fun z : Circle => Complex.arg (z : ℂ)) hi
    _ = φ i := Circle.arg_exp hφi.1 hφi.2

theorem isOpen_canonicalAngleInterior (d : ℕ) : IsOpen (canonicalAngleInterior d) := by
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem measurableSet_canonicalAngleFundamentalDomain (d : ℕ) :
    MeasurableSet (canonicalAngleFundamentalDomain d) := by
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem measurable_canonicalPhaseAngles {d : ℕ} : Measurable (canonicalPhaseAngles (d := d)) := by
  apply Measurable.of_eval
  intro i
  exact Complex.measurable_arg.comp (measurable_subtype_coe.comp (measurable_pi_apply i))

/-- Source points of the canonical identity chart whose left `R`-translate also
lies in the canonical target. -/
def canonicalLeftOverlapSource {d : ℕ} (R : MatrixUnitary d) :
    Set (OffDiagonalCoords d × DiagonalPhase d) :=
  (canonicalSectionPhaseChart d).source ∩
    (fun p => R * canonicalSectionPhaseForward p) ⁻¹' (canonicalSectionPhaseChart d).target

/-- The source-coordinate transition induced by arbitrary unitary left
multiplication. -/
noncomputable def canonicalSourceLeftTransition {d : ℕ} (R : MatrixUnitary d) :
    OffDiagonalCoords d × DiagonalPhase d → OffDiagonalCoords d × DiagonalPhase d :=
  fun p => (canonicalSectionPhaseChart d).symm (R * canonicalSectionPhaseForward p)

/-- The same transition in a chosen real-angle lift of the phase torus. -/
noncomputable def canonicalAngleLeftTransition {d : ℕ} (R : MatrixUnitary d) :
    CanonicalTangentCoords d → CanonicalTangentCoords d :=
  fun q =>
    let p := canonicalSourceLeftTransition R (q.1, canonicalAnglePhase q.2)
    (p.1, canonicalPhaseAngles p.2)

/-- The open angle-box region on which the input and output principal-angle
lifts are both smooth. -/
def canonicalAngleLeftTransitionDomain {d : ℕ} (R : MatrixUnitary d) :
    Set (CanonicalTangentCoords d) :=
  {q | q.2 ∈ canonicalAngleInterior d} ∩
    (fun q : CanonicalTangentCoords d => (q.1, canonicalAnglePhase q.2)) ⁻¹'
      (canonicalLeftOverlapSource R ∩
        canonicalSourceLeftTransition R ⁻¹'
          {p | p.2 ∈ Set.univ.pi fun _ : Fin d => Circle.centeredArc Real.pi})

theorem isOpen_canonicalLeftOverlapSource {d : ℕ} (R : MatrixUnitary d) :
    IsOpen (canonicalLeftOverlapSource R) := by
  apply (canonicalSectionPhaseChart d).open_source.inter
  apply (canonicalSectionPhaseChart d).open_target.preimage
  exact continuous_const.mul continuous_canonicalSectionPhaseForward

theorem canonicalSourceLeftTransition_mem_source {d : ℕ} {R : MatrixUnitary d}
    {p : OffDiagonalCoords d × DiagonalPhase d} (hp : p ∈ canonicalLeftOverlapSource R) :
    canonicalSourceLeftTransition R p ∈ (canonicalSectionPhaseChart d).source := by
  exact (canonicalSectionPhaseChart d).map_target hp.2

theorem canonicalSectionPhaseChart_sourceLeftTransition {d : ℕ} {R : MatrixUnitary d}
    {p : OffDiagonalCoords d × DiagonalPhase d} (hp : p ∈ canonicalLeftOverlapSource R) :
    canonicalSectionPhaseChart d (canonicalSourceLeftTransition R p) =
      R * canonicalSectionPhaseForward p := by
  exact (canonicalSectionPhaseChart d).right_inv hp.2

theorem continuousOn_canonicalSourceLeftTransition {d : ℕ} (R : MatrixUnitary d) :
    ContinuousOn (canonicalSourceLeftTransition R) (canonicalLeftOverlapSource R) := by
  apply (canonicalSectionPhaseChart d).continuousOn_symm.comp
    (continuous_const.mul continuous_canonicalSectionPhaseForward).continuousOn
  intro p hp
  exact hp.2

theorem canonicalSourceLeftTransition_injOn {d : ℕ} (R : MatrixUnitary d) :
    Set.InjOn (canonicalSourceLeftTransition R) (canonicalLeftOverlapSource R) := by
  intro p hp q hq h
  have h' := congrArg (canonicalSectionPhaseChart d) h
  rw [canonicalSectionPhaseChart_sourceLeftTransition hp,
    canonicalSectionPhaseChart_sourceLeftTransition hq] at h'
  apply (canonicalSectionPhaseChart d).injOn hp.1 hq.1
  exact mul_left_cancel h'

@[simp] theorem canonicalAngleLeftTransition_fst {d : ℕ} (R : MatrixUnitary d)
    (q : CanonicalTangentCoords d) :
    (canonicalAngleLeftTransition R q).1 =
      (canonicalSourceLeftTransition R (q.1, canonicalAnglePhase q.2)).1 := rfl

@[simp] theorem canonicalAnglePhase_angleLeftTransition_snd {d : ℕ} (R : MatrixUnitary d)
    (q : CanonicalTangentCoords d) :
    canonicalAnglePhase (canonicalAngleLeftTransition R q).2 =
      (canonicalSourceLeftTransition R (q.1, canonicalAnglePhase q.2)).2 := by
  exact canonicalAnglePhase_phaseAngles _

theorem canonicalAngleLeftTransition_mem_interior {d : ℕ} {R : MatrixUnitary d}
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R) :
    (canonicalAngleLeftTransition R q).2 ∈ canonicalAngleInterior d := by
  intro i _
  have hi : (canonicalSourceLeftTransition R (q.1, canonicalAnglePhase q.2)).2 i ∈
      Circle.centeredArc Real.pi := hq.2.2 i (Set.mem_univ i)
  rw [Circle.mem_centeredArc le_rfl] at hi
  exact ⟨neg_lt_of_abs_lt hi, lt_of_abs_lt hi⟩

theorem canonicalAngleLeftTransition_overlap {d : ℕ} {R : MatrixUnitary d}
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R) :
    (q.1, canonicalAnglePhase q.2) ∈ canonicalLeftOverlapSource R := hq.2.1

theorem canonicalAngleLeftTransition_injOn {d : ℕ} (R : MatrixUnitary d) :
    Set.InjOn (canonicalAngleLeftTransition R) (canonicalAngleLeftTransitionDomain R) := by
  intro q hq r hr h
  have htrans : canonicalSourceLeftTransition R (q.1, canonicalAnglePhase q.2) =
      canonicalSourceLeftTransition R (r.1, canonicalAnglePhase r.2) := by
    have hfst : (canonicalAngleLeftTransition R q).1 = (canonicalAngleLeftTransition R r).1 :=
      congrArg Prod.fst h
    have hsnd : (canonicalAngleLeftTransition R q).2 = (canonicalAngleLeftTransition R r).2 :=
      congrArg Prod.snd h
    apply Prod.ext
    · exact hfst
    · have hph := congrArg (canonicalAnglePhase (d := d)) hsnd
      simpa only [canonicalAnglePhase_angleLeftTransition_snd] using hph
  have hpq := canonicalSourceLeftTransition_injOn R
    (canonicalAngleLeftTransition_overlap hq) (canonicalAngleLeftTransition_overlap hr) htrans
  apply Prod.ext
  · exact congrArg (fun p : OffDiagonalCoords d × DiagonalPhase d => p.1) hpq
  · apply canonicalAnglePhase_injOn_fundamentalDomain
    · exact canonicalAngleInterior_subset_fundamentalDomain d hq.1
    · exact canonicalAngleInterior_subset_fundamentalDomain d hr.1
    exact congrArg (fun p : OffDiagonalCoords d × DiagonalPhase d => p.2) hpq

theorem isOpen_canonicalAngleLeftTransitionDomain {d : ℕ} (R : MatrixUnitary d) :
    IsOpen (canonicalAngleLeftTransitionDomain R) := by
  apply IsOpen.inter
  · exact (isOpen_canonicalAngleInterior d).preimage continuous_snd
  · apply IsOpen.preimage
      (continuous_fst.prodMk (continuous_canonicalAnglePhase.comp continuous_snd))
    apply (continuousOn_canonicalSourceLeftTransition R).isOpen_inter_preimage
      (isOpen_canonicalLeftOverlapSource R)
    have hArc : IsOpen {p : OffDiagonalCoords d × DiagonalPhase d |
        p.2 ∈ Set.univ.pi fun _ : Fin d => Circle.centeredArc Real.pi} :=
      (isOpen_set_pi Set.finite_univ fun _ _ => Circle.isOpen_centeredArc Real.pi).preimage
        (continuous_snd : Continuous (Prod.snd : OffDiagonalCoords d × DiagonalPhase d → DiagonalPhase d))
    exact hArc

/-- Inclusion of section--phase tangent coordinates into the ambient Euclidean
coordinates with zero Hermitian complement. -/
noncomputable def canonicalTangentToAmbientCLM (d : ℕ) :
    CanonicalTangentCoords d →L[ℝ] CanonicalAmbientCoords d :=
  (ContinuousLinearMap.fst ℝ (OffDiagonalCoords d) (Fin d → ℝ)).prod
    (((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod
      (0 : (Fin d → ℝ) →L[ℝ] HermitianCoords d)).comp
        (ContinuousLinearMap.snd ℝ (OffDiagonalCoords d) (Fin d → ℝ)))

/-- Projection from ambient Euclidean coordinates to section--phase tangent
coordinates, forgetting the Hermitian complement. -/
noncomputable def canonicalAmbientToTangentCLM (d : ℕ) :
    CanonicalAmbientCoords d →L[ℝ] CanonicalTangentCoords d :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem canonicalTangentToAmbientCLM_apply {d : ℕ}
    (q : CanonicalTangentCoords d) :
    canonicalTangentToAmbientCLM d q = (q.1, q.2, (0 : HermitianCoords d)) := rfl

@[simp] theorem canonicalAmbientToTangentCLM_apply {d : ℕ}
    (q : CanonicalAmbientCoords d) :
    canonicalAmbientToTangentCLM d q = (q.1, q.2.1) := rfl

@[simp] theorem canonicalAmbientToTangentCLM_tangentToAmbientCLM {d : ℕ}
    (q : CanonicalTangentCoords d) :
    canonicalAmbientToTangentCLM d (canonicalTangentToAmbientCLM d q) = q := by
  exact Prod.ext rfl rfl

/-- The actual section--phase derivative is tangent to the unitary group: its
left-trivialized matrix is skew-adjoint. -/
theorem star_canonicalLeftTrivialization_sectionPhase {d : ℕ}
    (A δA : OffDiagonalCoords d) (θ φ : Fin d → ℝ) :
    star (canonicalLeftTrivialization
      (offdiagSpectralUnitary A * diagonalPhaseMatrix (canonicalAnglePhase θ))
      (canonicalAmbientDerivAtLinearMap (A, θ, (0 : HermitianCoords d))
        (δA, φ, (0 : HermitianCoords d)))) =
    -canonicalLeftTrivialization
      (offdiagSpectralUnitary A * diagonalPhaseMatrix (canonicalAnglePhase θ))
      (canonicalAmbientDerivAtLinearMap (A, θ, (0 : HermitianCoords d))
        (δA, φ, (0 : HermitianCoords d))) := by
  rw [canonicalLeftTrivialization_sectionPhase]
  let D : CMatrix d := canonicalAngleMatrix θ
  let Dn : CMatrix d := canonicalAngleMatrix (-θ)
  let L : CMatrix d := dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM δA)
  let J : CMatrix d := canonicalAngleDerivCLM φ
  have hL : star L = -L := star_dexpLeftCLM_offdiagInput A δA
  have hJ : star J = -J := star_canonicalAngleDeriv φ
  change star (Dn * L * D + J) = -(Dn * L * D + J)
  rw [star_add, star_mul, star_mul, hL, hJ]
  have hD : star D = Dn := by simp [D, Dn]
  have hDn : star Dn = D := by simp [D, Dn]
  rw [hD, hDn]
  noncomm_ring

/-- Left-trivialized ambient derivative with an arbitrary Hermitian-coordinate
direction. -/
theorem canonicalLeftTrivialization_sectionPhase_full {d : ℕ}
    (B : OffDiagonalCoords d) (θ : Fin d → ℝ) (δ : CanonicalAmbientCoords d) :
    canonicalLeftTrivialization
      (offdiagSpectralUnitary B * diagonalPhaseMatrix (canonicalAnglePhase θ))
      (canonicalAmbientDerivAtLinearMap (B, θ, (0 : HermitianCoords d)) δ) =
      canonicalAngleMatrix (-θ) *
          dexpLeftCLM (offdiagInputCLM B) (offdiagInputCLM δ.1) * canonicalAngleMatrix θ +
        canonicalAngleDerivCLM δ.2.1 + canonicalHermitianCLM δ.2.2 := by
  let S : CMatrix d := NormedSpace.exp (offdiagInputCLM B)
  let D : CMatrix d := canonicalAngleMatrix θ
  let Dn : CMatrix d := canonicalAngleMatrix (-θ)
  let L : CMatrix d := dexpLeftCLM (offdiagInputCLM B) (offdiagInputCLM δ.1)
  let J : CMatrix d := canonicalAngleDerivCLM δ.2.1
  let K : CMatrix d := canonicalHermitianCLM δ.2.2
  have hK0 : matrixOfHermitianCoords (0 : HermitianCoords d) = 0 :=
    map_zero canonicalHermitianCLM
  have hSD : NormedSpace.exp (-offdiagInputCLM B) * S = (1 : CMatrix d) := by
    dsimp [S]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (offdiagInputCLM B)).neg_left]
    simp
  have hDnD : Dn * D = (1 : CMatrix d) := canonicalAngleMatrix_neg_mul θ
  have hstarS : star S = NormedSpace.exp (-offdiagInputCLM B) :=
    (spectral_exp_neg_offdiagInput B).symm
  have hstarD : star D = Dn := by simp [D, Dn]
  have hderiv : canonicalAmbientDerivAtLinearMap (B, θ, (0 : HermitianCoords d)) δ =
      S * (L * D + D * J) + S * D * K := by
    change canonicalSectionDerivCLM B δ.1 * D * canonicalHermitianFactor 0 +
      S * canonicalAngleDerivAtCLM θ δ.2.1 * canonicalHermitianFactor 0 + S * D * K = _
    simp only [canonicalHermitianFactor, hK0, add_zero, mul_one,
      canonicalSectionDerivCLM_apply, canonicalAngleDerivAtCLM_eq_mul]
    noncomm_ring
  have hU : ((offdiagSpectralUnitary B * diagonalPhaseMatrix (canonicalAnglePhase θ) :
      MatrixUnitary d) : CMatrix d) = S * D := by
    simp only [Submonoid.coe_mul, coe_offdiagSpectralUnitary]
    rfl
  rw [hderiv, canonicalLeftTrivialization, hU]
  change star (S * D) * (S * (L * D + D * J) + S * D * K) =
    Dn * L * D + J + K
  rw [star_mul, hstarS, hstarD]
  calc
    (Dn * NormedSpace.exp (-offdiagInputCLM B)) *
        (S * (L * D + D * J) + S * D * K) =
      Dn * ((NormedSpace.exp (-offdiagInputCLM B) * S) * (L * D + D * J)) +
        Dn * ((NormedSpace.exp (-offdiagInputCLM B) * S) * (D * K)) := by
          simp only [mul_add, Matrix.mul_assoc]
    _ = Dn * (L * D + D * J) + Dn * (D * K) := by simp only [hSD, Matrix.one_mul]
    _ = Dn * (L * D + D * J) + K := by
      rw [← Matrix.mul_assoc, hDnD, Matrix.one_mul]
    _ = Dn * L * D + J + K := by
      calc
        Dn * (L * D + D * J) + K = Dn * L * D + (Dn * D) * J + K := by
          noncomm_ring
        _ = Dn * L * D + J + K := by rw [hDnD, Matrix.one_mul]

/-- If an ambient section--phase derivative is unitary-tangent, then its
Hermitian-complement coordinate vanishes. -/
theorem canonicalHermitianCoords_eq_zero_of_sectionPhase_leftTrivialization_skew {d : ℕ}
    (B : OffDiagonalCoords d) (θ : Fin d → ℝ) (δ : CanonicalAmbientCoords d)
    (hskew : star (canonicalLeftTrivialization
      (offdiagSpectralUnitary B * diagonalPhaseMatrix (canonicalAnglePhase θ))
      (canonicalAmbientDerivAtLinearMap (B, θ, (0 : HermitianCoords d)) δ)) =
      -canonicalLeftTrivialization
        (offdiagSpectralUnitary B * diagonalPhaseMatrix (canonicalAnglePhase θ))
        (canonicalAmbientDerivAtLinearMap (B, θ, (0 : HermitianCoords d)) δ)) :
    δ.2.2 = 0 := by
  let D : CMatrix d := canonicalAngleMatrix θ
  let Dn : CMatrix d := canonicalAngleMatrix (-θ)
  let L : CMatrix d := dexpLeftCLM (offdiagInputCLM B) (offdiagInputCLM δ.1)
  let J : CMatrix d := canonicalAngleDerivCLM δ.2.1
  let K : CMatrix d := canonicalHermitianCLM δ.2.2
  let X : CMatrix d := Dn * L * D + J
  let Y : CMatrix d := K
  have hX : star X = -X := by
    dsimp [X]
    rw [star_add, star_mul, star_mul, star_dexpLeftCLM_offdiagInput,
      star_canonicalAngleDeriv]
    have hD : star D = Dn := by simp [D, Dn]
    have hDn : star Dn = D := by simp [D, Dn]
    rw [hD, hDn]
    noncomm_ring
  have hY : star Y = Y := by
    exact star_canonicalHermitianCLM δ.2.2
  rw [canonicalLeftTrivialization_sectionPhase_full] at hskew
  change star (X + Y) = -(X + Y) at hskew
  have hYn : Y = -Y := by
    apply add_left_cancel (a := -X)
    calc
      -X + Y = star X + star Y := by rw [hX, hY]
      _ = star (X + Y) := (star_add _ _).symm
      _ = -(X + Y) := hskew
      _ = -X + -Y := neg_add _ _
  have hYY : Y + Y = 0 := by
    calc
      Y + Y = Y - Y := by rw [sub_eq_add_neg, ← hYn]
      _ = 0 := sub_self Y
  have hY0 : Y = 0 := by
    have ht : (2 : ℝ) • Y = 0 := by rwa [two_smul]
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  have hK0 : K = 0 := by
    exact hY0
  have hcoords := congrArg hermitianCoordsOfMatrix hK0
  have hzero : hermitianCoordsOfMatrix (0 : CMatrix d) = 0 :=
    map_zero canonicalHermitianCoordsLinearMap
  simpa [K, canonicalHermitianCLM_apply, hermitianCoordsOfMatrix_matrixOfHermitianCoords,
    hzero] using hcoords

/-- Smooth ambient model for the source transition near a prescribed output
regular point. -/
noncomputable def canonicalAmbientLeftInverseTransition {d : ℕ} (R : MatrixUnitary d)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ) :
    CanonicalTangentCoords d → CanonicalAmbientCoords d :=
  fun q => (canonicalAmbientLocalChartAt hB φ).symm
    ((R : CMatrix d) * canonicalAmbientMap (canonicalTangentToAmbientCLM d q))

/-- Projection of the ambient inverse model to section--phase coordinates. -/
noncomputable def canonicalAngleLeftTransitionModel {d : ℕ} (R : MatrixUnitary d)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ) :
    CanonicalTangentCoords d → CanonicalTangentCoords d :=
  fun q => canonicalAmbientToTangentCLM d (canonicalAmbientLeftInverseTransition R hB φ q)

/-- Derivative of the ambient inverse model, given by the ordinary inverse
function theorem and the chain rule. -/
noncomputable def canonicalAmbientLeftInverseTransitionDeriv {d : ℕ} (R : MatrixUnitary d)
    {A : OffDiagonalCoords d} (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ) :
    CanonicalTangentCoords d →L[ℝ] CanonicalAmbientCoords d :=
  ((canonicalAmbientDerivAt hB φ).symm.toContinuousLinearMap).comp
    ((canonicalLeftMulCLM R).comp
      ((canonicalAmbientDerivAt hA θ).toContinuousLinearMap.comp
        (canonicalTangentToAmbientCLM d)))

/-- Derivative of the projected source-transition model. -/
noncomputable def canonicalAngleLeftTransitionModelDeriv {d : ℕ} (R : MatrixUnitary d)
    {A : OffDiagonalCoords d} (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ) :
    CanonicalTangentCoords d →L[ℝ] CanonicalTangentCoords d :=
  (canonicalAmbientToTangentCLM d).comp
    (canonicalAmbientLeftInverseTransitionDeriv R hA θ hB φ)

theorem hasFDerivAt_canonicalAmbientLeftInverseTransition {d : ℕ} (R : MatrixUnitary d)
    {A : OffDiagonalCoords d} (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ)
    (hcenter : (R : CMatrix d) * canonicalAmbientMap (A, θ, (0 : HermitianCoords d)) =
      canonicalAmbientMap (B, φ, (0 : HermitianCoords d))) :
    HasFDerivAt (canonicalAmbientLeftInverseTransition R hB φ)
      (canonicalAmbientLeftInverseTransitionDeriv R hA θ hB φ) (A, θ) := by
  have hAmb : HasFDerivAt
      (fun q : CanonicalTangentCoords d => canonicalAmbientMap (canonicalTangentToAmbientCLM d q))
      ((canonicalAmbientDerivAt hA θ).toContinuousLinearMap.comp
        (canonicalTangentToAmbientCLM d)) (A, θ) := by
    exact (hasFDerivAt_canonicalAmbientMap_regular hA θ).comp (A, θ)
      (canonicalTangentToAmbientCLM d).hasFDerivAt
  have hR := (hasFDerivAt_canonicalLeftMul R
    (canonicalAmbientMap (A, θ, (0 : HermitianCoords d)))).comp (A, θ) hAmb
  have hsymm : (canonicalAmbientLocalChartAt hB φ).symm
      (canonicalAmbientMap (B, φ, (0 : HermitianCoords d))) =
        (B, φ, (0 : HermitianCoords d)) :=
    canonicalAmbientLocalChartAt_left_inv hB φ (canonicalAmbientLocalChartAt_mem_source hB φ)
  have hfwd : HasFDerivAt (canonicalAmbientLocalChartAt hB φ)
      (canonicalAmbientDerivAt hB φ).toContinuousLinearMap
      ((canonicalAmbientLocalChartAt hB φ).symm
        (canonicalAmbientMap (B, φ, (0 : HermitianCoords d)))) := by
    rw [hsymm]
    exact hasFDerivAt_canonicalAmbientMap_regular hB φ
  have hInv := (canonicalAmbientLocalChartAt hB φ).hasFDerivAt_symm
    (canonicalAmbientLocalChartAt_mem_target hB φ) hfwd
  have hInv' : HasFDerivAt (canonicalAmbientLocalChartAt hB φ).symm
      (canonicalAmbientDerivAt hB φ).symm.toContinuousLinearMap
      ((R : CMatrix d) * canonicalAmbientMap (A, θ, (0 : HermitianCoords d))) := by
    rwa [hcenter]
  have hcomp := hInv'.comp (A, θ) hR
  exact hcomp

theorem hasFDerivAt_canonicalAngleLeftTransitionModel {d : ℕ} (R : MatrixUnitary d)
    {A : OffDiagonalCoords d} (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ)
    (hcenter : (R : CMatrix d) * canonicalAmbientMap (A, θ, (0 : HermitianCoords d)) =
      canonicalAmbientMap (B, φ, (0 : HermitianCoords d))) :
    HasFDerivAt (canonicalAngleLeftTransitionModel R hB φ)
      (canonicalAngleLeftTransitionModelDeriv R hA θ hB φ) (A, θ) := by
  exact (canonicalAmbientToTangentCLM d).hasFDerivAt.comp (A, θ)
    (hasFDerivAt_canonicalAmbientLeftInverseTransition R hA θ hB φ hcenter)

/-- Chain-rule identity for the left-trivialized Jacobian of the source
transition.  The output Jacobian composed with the transition derivative is the
input Jacobian. -/
theorem canonicalSectionPhaseJacobian_angleLeftTransitionModelDeriv {d : ℕ}
    (R : MatrixUnitary d) {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ)
    (hcenter : (R : CMatrix d) * canonicalAmbientMap (A, θ, (0 : HermitianCoords d)) =
      canonicalAmbientMap (B, φ, (0 : HermitianCoords d)))
    (δ : CanonicalTangentCoords d) :
    canonicalSectionPhaseJacobian B φ
        (canonicalAngleLeftTransitionModelDeriv R hA θ hB φ δ) =
      canonicalSectionPhaseJacobian A θ δ := by
  let U : MatrixUnitary d := offdiagSpectralUnitary A * diagonalPhaseMatrix (canonicalAnglePhase θ)
  let V : MatrixUnitary d := offdiagSpectralUnitary B * diagonalPhaseMatrix (canonicalAnglePhase φ)
  let M : CMatrix d := canonicalAmbientDerivAtLinearMap (A, θ, (0 : HermitianCoords d))
    (δ.1, δ.2, (0 : HermitianCoords d))
  let ζ : CanonicalAmbientCoords d := canonicalAmbientLeftInverseTransitionDeriv R hA θ hB φ δ
  have hUV : V = R * U := by
    apply Subtype.ext
    change (canonicalSectionPhaseForward (B, canonicalAnglePhase φ) : CMatrix d) =
      (R : CMatrix d) * (canonicalSectionPhaseForward (A, canonicalAnglePhase θ) : CMatrix d)
    rw [← canonicalAmbientMap_sectionPhase, ← canonicalAmbientMap_sectionPhase]
    exact hcenter.symm
  have hE : canonicalAmbientDerivAtLinearMap (B, φ, (0 : HermitianCoords d)) ζ =
      (R : CMatrix d) * M := by
    exact (canonicalAmbientDerivAt hB φ).apply_symm_apply _
  have hLeft : canonicalLeftTrivialization V
      (canonicalAmbientDerivAtLinearMap (B, φ, (0 : HermitianCoords d)) ζ) =
      canonicalLeftTrivialization U M := by
    rw [hE, hUV]
    exact canonicalLeftTrivialization_mul_left R U M
  have hskew : star (canonicalLeftTrivialization V
      (canonicalAmbientDerivAtLinearMap (B, φ, (0 : HermitianCoords d)) ζ)) =
      -canonicalLeftTrivialization V
        (canonicalAmbientDerivAtLinearMap (B, φ, (0 : HermitianCoords d)) ζ) := by
    rw [hLeft]
    exact star_canonicalLeftTrivialization_sectionPhase A δ.1 θ δ.2
  have hK : ζ.2.2 = 0 :=
    canonicalHermitianCoords_eq_zero_of_sectionPhase_leftTrivialization_skew B φ ζ hskew
  have hζ : (ζ.1, ζ.2.1, (0 : HermitianCoords d)) = ζ :=
    Prod.ext rfl (Prod.ext rfl hK.symm)
  have hproj := congrArg (fun N : CMatrix d =>
    (offdiagProjectionCLM N, fun i => (N i i).im)) hLeft
  change canonicalSectionPhaseJacobianLinearMap B φ (canonicalAmbientToTangentCLM d ζ) =
    canonicalSectionPhaseJacobianLinearMap A θ δ
  rw [canonicalSectionPhaseJacobian_eq_projection,
    canonicalSectionPhaseJacobian_eq_projection]
  change (offdiagProjectionCLM (canonicalLeftTrivialization V
      (canonicalAmbientDerivAtLinearMap (B, φ, (0 : HermitianCoords d))
        (ζ.1, ζ.2.1, (0 : HermitianCoords d)))), fun i =>
      (canonicalLeftTrivialization V
        (canonicalAmbientDerivAtLinearMap (B, φ, (0 : HermitianCoords d))
          (ζ.1, ζ.2.1, (0 : HermitianCoords d))) i i).im) = _
  rw [hζ]
  exact hproj

/-- The forward source-transition determinant has the correct ratio direction:
input weight divided by output weight. -/
theorem abs_det_canonicalAngleLeftTransitionModelDeriv {d : ℕ}
    (R : MatrixUnitary d) {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ)
    (hcenter : (R : CMatrix d) * canonicalAmbientMap (A, θ, (0 : HermitianCoords d)) =
      canonicalAmbientMap (B, φ, (0 : HermitianCoords d))) :
    |(canonicalAngleLeftTransitionModelDeriv R hA θ hB φ).det| =
      |(offdiagDexpT A).det| / |(offdiagDexpT B).det| := by
  have hcomp : (canonicalSectionPhaseJacobian B φ).comp
      (canonicalAngleLeftTransitionModelDeriv R hA θ hB φ) =
        canonicalSectionPhaseJacobian A θ := by
    apply ContinuousLinearMap.ext
    intro δ
    exact canonicalSectionPhaseJacobian_angleLeftTransitionModelDeriv R hA θ hB φ hcenter δ
  have hdet := congrArg ContinuousLinearMap.det hcomp
  change LinearMap.det ((canonicalSectionPhaseJacobianLinearMap B φ).comp
    (canonicalAngleLeftTransitionModelDeriv R hA θ hB φ).toLinearMap) =
      (canonicalSectionPhaseJacobian A θ).det at hdet
  rw [LinearMap.det_comp] at hdet
  have hout : (canonicalSectionPhaseJacobian B φ).det ≠ 0 := by
    rw [det_canonicalSectionPhaseJacobian]
    exact hB
  have hratio : (canonicalAngleLeftTransitionModelDeriv R hA θ hB φ).det =
      (canonicalSectionPhaseJacobian A θ).det / (canonicalSectionPhaseJacobian B φ).det := by
    apply (eq_div_iff hout).2
    rw [mul_comm]
    exact hdet
  rw [hratio, abs_div, det_canonicalSectionPhaseJacobian,
    det_canonicalSectionPhaseJacobian]

theorem canonicalAmbientLeftInverseTransition_center {d : ℕ} (R : MatrixUnitary d)
    {A : OffDiagonalCoords d} (θ : Fin d → ℝ)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) (φ : Fin d → ℝ)
    (hcenter : (R : CMatrix d) * canonicalAmbientMap (A, θ, (0 : HermitianCoords d)) =
      canonicalAmbientMap (B, φ, (0 : HermitianCoords d))) :
    canonicalAmbientLeftInverseTransition R hB φ (A, θ) =
      (B, φ, (0 : HermitianCoords d)) := by
  unfold canonicalAmbientLeftInverseTransition
  change (canonicalAmbientLocalChartAt hB φ).symm
    ((R : CMatrix d) * canonicalAmbientMap (A, θ, (0 : HermitianCoords d))) = _
  rw [hcenter]
  exact canonicalAmbientLocalChartAt_left_inv hB φ (canonicalAmbientLocalChartAt_mem_source hB φ)

/-- The ambient center identity at a point of the genuine angle-transition
domain. -/
theorem canonicalAngleLeftTransition_ambient_center {d : ℕ} (R : MatrixUnitary d)
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R)
    {B : OffDiagonalCoords d} {φ : Fin d → ℝ}
    (hG : canonicalAngleLeftTransition R q = (B, φ)) :
    (R : CMatrix d) * canonicalAmbientMap (q.1, q.2, (0 : HermitianCoords d)) =
      canonicalAmbientMap (B, φ, (0 : HermitianCoords d)) := by
  let p : OffDiagonalCoords d × DiagonalPhase d := (q.1, canonicalAnglePhase q.2)
  let z : OffDiagonalCoords d × DiagonalPhase d := canonicalSourceLeftTransition R p
  have hp : p ∈ canonicalLeftOverlapSource R := canonicalAngleLeftTransition_overlap hq
  have hmat := congrArg (fun U : MatrixUnitary d => (U : CMatrix d))
    (canonicalSectionPhaseChart_sourceLeftTransition hp)
  calc
    (R : CMatrix d) * canonicalAmbientMap (q.1, q.2, (0 : HermitianCoords d)) =
        (R * canonicalSectionPhaseForward p : MatrixUnitary d) := by
      rw [canonicalAmbientMap_sectionPhase]
      rfl
    _ = (canonicalSectionPhaseForward z : CMatrix d) := hmat.symm
    _ = canonicalAmbientMap (z.1, canonicalPhaseAngles z.2, (0 : HermitianCoords d)) := by
      rw [canonicalAmbientMap_sectionPhase, canonicalAnglePhase_phaseAngles]
    _ = canonicalAmbientMap (B, φ, (0 : HermitianCoords d)) := by
      have hfst : z.1 = B := congrArg Prod.fst hG
      have hsnd : canonicalPhaseAngles z.2 = φ := congrArg Prod.snd hG
      rw [hfst, hsnd]

/-- On the smooth angle-box domain, the genuine source transition agrees
locally with the ambient inverse-function-theorem model. -/
theorem canonicalAngleLeftTransition_eventuallyEq_model {d : ℕ} (R : MatrixUnitary d)
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R)
    {A : OffDiagonalCoords d} (hA : (offdiagDexpT A).det ≠ 0) (hAq : A = q.1)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) {φ : Fin d → ℝ}
    (hG : canonicalAngleLeftTransition R q = (B, φ)) :
    canonicalAngleLeftTransition R =ᶠ[𝓝[canonicalAngleLeftTransitionDomain R] q]
      canonicalAngleLeftTransitionModel R hB φ := by
  subst A
  have hcenter := canonicalAngleLeftTransition_ambient_center R hq hG
  have hfull0 := canonicalAmbientLeftInverseTransition_center R q.2 hB φ hcenter
  have hcont : ContinuousAt (canonicalAmbientLeftInverseTransition R hB φ) q :=
    (hasFDerivAt_canonicalAmbientLeftInverseTransition R hA q.2 hB φ hcenter).continuousAt
  have hfull0q : canonicalAmbientLeftInverseTransition R hB φ q =
      (B, φ, (0 : HermitianCoords d)) := by
    simpa only [Prod.eta] using hfull0
  have hcontT : Tendsto (canonicalAmbientLeftInverseTransition R hB φ) (𝓝 q)
      (𝓝 (B, φ, (0 : HermitianCoords d))) := by
    rw [← hfull0q]
    exact hcont
  have hFcont : ContinuousAt (fun r : CanonicalTangentCoords d =>
      (R : CMatrix d) * canonicalAmbientMap (canonicalTangentToAmbientCLM d r)) q :=
    (continuous_const.mul ((contDiff_canonicalAmbientMap (d := d) (k := 0)).continuous.comp
      (canonicalTangentToAmbientCLM d).continuous)).continuousAt
  have htarget0 : (R : CMatrix d) * canonicalAmbientMap (q.1, q.2, (0 : HermitianCoords d)) ∈
      (canonicalAmbientLocalChartAt hB φ).target := by
    rw [hcenter]
    exact canonicalAmbientLocalChartAt_mem_target hB φ
  have hFt := hFcont.eventually ((canonicalAmbientLocalChartAt hB φ).open_target.mem_nhds htarget0)
  have hnormSet : {r : CanonicalAmbientCoords d | ‖matrixOfHermitianCoords r.2.2‖ < 2} ∈
      𝓝 (B, φ, (0 : HermitianCoords d)) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt (continuous_norm.comp
        (canonicalHermitianCLM.continuous.comp continuous_snd.snd)) continuous_const
    · change ‖matrixOfHermitianCoords (0 : HermitianCoords d)‖ < 2
      rw [show matrixOfHermitianCoords (0 : HermitianCoords d) = 0 from
        map_zero canonicalHermitianCLM, norm_zero]
      norm_num
  have hnorm := hcontT.eventually hnormSet
  have hzsource := canonicalSourceLeftTransition_mem_source (canonicalAngleLeftTransition_overlap hq)
  rw [canonicalSectionPhaseChart_source] at hzsource
  have hfst : (canonicalSourceLeftTransition R (q.1, canonicalAnglePhase q.2)).1 = B :=
    congrArg Prod.fst hG
  have hBmem : B ∈ canonicalChartDomain d := by
    rw [← hfst]
    exact hzsource.1
  have hAset : {r : CanonicalAmbientCoords d | r.1 ∈ canonicalChartDomain d} ∈
      𝓝 (B, φ, (0 : HermitianCoords d)) :=
    (isOpen_canonicalChartDomain d).preimage continuous_fst |>.mem_nhds hBmem
  have hAevent := hcontT.eventually hAset
  have hφmem : φ ∈ canonicalAngleInterior d := by
    have hsnd : canonicalPhaseAngles
        (canonicalSourceLeftTransition R (q.1, canonicalAnglePhase q.2)).2 = φ :=
      congrArg Prod.snd hG
    rw [← hsnd]
    exact canonicalAngleLeftTransition_mem_interior hq
  have hφset : {r : CanonicalAmbientCoords d | r.2.1 ∈ canonicalAngleInterior d} ∈
      𝓝 (B, φ, (0 : HermitianCoords d)) :=
    (isOpen_canonicalAngleInterior d).preimage continuous_snd.fst |>.mem_nhds hφmem
  have hφevent := hcontT.eventually hφset
  filter_upwards [mem_nhdsWithin_of_mem_nhds hFt, mem_nhdsWithin_of_mem_nhds hnorm,
    mem_nhdsWithin_of_mem_nhds hAevent, mem_nhdsWithin_of_mem_nhds hφevent,
    self_mem_nhdsWithin] with r hrt hrn hra hrφ hr
  let x : CanonicalAmbientCoords d := canonicalAmbientLeftInverseTransition R hB φ r
  let z : OffDiagonalCoords d × DiagonalPhase d :=
    canonicalSourceLeftTransition R (r.1, canonicalAnglePhase r.2)
  have hx : canonicalAmbientMap x =
      (R : CMatrix d) * canonicalAmbientMap (canonicalTangentToAmbientCLM d r) :=
    (canonicalAmbientLocalChartAt hB φ).right_inv hrt
  have hFunit : (R : CMatrix d) * canonicalAmbientMap (canonicalTangentToAmbientCLM d r) ∈
      unitary (CMatrix d) := by
    apply (unitary (CMatrix d)).mul_mem R.property
    simpa only [canonicalTangentToAmbientCLM_apply, canonicalAmbientMap_sectionPhase] using
      (canonicalSectionPhaseForward (r.1, canonicalAnglePhase r.2)).property
  have hxK : x.2.2 = 0 :=
    canonicalHermitianCoords_eq_zero_of_mem_unitary
      (canonicalHermitianFactor_mem_unitary_of_ambient hx hFunit) hrn
  have hxeq : (x.1, x.2.1, (0 : HermitianCoords d)) = x :=
    Prod.ext rfl (Prod.ext rfl hxK.symm)
  have hrOverlap : (r.1, canonicalAnglePhase r.2) ∈ canonicalLeftOverlapSource R :=
    canonicalAngleLeftTransition_overlap hr
  have hchart : canonicalSectionPhaseChart d (x.1, canonicalAnglePhase x.2.1) =
      R * canonicalSectionPhaseForward (r.1, canonicalAnglePhase r.2) := by
    apply Subtype.ext
    calc
      (canonicalSectionPhaseChart d (x.1, canonicalAnglePhase x.2.1) : CMatrix d) =
          canonicalAmbientMap (x.1, x.2.1, (0 : HermitianCoords d)) :=
        (canonicalAmbientMap_sectionPhase x.1 x.2.1).symm
      _ = canonicalAmbientMap x := by rw [hxeq]
      _ = (R : CMatrix d) * canonicalAmbientMap (canonicalTangentToAmbientCLM d r) := hx
      _ = (R * canonicalSectionPhaseForward (r.1, canonicalAnglePhase r.2) : MatrixUnitary d) := by
        change (R : CMatrix d) * canonicalAmbientMap (r.1, r.2, (0 : HermitianCoords d)) =
          (R : CMatrix d) *
            (canonicalSectionPhaseForward (r.1, canonicalAnglePhase r.2) : CMatrix d)
        rw [canonicalAmbientMap_sectionPhase]
  have hxsource : (x.1, canonicalAnglePhase x.2.1) ∈ (canonicalSectionPhaseChart d).source := by
    rw [canonicalSectionPhaseChart_source]
    exact ⟨hra, Set.mem_univ _⟩
  have hcoords : (x.1, canonicalAnglePhase x.2.1) = z := by
    apply (canonicalSectionPhaseChart d).injOn hxsource
      (canonicalSourceLeftTransition_mem_source hrOverlap)
    exact hchart.trans (canonicalSectionPhaseChart_sourceLeftTransition hrOverlap).symm
  change (z.1, canonicalPhaseAngles z.2) = (x.1, x.2.1)
  apply Prod.ext
  · exact (congrArg Prod.fst hcoords).symm
  · apply canonicalAnglePhase_injOn_fundamentalDomain
    · exact canonicalPhaseAngles_mem_fundamentalDomain _
    · exact canonicalAngleInterior_subset_fundamentalDomain d hrφ
    · rw [canonicalAnglePhase_phaseAngles]
      exact (congrArg Prod.snd hcoords).symm

/-- The genuine source transition is differentiable in angle coordinates, with
the explicit inverse-IFT derivative. -/
theorem hasFDerivWithinAt_canonicalAngleLeftTransition {d : ℕ} (R : MatrixUnitary d)
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R)
    {A : OffDiagonalCoords d} (hA : (offdiagDexpT A).det ≠ 0) (hAq : A = q.1)
    {B : OffDiagonalCoords d} (hB : (offdiagDexpT B).det ≠ 0) {φ : Fin d → ℝ}
    (hG : canonicalAngleLeftTransition R q = (B, φ)) :
    HasFDerivWithinAt (canonicalAngleLeftTransition R)
      (canonicalAngleLeftTransitionModelDeriv R hA q.2 hB φ)
      (canonicalAngleLeftTransitionDomain R) q := by
  subst A
  have hcenter := canonicalAngleLeftTransition_ambient_center R hq hG
  have hmodel := hasFDerivAt_canonicalAngleLeftTransitionModel R hA q.2 hB φ hcenter
  have heq := canonicalAngleLeftTransition_eventuallyEq_model R hq hA rfl hB hG
  exact hmodel.hasFDerivWithinAt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hq)

/-- Equal-dimensional change of variables with a density that satisfies the
transition cocycle. -/
theorem measureMap_withDensity_of_jacobian_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : Set.InjOn f s)
    (w : E → ℝ≥0∞) (hw : ∀ x ∈ s, ENNReal.ofReal |(f' x).det| * w (f x) = w x) :
    Measure.map f ((μ.restrict s).withDensity w) =
      (μ.withDensity w).restrict (f '' s) := by
  have hcont : ContinuousOn f s :=
    fun x hx => (hf' x hx).differentiableWithinAt.continuousWithinAt
  have h'f : AEMeasurable f (μ.restrict s) := hcont.aemeasurable hs
  have hpre (t : Set E) (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
    have hm : MeasurableSet ((s.domRestrict f) ⁻¹' t) :=
      (continuousOn_iff_continuous_domRestrict.1 hcont).measurable ht
    have him := MeasurableSet.subtype_image hs hm
    have hset : Subtype.val '' ((s.domRestrict f) ⁻¹' t) = s ∩ f ⁻¹' t := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · intro hx
        exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    rwa [hset] at him
  have h''f : AEMeasurable f ((μ.restrict s).withDensity w) :=
    h'f.mono_ac (withDensity_absolutelyContinuous _ _)
  apply Measure.ext fun t ht => ?_
  have h't : NullMeasurableSet (f ⁻¹' t) (μ.restrict s) := h'f.nullMeasurableSet_preimage ht
  have him : MeasurableSet (f '' s) := measurable_image_of_fderivWithin hs hf' hf
  rw [Measure.map_apply_of_aemeasurable h''f ht, withDensity_apply₀ _ h't,
    restrict_withDensity him w, withDensity_apply _ ht, Measure.restrict_restrict ht,
    Measure.restrict_restrict₀ h't, Set.inter_comm t (f '' s),
    Set.inter_comm (f ⁻¹' t) s]
  have himage : f '' (s ∩ f ⁻¹' t) = (f '' s) ∩ t := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxs, hxt⟩, rfl⟩
      exact ⟨⟨x, hxs, rfl⟩, hxt⟩
    · rintro ⟨⟨x, hxs, hxy⟩, hyt⟩
      refine ⟨x, ⟨hxs, ?_⟩, hxy⟩
      change f x ∈ t
      simpa only [hxy] using hyt
  have hderiv : ∀ x ∈ s ∩ f ⁻¹' t,
      HasFDerivWithinAt f (f' x) (s ∩ f ⁻¹' t) x := by
    intro x hx
    exact (hf' x hx.1).mono Set.inter_subset_left
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    (hpre t ht) hderiv (hf.mono Set.inter_subset_left) w
  rw [himage] at hchange
  calc
    (∫⁻ x in s ∩ f ⁻¹' t, w x ∂μ) =
        ∫⁻ x in s ∩ f ⁻¹' t, ENNReal.ofReal |(f' x).det| * w (f x) ∂μ := by
      apply setLIntegral_congr_fun (hpre t ht)
      intro x hx
      exact (hw x hx.1).symm
    _ = ∫⁻ y in (f '' s) ∩ t, w y ∂μ := hchange.symm

theorem canonicalAngleLeftTransition_input_mem_chartDomain {d : ℕ} {R : MatrixUnitary d}
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R) :
    q.1 ∈ canonicalChartDomain d := by
  have h := (canonicalAngleLeftTransition_overlap hq).1
  rw [canonicalSectionPhaseChart_source] at h
  exact h.1

theorem canonicalAngleLeftTransition_output_mem_chartDomain {d : ℕ} {R : MatrixUnitary d}
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R) :
    (canonicalAngleLeftTransition R q).1 ∈ canonicalChartDomain d := by
  have h := canonicalSourceLeftTransition_mem_source (canonicalAngleLeftTransition_overlap hq)
  rw [canonicalSectionPhaseChart_source] at h
  exact h.1

/-- The explicit derivative, defaulting to zero off the smooth angle-box
region. -/
noncomputable def canonicalAngleLeftTransitionDeriv {d : ℕ} (R : MatrixUnitary d)
    (q : CanonicalTangentCoords d) : CanonicalTangentCoords d →L[ℝ] CanonicalTangentCoords d := by
  classical
  exact if hq : q ∈ canonicalAngleLeftTransitionDomain R then
    canonicalAngleLeftTransitionModelDeriv R
      (det_offdiagDexpT_ne_zero_of_mem_chartDomain
        (canonicalAngleLeftTransition_input_mem_chartDomain hq)) q.2
      (det_offdiagDexpT_ne_zero_of_mem_chartDomain
        (canonicalAngleLeftTransition_output_mem_chartDomain hq))
      (canonicalAngleLeftTransition R q).2
  else 0

theorem hasFDerivWithinAt_canonicalAngleLeftTransitionDeriv {d : ℕ} (R : MatrixUnitary d)
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R) :
    HasFDerivWithinAt (canonicalAngleLeftTransition R) (canonicalAngleLeftTransitionDeriv R q)
      (canonicalAngleLeftTransitionDomain R) q := by
  rw [canonicalAngleLeftTransitionDeriv, dite_eq_left hq]
  exact hasFDerivWithinAt_canonicalAngleLeftTransition R hq
    (det_offdiagDexpT_ne_zero_of_mem_chartDomain
      (canonicalAngleLeftTransition_input_mem_chartDomain hq)) rfl
    (det_offdiagDexpT_ne_zero_of_mem_chartDomain
      (canonicalAngleLeftTransition_output_mem_chartDomain hq))
    (Prod.eta (canonicalAngleLeftTransition R q)).symm

theorem abs_det_canonicalAngleLeftTransitionDeriv {d : ℕ} (R : MatrixUnitary d)
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R) :
    |(canonicalAngleLeftTransitionDeriv R q).det| =
      |(offdiagDexpT q.1).det| /
        |(offdiagDexpT (canonicalAngleLeftTransition R q).1).det| := by
  rw [canonicalAngleLeftTransitionDeriv, dite_eq_left hq]
  exact abs_det_canonicalAngleLeftTransitionModelDeriv R
    (det_offdiagDexpT_ne_zero_of_mem_chartDomain
      (canonicalAngleLeftTransition_input_mem_chartDomain hq)) q.2
    (det_offdiagDexpT_ne_zero_of_mem_chartDomain
      (canonicalAngleLeftTransition_output_mem_chartDomain hq))
    (canonicalAngleLeftTransition R q).2
    (canonicalAngleLeftTransition_ambient_center R hq
      (Prod.eta (canonicalAngleLeftTransition R q)).symm)

/-- The weighted volume on the product of the canonical section domain and
real-angle space. -/
noncomputable def canonicalAngleWeightedVolume (d : ℕ) :
    Measure (CanonicalTangentCoords d) :=
  (canonicalWeightedVolume (canonicalChartDomain d)).prod volume

theorem canonicalAngleLeftTransitionDomain_subset_source {d : ℕ} (R : MatrixUnitary d) :
    canonicalAngleLeftTransitionDomain R ⊆
      canonicalChartDomain d ×ˢ (Set.univ : Set (Fin d → ℝ)) := by
  intro q hq
  exact ⟨canonicalAngleLeftTransition_input_mem_chartDomain hq, Set.mem_univ _⟩

theorem canonicalAngleLeftTransition_image_subset_source {d : ℕ} (R : MatrixUnitary d) :
    canonicalAngleLeftTransition R '' canonicalAngleLeftTransitionDomain R ⊆
      canonicalChartDomain d ×ˢ (Set.univ : Set (Fin d → ℝ)) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨canonicalAngleLeftTransition_output_mem_chartDomain hq, Set.mem_univ _⟩

theorem canonicalAngleWeightedVolume_restrict {d : ℕ}
    {s : Set (CanonicalTangentCoords d)} (hs : MeasurableSet s)
    (hsub : s ⊆ canonicalChartDomain d ×ˢ (Set.univ : Set (Fin d → ℝ))) :
    (canonicalAngleWeightedVolume d).restrict s =
      (((volume : Measure (OffDiagonalCoords d)).prod (volume : Measure (Fin d → ℝ))).withDensity
        (fun q => canonicalWeight q.1)).restrict s := by
  unfold canonicalAngleWeightedVolume canonicalWeightedVolume
  rw [prod_withDensity_left measurable_canonicalWeight,
    Measure.restrict_prod_eq_prod_univ, restrict_withDensity hs,
    restrict_withDensity hs, Measure.restrict_restrict hs,
    Set.inter_eq_left.mpr hsub]

theorem canonicalAngleLeftTransition_weighted_cocycle {d : ℕ} (R : MatrixUnitary d)
    {q : CanonicalTangentCoords d} (hq : q ∈ canonicalAngleLeftTransitionDomain R) :
    ENNReal.ofReal |(canonicalAngleLeftTransitionDeriv R q).det| *
        canonicalWeight (canonicalAngleLeftTransition R q).1 = canonicalWeight q.1 := by
  have hB := det_offdiagDexpT_ne_zero_of_mem_chartDomain
    (canonicalAngleLeftTransition_output_mem_chartDomain hq)
  have hreal : |(canonicalAngleLeftTransitionDeriv R q).det| *
      |(offdiagDexpT (canonicalAngleLeftTransition R q).1).det| =
        |(offdiagDexpT q.1).det| := by
    rw [abs_det_canonicalAngleLeftTransitionDeriv R hq]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr hB)
  have hof := congrArg ENNReal.ofReal hreal
  rw [ENNReal.ofReal_mul (abs_nonneg _)] at hof
  exact hof

/-- The canonical weighted volume is invariant under the genuine source
transition on the smooth angle-box region. -/
theorem canonicalAngleLeftTransition_map_weightedVolume {d : ℕ} (R : MatrixUnitary d) :
    Measure.map (canonicalAngleLeftTransition R)
      ((canonicalAngleWeightedVolume d).restrict (canonicalAngleLeftTransitionDomain R)) =
    (canonicalAngleWeightedVolume d).restrict
      (canonicalAngleLeftTransition R '' canonicalAngleLeftTransitionDomain R) := by
  have hD : MeasurableSet (canonicalAngleLeftTransitionDomain R) :=
    (isOpen_canonicalAngleLeftTransitionDomain R).measurableSet
  have him : MeasurableSet (canonicalAngleLeftTransition R '' canonicalAngleLeftTransitionDomain R) :=
    measurable_image_of_fderivWithin hD
      (fun _ hq => hasFDerivWithinAt_canonicalAngleLeftTransitionDeriv R hq)
      (canonicalAngleLeftTransition_injOn R)
  rw [canonicalAngleWeightedVolume_restrict hD
      (canonicalAngleLeftTransitionDomain_subset_source R),
    canonicalAngleWeightedVolume_restrict him
      (canonicalAngleLeftTransition_image_subset_source R),
    restrict_withDensity hD (fun q => canonicalWeight q.1)]
  exact measureMap_withDensity_of_jacobian_mul
    ((volume : Measure (OffDiagonalCoords d)).prod (volume : Measure (Fin d → ℝ))) hD
    (fun _ hq => hasFDerivWithinAt_canonicalAngleLeftTransitionDeriv R hq)
    (canonicalAngleLeftTransition_injOn R) (fun q => canonicalWeight q.1)
    (fun _ hq => canonicalAngleLeftTransition_weighted_cocycle R hq)


section CanonicalAngleNormalization

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The angle-induced Haar measure on `Circle`, before normalization. -/
noncomputable def canonicalCircleAngleMeasure : Measure Circle :=
  Measure.map AddCircle.homeomorphCircle' (volume : Measure (AddCircle (2 * Real.pi)))

noncomputable instance instIsFiniteMeasureCanonicalCircleAngleMeasure :
    IsFiniteMeasure canonicalCircleAngleMeasure :=
  Measure.isFiniteMeasure_map _ _

noncomputable instance instIsHaarMeasureCanonicalCircleAngleMeasure :
    Measure.IsHaarMeasure canonicalCircleAngleMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  toIsOpenPosMeasure := AddCircle.homeomorphCircle'.continuous.isOpenPosMeasure_map
    AddCircle.homeomorphCircle'.surjective
  toIsMulLeftInvariant := ⟨fun z => by
    let x : AddCircle (2 * Real.pi) := AddCircle.homeomorphCircle'.symm z
    have heq : (fun w : Circle => z * w) ∘ AddCircle.homeomorphCircle' =
        AddCircle.homeomorphCircle' ∘ (fun y : AddCircle (2 * Real.pi) => x + y) := by
      funext y
      change Real.Angle at x y
      change z * Real.Angle.toCircle y = Real.Angle.toCircle (x + y)
      rw [Real.Angle.toCircle_add]
      rw [show Real.Angle.toCircle x = z from AddCircle.homeomorphCircle'.apply_symm_apply z]
    rw [canonicalCircleAngleMeasure, Measure.map_map (measurable_const_mul z)
      AddCircle.homeomorphCircle'.continuous.measurable, heq,
      ← Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable (measurable_const_add x),
      map_add_left_eq_self]⟩

theorem canonicalCircleAngleMeasure_univ :
    canonicalCircleAngleMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [canonicalCircleAngleMeasure, Measure.map_apply]
  · simp
  · exact AddCircle.homeomorphCircle'.continuous.measurable
  · exact MeasurableSet.univ

/-- The normalized angle-induced probability Haar measure on `Circle`. -/
noncomputable def canonicalCircleAngleProbability : Measure Circle :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • canonicalCircleAngleMeasure

private theorem canonicalCircleAngleConstant_ne_zero : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
  ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
private theorem canonicalCircleAngleConstant_ne_top : ENNReal.ofReal (2 * Real.pi) ≠ ∞ :=
  ENNReal.ofReal_ne_top

noncomputable instance instIsHaarMeasureCanonicalCircleAngleProbability :
    Measure.IsHaarMeasure canonicalCircleAngleProbability := by
  exact Measure.IsHaarMeasure.smul canonicalCircleAngleMeasure
    (ENNReal.inv_ne_zero.mpr canonicalCircleAngleConstant_ne_top)
    (ENNReal.inv_ne_top.mpr canonicalCircleAngleConstant_ne_zero)

noncomputable instance instIsProbabilityMeasureCanonicalCircleAngleProbability :
    IsProbabilityMeasure canonicalCircleAngleProbability where
  measure_univ := by
    rw [canonicalCircleAngleProbability, smul_apply, canonicalCircleAngleMeasure_univ]
    exact ENNReal.inv_mul_cancel canonicalCircleAngleConstant_ne_zero canonicalCircleAngleConstant_ne_top

theorem canonicalCircleAngleProbability_eq_circleHaar : canonicalCircleAngleProbability = circleHaar :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem canonicalCircleAngleMeasure_eq :
    canonicalCircleAngleMeasure = ENNReal.ofReal (2 * Real.pi) • circleHaar := by
  calc
    canonicalCircleAngleMeasure = ENNReal.ofReal (2 * Real.pi) • canonicalCircleAngleProbability := by
      rw [canonicalCircleAngleProbability, smul_smul,
        ENNReal.mul_inv_cancel canonicalCircleAngleConstant_ne_zero canonicalCircleAngleConstant_ne_top,
        one_smul]
    _ = _ := by rw [canonicalCircleAngleProbability_eq_circleHaar]

theorem diagonalPhaseHaar_eq_pi_circleHaar (d : ℕ) :
    diagonalPhaseHaar d = Measure.pi (fun _ : Fin d => circleHaar) := by
  symm
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The fundamental angle interval carries `2π` times normalized circle Haar. -/
theorem map_circleExp_restrict_principalInterval :
    Measure.map Circle.exp (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) =
      ENNReal.ofReal (2 * Real.pi) • circleHaar := by
  have hmk := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have he : MeasurePreserving AddCircle.homeomorphCircle'
      (volume : Measure (AddCircle (2 * Real.pi))) canonicalCircleAngleMeasure :=
    ⟨AddCircle.homeomorphCircle'.continuous.measurable, rfl⟩
  have hcomp := he.comp hmk
  have heq : AddCircle.homeomorphCircle' ∘
      (fun y : ℝ => (y : AddCircle (2 * Real.pi))) = Circle.exp := by
    funext y
    rfl
  rw [heq] at hcomp
  convert hcomp.map_eq using 2
  · congr 2
    ring
  · exact canonicalCircleAngleMeasure_eq.symm

end CanonicalAngleNormalization

theorem measure_pi_fin_const_smul (d : ℕ) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (μ : Measure Circle) [IsFiniteMeasure μ] :
    Measure.pi (fun _ : Fin d => c • μ) = (c ^ d) • Measure.pi (fun _ : Fin d => μ) := by
  let _ : IsFiniteMeasure (c • μ) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  apply Measure.pi_eq
  intro s hs
  rw [smul_apply, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Real-angle Lebesgue measure on the principal fundamental domain maps to
`(2π)^d` times normalized diagonal-phase Haar measure. -/
theorem map_canonicalAnglePhase_fundamentalDomain (d : ℕ) :
    Measure.map (canonicalAnglePhase (d := d))
      ((volume : Measure (Fin d → ℝ)).restrict (canonicalAngleFundamentalDomain d)) =
      (ENNReal.ofReal (2 * Real.pi)) ^ d • diagonalPhaseHaar d := by
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasure (c • circleHaar) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have hp := measurePreserving_pi
    (fun _ : Fin d => volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    (fun _ : Fin d => c • circleHaar)
    (fun _ => (show MeasurePreserving Circle.exp
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (c • circleHaar) from
      ⟨Circle.exp.continuous.measurable, map_circleExp_restrict_principalInterval⟩))
  rw [diagonalPhaseHaar_eq_pi_circleHaar, ← measure_pi_fin_const_smul d c hc circleHaar]
  rw [← hp.map_eq]
  congr 1
  rw [volume_pi, canonicalAngleFundamentalDomain, Measure.restrict_pi_pi]

/-- The product source measure on the canonical section--phase source. -/
noncomputable def canonicalSourceMeasure (d : ℕ) :
    Measure (OffDiagonalCoords d × DiagonalPhase d) :=
  (canonicalWeightedVolume (canonicalChartDomain d)).prod (diagonalPhaseHaar d)

/-- Right multiplication of the phase coordinate, leaving the section coordinate unchanged. -/
def canonicalRightPhase {d : ℕ} (r : DiagonalPhase d) :
    OffDiagonalCoords d × DiagonalPhase d → OffDiagonalCoords d × DiagonalPhase d :=
  fun p => (p.1, p.2 * r)

@[simp] theorem canonicalRightPhase_fst {d : ℕ} (r : DiagonalPhase d)
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    (canonicalRightPhase r p).1 = p.1 := rfl

@[simp] theorem canonicalRightPhase_snd {d : ℕ} (r : DiagonalPhase d)
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    (canonicalRightPhase r p).2 = p.2 * r := rfl

theorem measurable_canonicalRightPhase {d : ℕ} (r : DiagonalPhase d) :
    Measurable (canonicalRightPhase r (d := d)) :=
  measurable_fst.prodMk (measurable_snd.mul measurable_const)

theorem canonicalRightPhase_mem_overlap {d : ℕ} {R : MatrixUnitary d} {r : DiagonalPhase d}
    {p : OffDiagonalCoords d × DiagonalPhase d}
    (hp : p ∈ canonicalLeftOverlapSource R) :
    canonicalRightPhase r p ∈ canonicalLeftOverlapSource R := by
  constructor
  · have hp0 := hp.1
    rw [canonicalSectionPhaseChart_source] at hp0 ⊢
    exact ⟨hp0.1, Set.mem_univ _⟩
  · have htarget := canonicalSectionPhaseChart_target_phase_invariant hp.2 r
    change (R * canonicalSectionPhaseForward p) * diagonalPhaseMatrix r ∈
      (canonicalSectionPhaseChart d).target at htarget
    change R * canonicalSectionPhaseForward (canonicalRightPhase r p) ∈
      (canonicalSectionPhaseChart d).target
    change R * (offdiagSpectralUnitary p.1 * diagonalPhaseMatrix (p.2 * r)) ∈
      (canonicalSectionPhaseChart d).target
    rw [diagonalPhaseMatrix_mul_canonical]
    simpa only [canonicalSectionPhaseForward, mul_assoc] using htarget

theorem canonicalRightPhase_mem_overlap_iff {d : ℕ} {R : MatrixUnitary d} {r : DiagonalPhase d}
    {p : OffDiagonalCoords d × DiagonalPhase d} :
    canonicalRightPhase r p ∈ canonicalLeftOverlapSource R ↔
      p ∈ canonicalLeftOverlapSource R := by
  constructor
  · intro hp
    have h := canonicalRightPhase_mem_overlap (R := R) (r := r⁻¹) hp
    simpa [canonicalRightPhase, mul_assoc] using h
  · exact canonicalRightPhase_mem_overlap

@[simp] theorem canonicalSectionPhaseForward_rightPhase {d : ℕ}
    (A : OffDiagonalCoords d) (s r : DiagonalPhase d) :
    canonicalSectionPhaseForward (canonicalRightPhase r (A, s)) =
      canonicalSectionPhaseForward (A, s) * diagonalPhaseMatrix r := by
  change offdiagSpectralUnitary A * diagonalPhaseMatrix (s * r) = _
  rw [diagonalPhaseMatrix_mul_canonical]
  simp only [canonicalSectionPhaseForward, mul_assoc]

theorem canonicalSourceTransition_rightPhase {d : ℕ} {R : MatrixUnitary d} {r : DiagonalPhase d}
    {p : OffDiagonalCoords d × DiagonalPhase d}
    (hp : p ∈ canonicalLeftOverlapSource R) :
    canonicalSourceLeftTransition R (canonicalRightPhase r p) =
      canonicalRightPhase r (canonicalSourceLeftTransition R p) := by
  have hrp := canonicalRightPhase_mem_overlap (R := R) (r := r) hp
  have hleft := canonicalSourceLeftTransition_mem_source hrp
  have hA : (canonicalSourceLeftTransition R p).1 ∈ canonicalChartDomain d := by
    have h := canonicalSourceLeftTransition_mem_source hp
    rw [canonicalSectionPhaseChart_source] at h
    exact h.1
  have hright : canonicalRightPhase r (canonicalSourceLeftTransition R p) ∈
      (canonicalSectionPhaseChart d).source := by
    rw [canonicalSectionPhaseChart_source]
    exact ⟨hA, Set.mem_univ _⟩
  apply (canonicalSectionPhaseChart d).injOn hleft hright
  rw [canonicalSectionPhaseChart_sourceLeftTransition hrp]
  change R * canonicalSectionPhaseForward (canonicalRightPhase r p) =
    canonicalSectionPhaseForward (canonicalRightPhase r (canonicalSourceLeftTransition R p))
  rw [canonicalSectionPhaseForward_rightPhase, canonicalSectionPhaseForward_rightPhase]
  have hf : canonicalSectionPhaseForward (canonicalSourceLeftTransition R p) =
      R * canonicalSectionPhaseForward p :=
    canonicalSectionPhaseChart_sourceLeftTransition hp
  rw [hf]
  simp only [mul_assoc]

theorem map_canonicalRightPhase_sourceMeasure {d : ℕ} (r : DiagonalPhase d) :
    Measure.map (canonicalRightPhase r (d := d)) (canonicalSourceMeasure d) = canonicalSourceMeasure d := by
  have h := Measure.map_prod_map
    (canonicalWeightedVolume (canonicalChartDomain d)) (diagonalPhaseHaar d)
    (f := id) (g := fun s : DiagonalPhase d => s * r)
    measurable_id (measurable_mul_const r)
  rw [Measure.map_id, map_mul_right_eq_self] at h
  have hfun : canonicalRightPhase r (d := d) =
      Prod.map id (fun s : DiagonalPhase d => s * r) := by
    funext p
    rfl
  rw [hfun]
  exact h.symm

/-- A fixed coordinate of the transitioned output phase, constrained to the genuine overlap. -/
def canonicalOutputLevel {d : ℕ} (R : MatrixUnitary d) (i : Fin d) (c : Circle) :
    Set (OffDiagonalCoords d × DiagonalPhase d) :=
  canonicalLeftOverlapSource R ∩
    {p | (canonicalSourceLeftTransition R p).2 i = c}

theorem measurableSet_canonicalOutputLevel {d : ℕ} (R : MatrixUnitary d) (i : Fin d) (c : Circle) :
    MeasurableSet (canonicalOutputLevel R i c) := by
  classical
  let U := canonicalLeftOverlapSource R
  let g : OffDiagonalCoords d × DiagonalPhase d → Circle :=
    U.piecewise (fun p => (canonicalSourceLeftTransition R p).2 i) (fun _ => 1)
  have hg : Measurable g := by
    apply ContinuousOn.measurable_piecewise _ continuousOn_const
      (isOpen_canonicalLeftOverlapSource R).measurableSet
    exact (((continuous_apply i).comp continuous_snd).comp_continuousOn
      (continuousOn_canonicalSourceLeftTransition R))
  have hset : canonicalOutputLevel R i c = U ∩ g ⁻¹' {c} := by
    ext p
    by_cases hp : p ∈ U <;> simp [canonicalOutputLevel, U, g, hp]
  rw [hset]
  exact (isOpen_canonicalLeftOverlapSource R).measurableSet.inter
    (hg (measurableSet_singleton c))

theorem canonicalOutputLevel_null {d : ℕ} (R : MatrixUnitary d) (i : Fin d) (c : Circle) :
    canonicalSourceMeasure d (canonicalOutputLevel R i c) = 0 := by
  let μ := canonicalSourceMeasure d
  let E : Circle → Set (OffDiagonalCoords d × DiagonalPhase d) := canonicalOutputLevel R i
  have hEmeas : ∀ z, MeasurableSet (E z) := fun z => measurableSet_canonicalOutputLevel R i z
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro z w hzw
    change Disjoint (E z) (E w)
    rw [Set.disjoint_left]
    intro p hpz hpw
    exact hzw (hpz.2.symm.trans hpw.2)
  have hEmeasure (z : Circle) : μ (E z) = μ (E 1) := by
    let r : DiagonalPhase d := Function.update 1 i z
    have hpre : canonicalRightPhase r ⁻¹' E z = E 1 := by
      ext p
      constructor
      · intro hp
        have hpU : p ∈ canonicalLeftOverlapSource R :=
          canonicalRightPhase_mem_overlap_iff.mp hp.1
        refine ⟨hpU, ?_⟩
        have heq := canonicalSourceTransition_rightPhase (R := R) (r := r) hpU
        have hlevel := hp.2
        change (canonicalSourceLeftTransition R (canonicalRightPhase r p)).2 i = z at hlevel
        rw [heq] at hlevel
        simp only [canonicalRightPhase_snd, Pi.mul_apply, r, Function.update_self] at hlevel
        apply mul_right_cancel (b := z)
        simpa using hlevel
      · intro hp
        have hpU : p ∈ canonicalLeftOverlapSource R := hp.1
        refine ⟨canonicalRightPhase_mem_overlap hpU, ?_⟩
        change (canonicalSourceLeftTransition R (canonicalRightPhase r p)).2 i = z
        rw [canonicalSourceTransition_rightPhase hpU]
        simp only [canonicalRightPhase_snd, Pi.mul_apply, r, Function.update_self]
        have hp1 : (canonicalSourceLeftTransition R p).2 i = 1 := hp.2
        rw [hp1, one_mul]
    calc
      μ (E z) = Measure.map (canonicalRightPhase r) μ (E z) := by
        rw [map_canonicalRightPhase_sourceMeasure]
      _ = μ (canonicalRightPhase r ⁻¹' E z) :=
        Measure.map_apply (measurable_canonicalRightPhase r) (hEmeas z)
      _ = μ (E 1) := by rw [hpre]
  let _ : IsFiniteMeasure (canonicalWeightedVolume (canonicalChartDomain d)) :=
    ⟨lt_top_iff_ne_top.mpr (canonicalWeightedVolume_chartDomain_univ_ne_top d)⟩
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, canonicalSourceMeasure]
    infer_instance
  let _ : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
    (Set.Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
  let _ : Infinite Circle := Circle.argEquiv.infinite_iff.mpr inferInstance
  by_contra hzero
  have h1 : μ (E 1) ≠ 0 := by rwa [← hEmeasure c]
  let z : ℕ → Circle := Infinite.natEmbedding Circle
  have hz : Function.Injective z := (Infinite.natEmbedding Circle).injective
  have hdisj : Pairwise (Function.onFun Disjoint (fun n => E (z n))) := by
    intro m n hmn
    exact hEdisj (fun h => hmn (hz h))
  have htop : μ (⋃ n, E (z n)) = ∞ := by
    rw [measure_iUnion hdisj (fun n => hEmeas (z n))]
    simp_rw [hEmeasure]
    exact ENNReal.tsum_const_eq_top_of_ne_zero h1
  exact (measure_ne_top μ (⋃ n, E (z n))) htop

/-- The phase torus with every coordinate away from the principal-angle cut. -/
def canonicalSmoothPhases (d : ℕ) : Set (DiagonalPhase d) :=
  Set.univ.pi fun _ : Fin d => Circle.centeredArc Real.pi

/-- The part of the source overlap on which both principal-angle lifts are smooth. -/
def canonicalSmoothOverlap {d : ℕ} (R : MatrixUnitary d) :
    Set (OffDiagonalCoords d × DiagonalPhase d) :=
  canonicalLeftOverlapSource R ∩ {p | p.2 ∈ canonicalSmoothPhases d} ∩
    canonicalSourceLeftTransition R ⁻¹' {p | p.2 ∈ canonicalSmoothPhases d}

/-- The product principal-angle parametrization of the source. -/
noncomputable def canonicalAngleSourceMap (d : ℕ) :
    CanonicalTangentCoords d → OffDiagonalCoords d × DiagonalPhase d :=
  fun q => (q.1, canonicalAnglePhase q.2)

/-- The principal-angle source box. -/
def canonicalAngleSourceFundamentalDomain (d : ℕ) : Set (CanonicalTangentCoords d) :=
  canonicalChartDomain d ×ˢ canonicalAngleFundamentalDomain d

theorem isOpen_canonicalSmoothPhases (d : ℕ) : IsOpen (canonicalSmoothPhases d) :=
  isOpen_set_pi Set.finite_univ fun _ _ => Circle.isOpen_centeredArc Real.pi

theorem isOpen_canonicalSmoothOverlap {d : ℕ} (R : MatrixUnitary d) :
    IsOpen (canonicalSmoothOverlap R) := by
  apply (continuousOn_canonicalSourceLeftTransition R).mono
    Set.inter_subset_left |>.isOpen_inter_preimage
  exact (isOpen_canonicalLeftOverlapSource R).inter
    ((isOpen_canonicalSmoothPhases d).preimage continuous_snd)
  exact (isOpen_canonicalSmoothPhases d).preimage continuous_snd

@[simp] theorem canonicalPhaseAngles_anglePhase {d : ℕ} {θ : Fin d → ℝ}
    (hθ : θ ∈ canonicalAngleFundamentalDomain d) :
    canonicalPhaseAngles (canonicalAnglePhase θ) = θ := by
  funext i
  exact Circle.arg_exp (hθ i (Set.mem_univ i)).1 (hθ i (Set.mem_univ i)).2

theorem canonicalPhaseAngles_mem_interior_iff {d : ℕ} {s : DiagonalPhase d} :
    canonicalPhaseAngles s ∈ canonicalAngleInterior d ↔ s ∈ canonicalSmoothPhases d := by
  constructor
  · intro h i _
    rw [Circle.mem_centeredArc le_rfl]
    exact abs_lt.mpr ⟨h i (Set.mem_univ i) |>.1, h i (Set.mem_univ i) |>.2⟩
  · intro h i _
    have hi := h i (Set.mem_univ i)
    rw [Circle.mem_centeredArc le_rfl] at hi
    exact ⟨neg_lt_of_abs_lt hi, lt_of_abs_lt hi⟩

theorem canonicalAngleSourceMap_image_domain {d : ℕ} (R : MatrixUnitary d) :
    canonicalAngleSourceMap d '' canonicalAngleLeftTransitionDomain R = canonicalSmoothOverlap R := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨hq.2.1, ?_⟩, hq.2.2⟩
    change canonicalAnglePhase q.2 ∈ canonicalSmoothPhases d
    rw [← canonicalPhaseAngles_mem_interior_iff,
      canonicalPhaseAngles_anglePhase (canonicalAngleInterior_subset_fundamentalDomain d hq.1)]
    exact hq.1
  · intro hp
    let q : CanonicalTangentCoords d := (p.1, canonicalPhaseAngles p.2)
    have hq : q ∈ canonicalAngleLeftTransitionDomain R := by
      refine ⟨canonicalPhaseAngles_mem_interior_iff.mpr hp.1.2, ?_⟩
      change (p.1, canonicalAnglePhase (canonicalPhaseAngles p.2)) ∈
        canonicalLeftOverlapSource R ∩
          canonicalSourceLeftTransition R ⁻¹' {p | p.2 ∈ canonicalSmoothPhases d}
      simpa only [canonicalAnglePhase_phaseAngles] using
        (show p ∈ canonicalLeftOverlapSource R ∩
          canonicalSourceLeftTransition R ⁻¹' {p | p.2 ∈ canonicalSmoothPhases d} from
            ⟨hp.1.1, hp.2⟩)
    refine ⟨q, hq, ?_⟩
    apply Prod.ext
    · rfl
    · exact canonicalAnglePhase_phaseAngles p.2

theorem measurable_canonicalAngleSourceMap (d : ℕ) : Measurable (canonicalAngleSourceMap d) :=
  measurable_fst.prodMk (continuous_canonicalAnglePhase.measurable.comp measurable_snd)

theorem canonicalAngleSourceMap_injOn (d : ℕ) :
    Set.InjOn (canonicalAngleSourceMap d) (canonicalAngleSourceFundamentalDomain d) := by
  intro q hq r hr h
  have hfst : q.1 = r.1 := congrArg (fun x => x.1) h
  have hsnd : q.2 = r.2 := by
    apply canonicalAnglePhase_injOn_fundamentalDomain hq.2 hr.2
    exact congrArg (fun x => x.2) h
  exact Prod.ext hfst hsnd

theorem canonicalAngleTransitionDomain_subset_fundamentalDomain {d : ℕ} (R : MatrixUnitary d) :
    canonicalAngleLeftTransitionDomain R ⊆ canonicalAngleSourceFundamentalDomain d := by
  intro q hq
  exact ⟨canonicalAngleLeftTransition_input_mem_chartDomain hq,
    canonicalAngleInterior_subset_fundamentalDomain d hq.1⟩

theorem canonicalSourceTransition_inverse {d : ℕ} {R : MatrixUnitary d}
    {p : OffDiagonalCoords d × DiagonalPhase d}
    (hp : p ∈ canonicalLeftOverlapSource R) :
    canonicalSourceLeftTransition R⁻¹ (canonicalSourceLeftTransition R p) = p := by
  have hf : canonicalSectionPhaseForward (canonicalSourceLeftTransition R p) =
      R * canonicalSectionPhaseForward p :=
    canonicalSectionPhaseChart_sourceLeftTransition hp
  change (canonicalSectionPhaseChart d).symm
    (R⁻¹ * canonicalSectionPhaseForward (canonicalSourceLeftTransition R p)) = p
  rw [hf, ← mul_assoc, inv_mul_cancel, one_mul]
  exact (canonicalSectionPhaseChart d).left_inv hp.1

theorem canonicalSourceTransition_inverse_image {d : ℕ} {R : MatrixUnitary d}
    {q : OffDiagonalCoords d × DiagonalPhase d}
    (hq : q ∈ canonicalLeftOverlapSource R⁻¹) :
    canonicalSourceLeftTransition R (canonicalSourceLeftTransition R⁻¹ q) = q := by
  simpa only [inv_inv] using canonicalSourceTransition_inverse (R := R⁻¹) hq

theorem canonicalSourceTransition_mem_inverse_overlap {d : ℕ} {R : MatrixUnitary d}
    {p : OffDiagonalCoords d × DiagonalPhase d}
    (hp : p ∈ canonicalLeftOverlapSource R) :
    canonicalSourceLeftTransition R p ∈ canonicalLeftOverlapSource R⁻¹ := by
  have hsource := canonicalSourceLeftTransition_mem_source hp
  refine ⟨hsource, ?_⟩
  have hf : canonicalSectionPhaseForward (canonicalSourceLeftTransition R p) =
      R * canonicalSectionPhaseForward p :=
    canonicalSectionPhaseChart_sourceLeftTransition hp
  change R⁻¹ * canonicalSectionPhaseForward (canonicalSourceLeftTransition R p) ∈
    (canonicalSectionPhaseChart d).target
  rw [hf, ← mul_assoc, inv_mul_cancel, one_mul]
  exact (canonicalSectionPhaseChart d).map_source hp.1

theorem canonicalSourceTransition_image_overlap {d : ℕ} (R : MatrixUnitary d) :
    canonicalSourceLeftTransition R '' canonicalLeftOverlapSource R =
      canonicalLeftOverlapSource R⁻¹ := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact canonicalSourceTransition_mem_inverse_overlap hp
  · intro hq
    refine ⟨canonicalSourceLeftTransition R⁻¹ q, ?_, canonicalSourceTransition_inverse_image hq⟩
    simpa only [inv_inv] using canonicalSourceTransition_mem_inverse_overlap (R := R⁻¹) hq

theorem canonicalSourceTransition_image_smoothOverlap {d : ℕ} (R : MatrixUnitary d) :
    canonicalSourceLeftTransition R '' canonicalSmoothOverlap R = canonicalSmoothOverlap R⁻¹ := by
  have hforward (R : MatrixUnitary d) :
      canonicalSourceLeftTransition R '' canonicalSmoothOverlap R ⊆ canonicalSmoothOverlap R⁻¹ := by
    rintro q ⟨p, hp, rfl⟩
    have hq := canonicalSourceTransition_mem_inverse_overlap hp.1.1
    refine ⟨⟨hq, hp.2⟩, ?_⟩
    change (canonicalSourceLeftTransition R⁻¹ (canonicalSourceLeftTransition R p)).2 ∈
      canonicalSmoothPhases d
    rw [canonicalSourceTransition_inverse hp.1.1]
    exact hp.1.2
  apply Set.Subset.antisymm (hforward R)
  intro q hq
  have hp : canonicalSourceLeftTransition R⁻¹ q ∈ canonicalSmoothOverlap R := by
    simpa only [inv_inv] using hforward R⁻¹ ⟨q, hq, rfl⟩
  exact ⟨canonicalSourceLeftTransition R⁻¹ q, hp, canonicalSourceTransition_inverse_image hq.1.1⟩

theorem canonicalSourceTransition_comp_angleSourceMap {d : ℕ} (R : MatrixUnitary d) :
    canonicalSourceLeftTransition R ∘ canonicalAngleSourceMap d =
      canonicalAngleSourceMap d ∘ canonicalAngleLeftTransition R := by
  funext q
  symm
  apply Prod.ext
  · rfl
  · exact canonicalAnglePhase_phaseAngles _

theorem canonicalAngleSourceMap_image_transitionDomain {d : ℕ} (R : MatrixUnitary d) :
    canonicalAngleSourceMap d '' (canonicalAngleLeftTransition R ''
      canonicalAngleLeftTransitionDomain R) =
    canonicalSourceLeftTransition R '' canonicalSmoothOverlap R := by
  rw [Set.image_image, ← canonicalAngleSourceMap_image_domain, Set.image_image]
  apply Set.image_congr
  intro q _
  exact (congrFun (canonicalSourceTransition_comp_angleSourceMap R) q).symm

theorem canonicalAngleTransitionImage_subset_fundamentalDomain {d : ℕ} (R : MatrixUnitary d) :
    canonicalAngleLeftTransition R '' canonicalAngleLeftTransitionDomain R ⊆
      canonicalAngleSourceFundamentalDomain d := by
  rintro q ⟨r, hr, rfl⟩
  exact ⟨canonicalAngleLeftTransition_output_mem_chartDomain hr,
    canonicalAngleInterior_subset_fundamentalDomain d
      (canonicalAngleLeftTransition_mem_interior hr)⟩

/-- The exact normalization carried by the principal angle coordinates. -/
noncomputable def canonicalAngleConstant (d : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * Real.pi)) ^ d

theorem canonicalAngleConstant_ne_zero (d : ℕ) : canonicalAngleConstant d ≠ 0 := by
  exact ENNReal.pow_ne_zero
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) d

theorem canonicalAngleConstant_ne_top (d : ℕ) : canonicalAngleConstant d ≠ ∞ :=
  ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem canonicalWeightedVolume_restrict_chartDomain {d : ℕ} :
    (canonicalWeightedVolume (canonicalChartDomain d)).restrict (canonicalChartDomain d) =
      canonicalWeightedVolume (canonicalChartDomain d) := by
  unfold canonicalWeightedVolume
  rw [restrict_withDensity (isOpen_canonicalChartDomain d).measurableSet,
    Measure.restrict_restrict (isOpen_canonicalChartDomain d).measurableSet,
    Set.inter_self]

theorem map_canonicalAngleSourceMap_fundamentalDomain (d : ℕ) :
    Measure.map (canonicalAngleSourceMap d)
      ((canonicalAngleWeightedVolume d).restrict (canonicalAngleSourceFundamentalDomain d)) =
    canonicalAngleConstant d • canonicalSourceMeasure d := by
  let _ : IsFiniteMeasure (canonicalWeightedVolume (canonicalChartDomain d)) :=
    ⟨lt_top_iff_ne_top.mpr (canonicalWeightedVolume_chartDomain_univ_ne_top d)⟩
  have hfun : canonicalAngleSourceMap d = Prod.map id (canonicalAnglePhase (d := d)) := by
    funext q
    rfl
  unfold canonicalAngleSourceFundamentalDomain canonicalAngleWeightedVolume canonicalSourceMeasure
  rw [← Measure.prod_restrict, canonicalWeightedVolume_restrict_chartDomain, hfun,
    ← Measure.map_prod_map _ _ measurable_id continuous_canonicalAnglePhase.measurable,
    Measure.map_id, map_canonicalAnglePhase_fundamentalDomain,
    Measure.prod_smul_right]
  rfl

theorem map_canonicalAngleSourceMap_restrict {d : ℕ}
    {S : Set (CanonicalTangentCoords d)} (_hS : MeasurableSet S)
    (hSsub : S ⊆ canonicalAngleSourceFundamentalDomain d)
    (himage : MeasurableSet (canonicalAngleSourceMap d '' S)) :
    Measure.map (canonicalAngleSourceMap d) ((canonicalAngleWeightedVolume d).restrict S) =
      canonicalAngleConstant d • (canonicalSourceMeasure d).restrict (canonicalAngleSourceMap d '' S) := by
  have hpre : MeasurableSet (canonicalAngleSourceMap d ⁻¹' (canonicalAngleSourceMap d '' S)) :=
    measurable_canonicalAngleSourceMap d himage
  have hset : canonicalAngleSourceMap d ⁻¹' (canonicalAngleSourceMap d '' S) ∩
      canonicalAngleSourceFundamentalDomain d = S := by
    ext q
    constructor
    · rintro ⟨⟨r, hrS, hqr⟩, hqF⟩
      have hqr' : q = r := canonicalAngleSourceMap_injOn d hqF (hSsub hrS) hqr.symm
      simpa only [hqr'] using hrS
    · intro hqS
      exact ⟨⟨q, hqS, rfl⟩, hSsub hqS⟩
  calc
    Measure.map (canonicalAngleSourceMap d) ((canonicalAngleWeightedVolume d).restrict S) =
        Measure.map (canonicalAngleSourceMap d)
          (((canonicalAngleWeightedVolume d).restrict (canonicalAngleSourceFundamentalDomain d)).restrict
            (canonicalAngleSourceMap d ⁻¹' (canonicalAngleSourceMap d '' S))) := by
      rw [Measure.restrict_restrict hpre, hset]
    _ = (Measure.map (canonicalAngleSourceMap d)
          ((canonicalAngleWeightedVolume d).restrict (canonicalAngleSourceFundamentalDomain d))).restrict
            (canonicalAngleSourceMap d '' S) :=
      (Measure.restrict_map (measurable_canonicalAngleSourceMap d) himage).symm
    _ = (canonicalAngleConstant d • canonicalSourceMeasure d).restrict
          (canonicalAngleSourceMap d '' S) := by rw [map_canonicalAngleSourceMap_fundamentalDomain]
    _ = canonicalAngleConstant d • (canonicalSourceMeasure d).restrict
          (canonicalAngleSourceMap d '' S) := Measure.restrict_smul _ _ _

theorem canonicalSourceLeftTransition_map_smoothOverlap {d : ℕ} (R : MatrixUnitary d) :
    Measure.map (canonicalSourceLeftTransition R)
      ((canonicalSourceMeasure d).restrict (canonicalSmoothOverlap R)) =
    (canonicalSourceMeasure d).restrict (canonicalSourceLeftTransition R '' canonicalSmoothOverlap R) := by
  let D := canonicalAngleLeftTransitionDomain R
  let T := canonicalAngleLeftTransition R '' D
  let E := canonicalAngleSourceMap d
  let μ := canonicalSourceMeasure d
  have hD : MeasurableSet D := (isOpen_canonicalAngleLeftTransitionDomain R).measurableSet
  have hT : MeasurableSet T := measurable_image_of_fderivWithin hD
    (fun _ hq => hasFDerivWithinAt_canonicalAngleLeftTransitionDeriv R hq)
    (canonicalAngleLeftTransition_injOn R)
  have hG : MeasurableSet (canonicalSmoothOverlap R) := (isOpen_canonicalSmoothOverlap R).measurableSet
  have hEDeq : E '' D = canonicalSmoothOverlap R := by
    dsimp [E, D]
    exact canonicalAngleSourceMap_image_domain R
  have hED : MeasurableSet (E '' D) := by rw [hEDeq]; exact hG
  have hET : MeasurableSet (E '' T) := by
    dsimp [E, T]
    rw [canonicalAngleSourceMap_image_transitionDomain, canonicalSourceTransition_image_smoothOverlap]
    exact (isOpen_canonicalSmoothOverlap R⁻¹).measurableSet
  have hDmap := map_canonicalAngleSourceMap_restrict hD
    (canonicalAngleTransitionDomain_subset_fundamentalDomain R) hED
  rw [hEDeq] at hDmap
  have hTmap := map_canonicalAngleSourceMap_restrict hT
    (canonicalAngleTransitionImage_subset_fundamentalDomain R) hET
  have hGU : canonicalSmoothOverlap R ⊆ canonicalLeftOverlapSource R :=
    Set.inter_subset_left.trans Set.inter_subset_left
  have hf : AEMeasurable (canonicalSourceLeftTransition R) (μ.restrict (canonicalSmoothOverlap R)) :=
    ((continuousOn_canonicalSourceLeftTransition R).mono hGU).aemeasurable hG
  have hfE : AEMeasurable (canonicalSourceLeftTransition R) (Measure.map E
      ((canonicalAngleWeightedVolume d).restrict D)) := by
    rw [hDmap]
    exact hf.smul_measure (canonicalAngleConstant d)
  have hfangle : AEMeasurable (canonicalAngleLeftTransition R)
      ((canonicalAngleWeightedVolume d).restrict D) := by
    apply ContinuousOn.aemeasurable _ hD
    intro q hq
    exact (hasFDerivWithinAt_canonicalAngleLeftTransitionDeriv R hq).continuousWithinAt
  have hcomp : canonicalSourceLeftTransition R ∘ E = E ∘ canonicalAngleLeftTransition R := by
    dsimp [E]
    exact canonicalSourceTransition_comp_angleSourceMap R
  have hscaled : canonicalAngleConstant d •
      Measure.map (canonicalSourceLeftTransition R) (μ.restrict (canonicalSmoothOverlap R)) =
      canonicalAngleConstant d • μ.restrict (canonicalSourceLeftTransition R '' canonicalSmoothOverlap R) := by
    calc
      canonicalAngleConstant d • Measure.map (canonicalSourceLeftTransition R)
          (μ.restrict (canonicalSmoothOverlap R)) =
          Measure.map (canonicalSourceLeftTransition R)
            (canonicalAngleConstant d • μ.restrict (canonicalSmoothOverlap R)) :=
        (Measure.map_smul _ hf).symm
      _ = Measure.map (canonicalSourceLeftTransition R)
          (Measure.map E ((canonicalAngleWeightedVolume d).restrict D)) := by rw [hDmap]
      _ = Measure.map (canonicalSourceLeftTransition R ∘ E)
          ((canonicalAngleWeightedVolume d).restrict D) :=
        hfE.map_map_of_aemeasurable (measurable_canonicalAngleSourceMap d).aemeasurable
      _ = Measure.map (E ∘ canonicalAngleLeftTransition R)
          ((canonicalAngleWeightedVolume d).restrict D) := by rw [hcomp]
      _ = Measure.map E (Measure.map (canonicalAngleLeftTransition R)
          ((canonicalAngleWeightedVolume d).restrict D)) :=
        (measurable_canonicalAngleSourceMap d).aemeasurable.map_map_of_aemeasurable hfangle |>.symm
      _ = Measure.map E ((canonicalAngleWeightedVolume d).restrict T) := by
        dsimp [T, D]
        rw [canonicalAngleLeftTransition_map_weightedVolume]
      _ = canonicalAngleConstant d • μ.restrict (E '' T) := hTmap
      _ = canonicalAngleConstant d •
          μ.restrict (canonicalSourceLeftTransition R '' canonicalSmoothOverlap R) := by
        dsimp [E, T]
        rw [canonicalAngleSourceMap_image_transitionDomain]
  have h := congrArg (fun m : Measure (OffDiagonalCoords d × DiagonalPhase d) =>
    (canonicalAngleConstant d)⁻¹ • m) hscaled
  simpa only [smul_smul, ENNReal.inv_mul_cancel (canonicalAngleConstant_ne_zero d)
    (canonicalAngleConstant_ne_top d), one_smul] using h

theorem canonical_eq_neg_one_of_notMem_centeredArc {z : Circle}
    (hz : z ∉ Circle.centeredArc Real.pi) : z = -1 := by
  rw [Circle.mem_centeredArc le_rfl] at hz
  have hlo := Complex.neg_pi_lt_arg (z : ℂ)
  have hhi := Complex.arg_le_pi (z : ℂ)
  have heq : Complex.arg (z : ℂ) = Real.pi := by
    by_contra hne
    have hlt : Complex.arg (z : ℂ) < Real.pi := lt_of_le_of_ne hhi hne
    exact hz (abs_lt.mpr ⟨hlo, hlt⟩)
  have hz' : Circle.exp (Complex.arg (z : ℂ)) = Circle.exp Real.pi :=
    congrArg Circle.exp heq
  rw [Circle.exp_arg] at hz'
  rw [hz']
  apply Subtype.ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem canonical_notMem_smoothPhases_iff {d : ℕ} {s : DiagonalPhase d} :
    s ∉ canonicalSmoothPhases d ↔ ∃ i, s i = -1 := by
  classical
  constructor
  · intro h
    by_contra hn
    push Not at hn
    apply h
    intro i _
    by_contra hi
    exact hn i (canonical_eq_neg_one_of_notMem_centeredArc hi)
  · rintro ⟨i, hi⟩ h
    have hmem := h i (Set.mem_univ i)
    rw [hi, Circle.mem_centeredArc le_rfl] at hmem
    simp [Complex.arg_neg_one] at hmem

theorem canonicalCircleHaar_singleton (z : Circle) : circleHaar {z} = 0 := by
  have hset : Circle.exp ⁻¹' {z} ∩ Set.Ioc (-Real.pi) Real.pi =
      {Complex.arg (z : ℂ)} := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      have hxz : Circle.exp x = z := hx
      have harg := congrArg (fun w : Circle => Complex.arg (w : ℂ)) hxz
      rw [Circle.arg_exp hxI.1 hxI.2] at harg
      exact harg
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨Circle.exp_arg z, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hzero : (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (Circle.exp ⁻¹' {z}) = 0 := by
    rw [Measure.restrict_apply
      (Circle.exp.continuous.measurable (measurableSet_singleton z)), hset, measure_singleton]
  have hmap := congrArg (fun μ : Measure Circle => μ {z}) map_circleExp_restrict_principalInterval
  rw [Measure.map_apply Circle.exp.continuous.measurable (measurableSet_singleton z),
    hzero, smul_apply, smul_eq_mul] at hmap
  have hprod : ENNReal.ofReal (2 * Real.pi) * circleHaar {z} = 0 := hmap.symm
  exact (mul_eq_zero.mp hprod).resolve_left
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))

theorem canonicalPhaseCoordinate_null {d : ℕ} (i : Fin d) (c : Circle) :
    canonicalSourceMeasure d {p | p.2 i = c} = 0 := by
  have hS : MeasurableSet ((fun s : DiagonalPhase d => s i) ⁻¹' {c}) :=
    (measurable_pi_apply i) (measurableSet_singleton c)
  calc
    canonicalSourceMeasure d {p | p.2 i = c} =
        Measure.map Prod.snd (canonicalSourceMeasure d) {s : DiagonalPhase d | s i = c} :=
      (Measure.map_apply measurable_snd hS).symm
    _ = 0 := by
      let _ : NullSingletonClass circleHaar := ⟨canonicalCircleHaar_singleton⟩
      rw [canonicalSourceMeasure, Measure.map_snd_prod, diagonalPhaseHaar_eq_pi_circleHaar,
        smul_apply, Measure.pi_hyperplane]
      simp

theorem canonicalInputLevel_null {d : ℕ} (R : MatrixUnitary d) (i : Fin d) (c : Circle) :
    canonicalSourceMeasure d (canonicalLeftOverlapSource R ∩ {p | p.2 i = c}) = 0 :=
  measure_mono_null Set.inter_subset_right (canonicalPhaseCoordinate_null i c)

theorem canonicalOverlap_ae_eq_smoothOverlap {d : ℕ} (R : MatrixUnitary d) :
    canonicalLeftOverlapSource R =ᵐ[canonicalSourceMeasure d] canonicalSmoothOverlap R := by
  let μ := canonicalSourceMeasure d
  let U := canonicalLeftOverlapSource R
  let G := canonicalSmoothOverlap R
  have hGU : G ⊆ U := Set.inter_subset_left.trans Set.inter_subset_left
  have hsub : U \ G ⊆
      (⋃ i, U ∩ {p | p.2 i = (-1 : Circle)}) ∪
      (⋃ i, canonicalOutputLevel R i (-1)) := by
    intro p hp
    have hpU : p ∈ U := hp.1
    by_cases hin : p.2 ∈ canonicalSmoothPhases d
    · have hout : (canonicalSourceLeftTransition R p).2 ∉ canonicalSmoothPhases d := by
        intro hout
        exact hp.2 ⟨⟨hpU, hin⟩, hout⟩
      obtain ⟨i, hi⟩ := canonical_notMem_smoothPhases_iff.mp hout
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hpU, hi⟩)
    · obtain ⟨i, hi⟩ := canonical_notMem_smoothPhases_iff.mp hin
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, hpU, hi⟩)
  have hnull : μ (U \ G) = 0 := by
    apply measure_mono_null hsub
    apply measure_union_null
    · exact measure_iUnion_null fun i => canonicalInputLevel_null R i (-1)
    · exact measure_iUnion_null fun i => canonicalOutputLevel_null R i (-1)
  apply ae_eq_set.mpr
  refine ⟨hnull, ?_⟩
  rw [sdiff_eq_empty.mpr hGU, measure_empty]

/-- The full source measure is invariant under the genuine coupled transition. -/
theorem canonicalSourceLeftTransition_map_sourceMeasure {d : ℕ} (R : MatrixUnitary d) :
    Measure.map (canonicalSourceLeftTransition R)
      (((canonicalWeightedVolume (canonicalChartDomain d)).prod (diagonalPhaseHaar d)).restrict
        (canonicalLeftOverlapSource R)) =
      (((canonicalWeightedVolume (canonicalChartDomain d)).prod (diagonalPhaseHaar d)).restrict
        (canonicalSourceLeftTransition R '' canonicalLeftOverlapSource R)) := by
  change Measure.map (canonicalSourceLeftTransition R)
    ((canonicalSourceMeasure d).restrict (canonicalLeftOverlapSource R)) =
    (canonicalSourceMeasure d).restrict (canonicalSourceLeftTransition R '' canonicalLeftOverlapSource R)
  calc
    Measure.map (canonicalSourceLeftTransition R)
        ((canonicalSourceMeasure d).restrict (canonicalLeftOverlapSource R)) =
        Measure.map (canonicalSourceLeftTransition R)
          ((canonicalSourceMeasure d).restrict (canonicalSmoothOverlap R)) := by
      rw [Measure.restrict_congr_set (canonicalOverlap_ae_eq_smoothOverlap R)]
    _ = (canonicalSourceMeasure d).restrict
          (canonicalSourceLeftTransition R '' canonicalSmoothOverlap R) :=
      canonicalSourceLeftTransition_map_smoothOverlap R
    _ = (canonicalSourceMeasure d).restrict (canonicalSmoothOverlap R⁻¹) := by
      rw [canonicalSourceTransition_image_smoothOverlap]
    _ = (canonicalSourceMeasure d).restrict (canonicalLeftOverlapSource R⁻¹) :=
      (Measure.restrict_congr_set (canonicalOverlap_ae_eq_smoothOverlap R⁻¹)).symm
    _ = (canonicalSourceMeasure d).restrict
          (canonicalSourceLeftTransition R '' canonicalLeftOverlapSource R) := by
      rw [canonicalSourceTransition_image_overlap]

theorem canonicalSourceMeasure_restrict_leftSource {d : ℕ} (V : MatrixUnitary d) :
    (canonicalSourceMeasure d).restrict (canonicalSectionPhaseLeftChart V).source = canonicalSourceMeasure d := by
  let _ : IsFiniteMeasure (canonicalWeightedVolume (canonicalChartDomain d)) :=
    ⟨lt_top_iff_ne_top.mpr (canonicalWeightedVolume_chartDomain_univ_ne_top d)⟩
  rw [canonicalSectionPhaseLeftChart_source,
    canonicalSourceMeasure, ← Measure.restrict_prod_eq_prod_univ,
    canonicalWeightedVolume_restrict_chartDomain]

theorem canonicalLeftChart_source_inter_preimage_intersection {d : ℕ} (W V : MatrixUnitary d) :
    (canonicalSectionPhaseLeftChart V).source ∩
      (canonicalSectionPhaseLeftChart V) ⁻¹'
        ((canonicalSectionPhaseLeftChart V).target ∩ (canonicalSectionPhaseLeftChart W).target) =
    canonicalLeftOverlapSource (W⁻¹ * V) := by
  ext p
  constructor
  · intro hp
    have hpsource : p ∈ (canonicalSectionPhaseChart d).source := hp.1
    refine ⟨hpsource, ?_⟩
    let q := (canonicalSectionPhaseLeftChart W).symm (canonicalSectionPhaseLeftChart V p)
    have hqsource : q ∈ (canonicalSectionPhaseLeftChart W).source :=
      (canonicalSectionPhaseLeftChart W).map_target hp.2.2
    have hround : canonicalSectionPhaseLeftChart W q = canonicalSectionPhaseLeftChart V p :=
      (canonicalSectionPhaseLeftChart W).right_inv hp.2.2
    have hmat : canonicalSectionPhaseForward q =
        (W⁻¹ * V) * canonicalSectionPhaseForward p := by
      apply mul_left_cancel (a := W)
      calc
        W * canonicalSectionPhaseForward q = canonicalSectionPhaseLeftChart W q := rfl
        _ = canonicalSectionPhaseLeftChart V p := hround
        _ = V * canonicalSectionPhaseForward p := rfl
        _ = W * ((W⁻¹ * V) * canonicalSectionPhaseForward p) := by
          simp only [mul_assoc, mul_inv_cancel_left]
    change (W⁻¹ * V) * canonicalSectionPhaseForward p ∈ (canonicalSectionPhaseChart d).target
    rw [← hmat]
    apply (canonicalSectionPhaseChart d).map_source
    exact hqsource
  · intro hp
    have hpsource : p ∈ (canonicalSectionPhaseLeftChart V).source := hp.1
    refine ⟨hpsource, (canonicalSectionPhaseLeftChart V).map_source hpsource, ?_⟩
    let q := canonicalSourceLeftTransition (W⁻¹ * V) p
    have hqsource : q ∈ (canonicalSectionPhaseLeftChart W).source :=
      canonicalSourceLeftTransition_mem_source hp
    have hmat : canonicalSectionPhaseForward q =
        (W⁻¹ * V) * canonicalSectionPhaseForward p :=
      canonicalSectionPhaseChart_sourceLeftTransition hp
    have hround : canonicalSectionPhaseLeftChart W q = canonicalSectionPhaseLeftChart V p := by
      change W * canonicalSectionPhaseForward q = V * canonicalSectionPhaseForward p
      rw [hmat]
      simp only [mul_assoc, mul_inv_cancel_left]
    rw [← hround]
    exact (canonicalSectionPhaseLeftChart W).map_source hqsource

theorem canonicalLeftChart_map_restrict_intersection {d : ℕ} (W V : MatrixUnitary d) :
    (Measure.map (canonicalSectionPhaseLeftChart V) (canonicalSourceMeasure d)).restrict
      ((canonicalSectionPhaseLeftChart V).target ∩ (canonicalSectionPhaseLeftChart W).target) =
    Measure.map (canonicalSectionPhaseLeftChart V)
      ((canonicalSourceMeasure d).restrict (canonicalLeftOverlapSource (W⁻¹ * V))) := by
  have hT : MeasurableSet ((canonicalSectionPhaseLeftChart V).target ∩
      (canonicalSectionPhaseLeftChart W).target) :=
    (canonicalSectionPhaseLeftChart_open_target V).measurableSet.inter
      (canonicalSectionPhaseLeftChart_open_target W).measurableSet
  calc
    (Measure.map (canonicalSectionPhaseLeftChart V) (canonicalSourceMeasure d)).restrict
        ((canonicalSectionPhaseLeftChart V).target ∩ (canonicalSectionPhaseLeftChart W).target) =
      (Measure.map (canonicalSectionPhaseLeftChart V)
        ((canonicalSourceMeasure d).restrict (canonicalSectionPhaseLeftChart V).source)).restrict
        ((canonicalSectionPhaseLeftChart V).target ∩ (canonicalSectionPhaseLeftChart W).target) := by
      rw [canonicalSourceMeasure_restrict_leftSource]
    _ = Measure.map (canonicalSectionPhaseLeftChart V)
        (((canonicalSourceMeasure d).restrict (canonicalSectionPhaseLeftChart V).source).restrict
          ((canonicalSectionPhaseLeftChart V) ⁻¹'
            ((canonicalSectionPhaseLeftChart V).target ∩
              (canonicalSectionPhaseLeftChart W).target))) :=
      Measure.restrict_map_of_aemeasurable
        (aemeasurable_canonicalSectionPhaseLeftChart V (canonicalSourceMeasure d)) hT
    _ = Measure.map (canonicalSectionPhaseLeftChart V)
        ((canonicalSourceMeasure d).restrict
          ((canonicalSectionPhaseLeftChart V).source ∩
            (canonicalSectionPhaseLeftChart V) ⁻¹'
              ((canonicalSectionPhaseLeftChart V).target ∩
                (canonicalSectionPhaseLeftChart W).target))) := by
      rw [Measure.restrict_restrict₀
        ((aemeasurable_canonicalSectionPhaseLeftChart V (canonicalSourceMeasure d)).nullMeasurable hT),
        Set.inter_comm]
    _ = Measure.map (canonicalSectionPhaseLeftChart V)
        ((canonicalSourceMeasure d).restrict (canonicalLeftOverlapSource (W⁻¹ * V))) := by
      rw [canonicalLeftChart_source_inter_preimage_intersection]

/-- The two left-translated chart pushforwards agree on their target intersection. -/
theorem canonicalLeftChart_map_target_intersection {d : ℕ} (W V : MatrixUnitary d) :
    (Measure.map (canonicalSectionPhaseLeftChart V)
      (((canonicalWeightedVolume (canonicalChartDomain d)).prod (diagonalPhaseHaar d)))).restrict
      ((canonicalSectionPhaseLeftChart V).target ∩ (canonicalSectionPhaseLeftChart W).target) =
    (Measure.map (canonicalSectionPhaseLeftChart W)
      (((canonicalWeightedVolume (canonicalChartDomain d)).prod (diagonalPhaseHaar d)))).restrict
      ((canonicalSectionPhaseLeftChart V).target ∩ (canonicalSectionPhaseLeftChart W).target) := by
  let R := W⁻¹ * V
  let U := canonicalLeftOverlapSource R
  let eV := canonicalSectionPhaseLeftChart V
  let eW := canonicalSectionPhaseLeftChart W
  have hU : MeasurableSet U := (isOpen_canonicalLeftOverlapSource R).measurableSet
  have hf : AEMeasurable (canonicalSourceLeftTransition R)
      ((canonicalSourceMeasure d).restrict U) :=
    (continuousOn_canonicalSourceLeftTransition R).aemeasurable hU
  have hsource := canonicalSourceLeftTransition_map_sourceMeasure R
  change Measure.map (canonicalSourceLeftTransition R) ((canonicalSourceMeasure d).restrict U) =
    (canonicalSourceMeasure d).restrict (canonicalSourceLeftTransition R '' U) at hsource
  have hRinv : R⁻¹ = V⁻¹ * W := by simp [R, mul_inv_rev]
  have htarget (p : OffDiagonalCoords d × DiagonalPhase d) (hp : p ∈ U) :
      canonicalSectionPhaseLeftChart V p ∈ (canonicalSectionPhaseLeftChart W).target := by
    have hp' : p ∈ (canonicalSectionPhaseLeftChart V).source ∩
        (canonicalSectionPhaseLeftChart V) ⁻¹'
          ((canonicalSectionPhaseLeftChart V).target ∩
            (canonicalSectionPhaseLeftChart W).target) := by
      rw [canonicalLeftChart_source_inter_preimage_intersection]
      exact hp
    exact hp'.2.2
  have heW : AEMeasurable (canonicalSectionPhaseLeftChart W)
      (Measure.map (canonicalSourceLeftTransition R) ((canonicalSourceMeasure d).restrict U)) := by
    rw [hsource, canonicalSourceTransition_image_overlap, hRinv]
    apply (aemeasurable_canonicalSectionPhaseLeftChart W (canonicalSourceMeasure d)).mono_measure
    apply Measure.restrict_mono _ le_rfl
    intro p hp
    exact hp.1
  change (Measure.map eV (canonicalSourceMeasure d)).restrict (eV.target ∩ eW.target) =
    (Measure.map eW (canonicalSourceMeasure d)).restrict (eV.target ∩ eW.target)
  calc
    (Measure.map eV (canonicalSourceMeasure d)).restrict (eV.target ∩ eW.target) =
        Measure.map eV ((canonicalSourceMeasure d).restrict U) :=
      canonicalLeftChart_map_restrict_intersection W V
    _ = Measure.map (eW ∘ canonicalSourceLeftTransition R)
        ((canonicalSourceMeasure d).restrict U) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem hU] with p hp
      change eV p = eW (canonicalSourceLeftTransition R p)
      calc
        eV p = eW (eW.symm (eV p)) := (eW.right_inv (htarget p hp)).symm
        _ = eW (canonicalSourceLeftTransition R p) := by
          rw [canonicalSectionPhaseLeftChart_overlap]
          congr 2
          simp [R, canonicalSectionPhaseForward, mul_assoc]
    _ = Measure.map eW (Measure.map (canonicalSourceLeftTransition R)
        ((canonicalSourceMeasure d).restrict U)) := heW.map_map_of_aemeasurable hf |>.symm
    _ = Measure.map eW ((canonicalSourceMeasure d).restrict (canonicalLeftOverlapSource R⁻¹)) := by
      rw [hsource, canonicalSourceTransition_image_overlap]
    _ = Measure.map eW ((canonicalSourceMeasure d).restrict (canonicalLeftOverlapSource (V⁻¹ * W))) := by
      rw [hRinv]
    _ = (Measure.map eW (canonicalSourceMeasure d)).restrict (eV.target ∩ eW.target) := by
      rw [Set.inter_comm]
      exact (canonicalLeftChart_map_restrict_intersection V W).symm
/-- A canonical chart pushforward, with its source restriction kept explicit. -/
noncomputable def canonicalChartMeasure {d : ℕ} (V : MatrixUnitary d) :
    Measure (MatrixUnitary d) :=
  Measure.map (canonicalSectionPhaseLeftChart V)
    ((canonicalSourceMeasure d).restrict (canonicalSectionPhaseLeftChart V).source)

theorem canonicalChartMeasure_eq_map {d : ℕ} (V : MatrixUnitary d) :
    canonicalChartMeasure V = Measure.map (canonicalSectionPhaseLeftChart V)
      (canonicalSourceMeasure d) := by
  rw [canonicalChartMeasure, canonicalSourceMeasure_restrict_leftSource]

theorem canonicalChartMeasure_apply {d : ℕ} (V : MatrixUnitary d)
    {s : Set (MatrixUnitary d)} (hs : MeasurableSet s) :
    canonicalChartMeasure V s = canonicalSourceMeasure d
      ((canonicalSectionPhaseLeftChart V).source ∩
        (canonicalSectionPhaseLeftChart V) ⁻¹' s) := by
  let e := canonicalSectionPhaseLeftChart V
  have hf : AEMeasurable e ((canonicalSourceMeasure d).restrict e.source) :=
    aemeasurable_canonicalSectionPhaseLeftChart V (canonicalSourceMeasure d)
  rw [canonicalChartMeasure, Measure.map_apply_of_aemeasurable hf hs,
    Measure.restrict_apply₀ (hf.nullMeasurable hs), Set.inter_comm]

theorem canonicalChartMeasure_restrict_target {d : ℕ} (V : MatrixUnitary d) :
    (canonicalChartMeasure V).restrict (canonicalSectionPhaseLeftChart V).target =
      canonicalChartMeasure V := by
  let e := canonicalSectionPhaseLeftChart V
  ext s hs
  rw [Measure.restrict_apply hs,
    canonicalChartMeasure_apply V (hs.inter (canonicalSectionPhaseLeftChart_open_target V).measurableSet),
    canonicalChartMeasure_apply V hs]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, hps, _⟩
    exact ⟨hp, hps⟩
  · rintro ⟨hp, hps⟩
    exact ⟨hp, hps, e.map_source hp⟩

theorem canonicalChartMeasure_target_intersection {d : ℕ} (W V : MatrixUnitary d) :
    (canonicalChartMeasure V).restrict
      ((canonicalSectionPhaseLeftChart V).target ∩ (canonicalSectionPhaseLeftChart W).target) =
    (canonicalChartMeasure W).restrict
      ((canonicalSectionPhaseLeftChart V).target ∩ (canonicalSectionPhaseLeftChart W).target) := by
  simpa only [canonicalChartMeasure_eq_map, canonicalSourceMeasure] using
    canonicalLeftChart_map_target_intersection W V

theorem canonicalChartMeasure_eq_on_intersection {d : ℕ} (W V : MatrixUnitary d)
    {s : Set (MatrixUnitary d)} (hs : MeasurableSet s)
    (hsV : s ⊆ (canonicalSectionPhaseLeftChart V).target)
    (hsW : s ⊆ (canonicalSectionPhaseLeftChart W).target) :
    canonicalChartMeasure V s = canonicalChartMeasure W s := by
  have h := congrArg (fun μ : Measure (MatrixUnitary d) => μ s)
    (canonicalChartMeasure_target_intersection W V)
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Set.inter_eq_left.mpr (Set.subset_inter hsV hsW)] at h
  exact h

/-- Evaluation against one measurable set can be refined by any finite measurable partition. -/
theorem measure_eq_sum_inter_of_partition {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : ι → Set α) (hPmeas : ∀ i, MeasurableSet (P i))
    (hPdisj : Pairwise (Function.onFun Disjoint P)) (hPcover : ⋃ i, P i = Set.univ)
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    μ s = ∑ i, μ (s ∩ P i) := by
  have h := Measure.restrict_iUnion (μ := μ) hPdisj hPmeas
  rw [hPcover, Measure.restrict_univ] at h
  have h' := congrArg (fun ν : Measure α => ν s) h
  simpa only [Measure.sum_apply _ hs, tsum_fintype, Measure.restrict_apply hs] using h'

/-- The measure assembled from chart pushforwards restricted to a finite partition. -/
noncomputable def canonicalGluedMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → MatrixUnitary d) (P : ι → Set (MatrixUnitary d)) :
    Measure (MatrixUnitary d) :=
  Measure.sum fun i => (canonicalChartMeasure (V i)).restrict (P i)

theorem canonicalGluedMeasure_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → MatrixUnitary d) (P : ι → Set (MatrixUnitary d))
    {s : Set (MatrixUnitary d)} (hs : MeasurableSet s) :
    canonicalGluedMeasure V P s = ∑ i, canonicalChartMeasure (V i) (s ∩ P i) := by
  rw [canonicalGluedMeasure, Measure.sum_apply _ hs, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.restrict_apply hs]

/-- Two finite chart partitions have the same glued measure, by their common refinement. -/
theorem canonicalGluedMeasure_partition_independent {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (V : ι → MatrixUnitary d) (P : ι → Set (MatrixUnitary d))
    (W : κ → MatrixUnitary d) (Q : κ → Set (MatrixUnitary d))
    (hPtarget : ∀ i, P i ⊆ (canonicalSectionPhaseLeftChart (V i)).target)
    (hPmeas : ∀ i, MeasurableSet (P i))
    (hPdisj : Pairwise (Function.onFun Disjoint P)) (hPcover : ⋃ i, P i = Set.univ)
    (hQtarget : ∀ j, Q j ⊆ (canonicalSectionPhaseLeftChart (W j)).target)
    (hQmeas : ∀ j, MeasurableSet (Q j))
    (hQdisj : Pairwise (Function.onFun Disjoint Q)) (hQcover : ⋃ j, Q j = Set.univ) :
    canonicalGluedMeasure V P = canonicalGluedMeasure W Q := by
  ext s hs
  rw [canonicalGluedMeasure_apply V P hs, canonicalGluedMeasure_apply W Q hs]
  calc
    (∑ i, canonicalChartMeasure (V i) (s ∩ P i)) =
        ∑ i, ∑ j, canonicalChartMeasure (V i) ((s ∩ P i) ∩ Q j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact measure_eq_sum_inter_of_partition Q hQmeas hQdisj hQcover _
        (hs.inter (hPmeas i))
    _ = ∑ i, ∑ j, canonicalChartMeasure (W j) ((s ∩ P i) ∩ Q j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact canonicalChartMeasure_eq_on_intersection (W j) (V i)
        ((hs.inter (hPmeas i)).inter (hQmeas j))
        (fun _ hx => hPtarget i hx.1.2) (fun _ hx => hQtarget j hx.2)
    _ = ∑ j, ∑ i, canonicalChartMeasure (W j) ((s ∩ P i) ∩ Q j) := Finset.sum_comm
    _ = ∑ j, ∑ i, canonicalChartMeasure (W j) ((s ∩ Q j) ∩ P i) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (canonicalChartMeasure (W j))
      ac_rfl
    _ = ∑ j, canonicalChartMeasure (W j) (s ∩ Q j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (measure_eq_sum_inter_of_partition P hPmeas hPdisj hPcover _
        (hs.inter (hQmeas j))).symm

/-- The canonical identity chart targets form an open cover of the compact unitary group. -/
theorem exists_finite_canonicalLeftCover (d : ℕ) :
    ∃ t : Finset (MatrixUnitary d),
      Set.univ ⊆ ⋃ V ∈ t, (canonicalSectionPhaseLeftChart V).target := by
  apply isCompact_univ.elim_finite_subcover
  · intro V
    exact canonicalSectionPhaseLeftChart_open_target V
  · intro U _
    exact Set.mem_iUnion.mpr ⟨U, mem_canonicalSectionPhaseLeftChart_target U⟩

/-- A fixed finite left-translate cover, chosen from the canonical identity target. -/
noncomputable def canonicalLeftCoverFinset (d : ℕ) : Finset (MatrixUnitary d) :=
  Classical.choose (exists_finite_canonicalLeftCover d)

theorem canonicalLeftCoverFinset_cover (d : ℕ) :
    Set.univ ⊆ ⋃ V ∈ canonicalLeftCoverFinset d,
      (canonicalSectionPhaseLeftChart V).target :=
  Classical.choose_spec (exists_finite_canonicalLeftCover d)

/-- An enumeration of the fixed finite cover. -/
noncomputable abbrev canonicalLeftCoverList (d : ℕ) : List (MatrixUnitary d) :=
  (canonicalLeftCoverFinset d).toList

abbrev CanonicalLeftCoverIndex (d : ℕ) := Fin (canonicalLeftCoverList d).length

noncomputable def canonicalLeftCoverUnitary {d : ℕ} (i : CanonicalLeftCoverIndex d) :
    MatrixUnitary d := (canonicalLeftCoverList d).get i

noncomputable def canonicalLeftCoverTarget {d : ℕ} (i : CanonicalLeftCoverIndex d) :
    Set (MatrixUnitary d) := (canonicalSectionPhaseLeftChart (canonicalLeftCoverUnitary i)).target

theorem iUnion_canonicalLeftCoverTarget (d : ℕ) :
    ⋃ i, canonicalLeftCoverTarget (d := d) i = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  intro U _
  have hU := canonicalLeftCoverFinset_cover d (Set.mem_univ U)
  rcases Set.mem_iUnion₂.mp hU with ⟨V, hV, hUV⟩
  obtain ⟨i, hi⟩ := List.get_of_mem (Finset.mem_toList.mpr hV)
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change U ∈ (canonicalSectionPhaseLeftChart ((canonicalLeftCoverList d).get i)).target
  rw [hi]
  exact hUV

/-- The measurable disjointification of the fixed finite open cover. -/
noncomputable def canonicalLeftCoverCell {d : ℕ} (i : CanonicalLeftCoverIndex d) :
    Set (MatrixUnitary d) := disjointed (canonicalLeftCoverTarget (d := d)) i

theorem canonicalLeftCoverCell_subset_target {d : ℕ} (i : CanonicalLeftCoverIndex d) :
    canonicalLeftCoverCell i ⊆
      (canonicalSectionPhaseLeftChart (canonicalLeftCoverUnitary i)).target :=
  disjointed_subset _ i

theorem measurableSet_canonicalLeftCoverCell {d : ℕ} (i : CanonicalLeftCoverIndex d) :
    MeasurableSet (canonicalLeftCoverCell i) := by
  unfold canonicalLeftCoverCell
  rw [disjointed_eq_inter_compl]
  exact (canonicalSectionPhaseLeftChart_open_target _).measurableSet.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (canonicalSectionPhaseLeftChart_open_target _).measurableSet.compl)

theorem disjoint_canonicalLeftCoverCell (d : ℕ) :
    Pairwise (Function.onFun Disjoint (canonicalLeftCoverCell (d := d))) :=
  disjoint_disjointed _

theorem iUnion_canonicalLeftCoverCell (d : ℕ) :
    ⋃ i, canonicalLeftCoverCell (d := d) i = Set.univ := by
  unfold canonicalLeftCoverCell
  rw [iUnion_disjointed]
  exact iUnion_canonicalLeftCoverTarget d

/-- The unnormalized invariant-volume candidate obtained by gluing the disjointified cover. -/
noncomputable def canonicalUnnormalizedHaar (d : ℕ) : Measure (MatrixUnitary d) :=
  canonicalGluedMeasure (canonicalLeftCoverUnitary (d := d)) (canonicalLeftCoverCell (d := d))

theorem canonicalGluedMeasure_restrict_target {d : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → MatrixUnitary d) (P : ι → Set (MatrixUnitary d))
    (hPtarget : ∀ i, P i ⊆ (canonicalSectionPhaseLeftChart (V i)).target)
    (hPmeas : ∀ i, MeasurableSet (P i))
    (hPdisj : Pairwise (Function.onFun Disjoint P)) (hPcover : ⋃ i, P i = Set.univ)
    (W : MatrixUnitary d) :
    (canonicalGluedMeasure V P).restrict (canonicalSectionPhaseLeftChart W).target =
      (canonicalChartMeasure W).restrict (canonicalSectionPhaseLeftChart W).target := by
  ext s hs
  have hTW := (canonicalSectionPhaseLeftChart_open_target W).measurableSet
  rw [Measure.restrict_apply hs, canonicalGluedMeasure_apply V P (hs.inter hTW)]
  calc
    (∑ j, canonicalChartMeasure (V j) ((s ∩ (canonicalSectionPhaseLeftChart W).target) ∩ P j)) =
        ∑ j, canonicalChartMeasure W
          ((s ∩ (canonicalSectionPhaseLeftChart W).target) ∩ P j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact canonicalChartMeasure_eq_on_intersection W (V j)
        ((hs.inter hTW).inter (hPmeas j))
        (fun _ hx => hPtarget j hx.2) (fun _ hx => hx.1.2)
    _ = canonicalChartMeasure W (s ∩ (canonicalSectionPhaseLeftChart W).target) :=
      (measure_eq_sum_inter_of_partition P hPmeas hPdisj hPcover _ (hs.inter hTW)).symm
    _ = (canonicalChartMeasure W).restrict
        (canonicalSectionPhaseLeftChart W).target s := (Measure.restrict_apply hs).symm

/-- Nonempty open subsets of the canonical source have positive weighted product mass. -/
theorem canonicalSourceMeasure_pos_of_isOpen {d : ℕ}
    {S : Set (OffDiagonalCoords d × DiagonalPhase d)} (hSopen : IsOpen S)
    (hSsub : S ⊆ canonicalChartDomain d ×ˢ
      (Set.univ : Set (DiagonalPhase d))) (hSne : S.Nonempty) :
    0 < canonicalSourceMeasure d S := by
  rcases hSne with ⟨⟨A, s⟩, hp⟩
  rcases isOpen_prod_iff.mp hSopen A s hp with
    ⟨O, T, hOopen, hTopen, hAO, hsT, hOTsub⟩
  have hOdomain : (canonicalChartDomain d ∩ O).Nonempty := by
    have hpS : (A, s) ∈ S := hOTsub (show (A, s) ∈ O ×ˢ T from ⟨hAO, hsT⟩)
    have hpDomain : (A, s) ∈ canonicalChartDomain d ×ˢ
        (Set.univ : Set (DiagonalPhase d)) := hSsub hpS
    exact ⟨A, hpDomain.1, hAO⟩
  have hμ : 0 < canonicalWeightedVolume (canonicalChartDomain d)
      (canonicalChartDomain d ∩ O) :=
    canonicalWeightedVolume_chartDomain_inter_pos hOopen hOdomain
  have hν : 0 < diagonalPhaseHaar d T := hTopen.measure_pos _ ⟨s, hsT⟩
  have hrect : 0 < canonicalSourceMeasure d ((canonicalChartDomain d ∩ O) ×ˢ T) := by
    rw [canonicalSourceMeasure, Measure.prod_prod]
    exact ENNReal.mul_pos hμ.ne' hν.ne'
  apply hrect.trans_le
  apply measure_mono
  rintro p ⟨hpO, hpT⟩
  exact hOTsub ⟨hpO.2, hpT⟩

/-- A canonical chart pushforward is positive on nonempty open subsets of its target. -/
theorem canonicalChartMeasure_pos_of_isOpen {d : ℕ} (V : MatrixUnitary d)
    {U : Set (MatrixUnitary d)} (hUopen : IsOpen U)
    (hUne : (U ∩ (canonicalSectionPhaseLeftChart V).target).Nonempty) :
    0 < canonicalChartMeasure V (U ∩ (canonicalSectionPhaseLeftChart V).target) := by
  let e := canonicalSectionPhaseLeftChart V
  have htargetopen : IsOpen (U ∩ e.target) := hUopen.inter e.open_target
  have hSopen : IsOpen (e.source ∩ e ⁻¹' (U ∩ e.target)) := e.isOpen_inter_preimage htargetopen
  have hSne : (e.source ∩ e ⁻¹' (U ∩ e.target)).Nonempty := by
    rcases hUne with ⟨x, hxU, hxt⟩
    refine ⟨e.symm x, e.map_target hxt, ?_⟩
    change e (e.symm x) ∈ U ∩ e.target
    rw [e.right_inv hxt]
    exact ⟨hxU, hxt⟩
  rw [canonicalChartMeasure_apply V htargetopen.measurableSet]
  exact canonicalSourceMeasure_pos_of_isOpen hSopen (by
    intro p hp
    have hpsource : p ∈ e.source := hp.1
    rw [canonicalSectionPhaseLeftChart_source] at hpsource
    exact hpsource) hSne

noncomputable instance canonicalSourceMeasure_isFinite (d : ℕ) :
    IsFiniteMeasure (canonicalSourceMeasure d) := by
  let _ : IsFiniteMeasure (canonicalWeightedVolume (canonicalChartDomain d)) :=
    ⟨lt_top_iff_ne_top.mpr (canonicalWeightedVolume_chartDomain_univ_ne_top d)⟩
  unfold canonicalSourceMeasure
  infer_instance

noncomputable instance canonicalChartMeasure_isFinite {d : ℕ} (V : MatrixUnitary d) :
    IsFiniteMeasure (canonicalChartMeasure V) := by
  unfold canonicalChartMeasure
  infer_instance

noncomputable instance canonicalUnnormalizedHaar_isFinite (d : ℕ) :
    IsFiniteMeasure (canonicalUnnormalizedHaar d) := by
  unfold canonicalUnnormalizedHaar canonicalGluedMeasure
  infer_instance

theorem canonicalUnnormalizedHaar_restrict_target {d : ℕ} (V : MatrixUnitary d) :
    (canonicalUnnormalizedHaar d).restrict (canonicalSectionPhaseLeftChart V).target =
    (canonicalChartMeasure V).restrict (canonicalSectionPhaseLeftChart V).target :=
  canonicalGluedMeasure_restrict_target _ _ canonicalLeftCoverCell_subset_target
    measurableSet_canonicalLeftCoverCell (disjoint_canonicalLeftCoverCell d)
    (iUnion_canonicalLeftCoverCell d) V

noncomputable instance canonicalUnnormalizedHaar_isOpenPosMeasure (d : ℕ) :
    (canonicalUnnormalizedHaar d).IsOpenPosMeasure := by
  constructor
  intro U hUopen hUne
  rcases hUne with ⟨x, hxU⟩
  have hx : x ∈ ⋃ i, canonicalLeftCoverTarget (d := d) i := by
    rw [iUnion_canonicalLeftCoverTarget]
    exact Set.mem_univ x
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  have hchart : 0 < canonicalChartMeasure (canonicalLeftCoverUnitary i)
      (U ∩ (canonicalSectionPhaseLeftChart (canonicalLeftCoverUnitary i)).target) :=
    canonicalChartMeasure_pos_of_isOpen _ hUopen ⟨x, hxU, hxi⟩
  have hrestr := congrArg (fun μ : Measure (MatrixUnitary d) => μ U)
    (canonicalUnnormalizedHaar_restrict_target (canonicalLeftCoverUnitary i))
  rw [Measure.restrict_apply hUopen.measurableSet,
    Measure.restrict_apply hUopen.measurableSet] at hrestr
  have hpos : 0 < canonicalUnnormalizedHaar d
      (U ∩ (canonicalSectionPhaseLeftChart (canonicalLeftCoverUnitary i)).target) := by
    rw [hrestr]
    exact hchart
  exact (hpos.trans_le (measure_mono Set.inter_subset_left)).ne'

theorem canonicalUnnormalizedHaar_univ_pos (d : ℕ) :
    0 < canonicalUnnormalizedHaar d Set.univ :=
  isOpen_univ.measure_pos _ Set.univ_nonempty

/-- Left translation identifies the translated chart targets. -/
theorem canonicalLeftChart_target_mul_left {d : ℕ} (R V : MatrixUnitary d) :
    (canonicalSectionPhaseLeftChart (R * V)).target =
      (fun U : MatrixUnitary d => R * U) '' (canonicalSectionPhaseLeftChart V).target := by
  simp only [canonicalSectionPhaseLeftChart_target, Set.image_image]
  apply Set.image_congr
  intro U _
  exact mul_assoc R V U

/-- Left translation of a chart pushforward is the pushforward by the translated chart. -/
theorem map_mul_left_canonicalChartMeasure {d : ℕ} (R V : MatrixUnitary d) :
    Measure.map (fun U : MatrixUnitary d => R * U) (canonicalChartMeasure V) =
      canonicalChartMeasure (R * V) := by
  let e := canonicalSectionPhaseLeftChart V
  let ν := (canonicalSourceMeasure d).restrict e.source
  have hL : AEMeasurable (fun U : MatrixUnitary d => R * U) (Measure.map e ν) :=
    (Homeomorph.mulLeft R).measurable.aemeasurable
  change Measure.map (fun U : MatrixUnitary d => R * U) (Measure.map e ν) =
    Measure.map (canonicalSectionPhaseLeftChart (R * V)) ν
  rw [hL.map_map_of_aemeasurable (aemeasurable_canonicalSectionPhaseLeftChart V _)]
  congr 1
  funext p
  exact (mul_assoc R V (canonicalSectionPhaseForward p)).symm

/-- The same translation identity after restriction to a measurable chart cell. -/
theorem map_mul_left_canonicalChartMeasure_restrict {d : ℕ} (R V : MatrixUnitary d)
    {P : Set (MatrixUnitary d)} (hP : MeasurableSet P) :
    Measure.map (fun U : MatrixUnitary d => R * U) ((canonicalChartMeasure V).restrict P) =
      (canonicalChartMeasure (R * V)).restrict ((fun U : MatrixUnitary d => R * U) '' P) := by
  rw [← map_mul_left_canonicalChartMeasure R V]
  have hL : Measurable (fun U : MatrixUnitary d => R * U) := (Homeomorph.mulLeft R).measurable
  have himage : MeasurableSet ((fun U : MatrixUnitary d => R * U) '' P) :=
    (Homeomorph.mulLeft R).measurableEmbedding.measurableSet_image.mpr hP
  rw [Measure.restrict_map hL himage]
  have hpre : (fun U : MatrixUnitary d => R * U) ⁻¹'
      ((fun U : MatrixUnitary d => R * U) '' P) = P :=
    Set.preimage_image_eq _ (Homeomorph.mulLeft R).injective
  rw [hpre]

/-- Left invariance follows by translating the cover and applying partition independence. -/
theorem map_mul_left_canonicalUnnormalizedHaar {d : ℕ} (R : MatrixUnitary d) :
    Measure.map (fun U : MatrixUnitary d => R * U) (canonicalUnnormalizedHaar d) =
      canonicalUnnormalizedHaar d := by
  let V := canonicalLeftCoverUnitary (d := d)
  let P := canonicalLeftCoverCell (d := d)
  let Q := fun i => (fun U : MatrixUnitary d => R * U) '' P i
  have hQtarget : ∀ i, Q i ⊆ (canonicalSectionPhaseLeftChart (R * V i)).target := by
    intro i
    rw [canonicalLeftChart_target_mul_left]
    exact Set.image_mono (canonicalLeftCoverCell_subset_target i)
  have hQmeas : ∀ i, MeasurableSet (Q i) := fun i =>
    (Homeomorph.mulLeft R).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_canonicalLeftCoverCell i)
  have hQdisj : Pairwise (Function.onFun Disjoint Q) := by
    intro i j hij
    change Disjoint (Q i) (Q j)
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have hzy : z = y := (Homeomorph.mulLeft R).injective heq
    subst z
    exact Set.disjoint_left.mp (disjoint_canonicalLeftCoverCell d hij) hy hz
  have hQcover : ⋃ i, Q i = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    intro x _
    obtain ⟨y, rfl⟩ := (Homeomorph.mulLeft R).surjective x
    have hy : y ∈ ⋃ i, P i := by
      rw [iUnion_canonicalLeftCoverCell]
      exact Set.mem_univ y
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨y, hi, rfl⟩⟩
  change Measure.map (fun U : MatrixUnitary d => R * U) (canonicalGluedMeasure V P) =
    canonicalGluedMeasure V P
  calc
    Measure.map (fun U : MatrixUnitary d => R * U) (canonicalGluedMeasure V P) =
        canonicalGluedMeasure (fun i => R * V i) Q := by
      have hL : AEMeasurable (fun U : MatrixUnitary d => R * U)
          (Measure.sum fun i => (canonicalChartMeasure (V i)).restrict (P i)) :=
        (Homeomorph.mulLeft R).measurable.aemeasurable
      rw [canonicalGluedMeasure, Measure.map_sum hL]
      unfold canonicalGluedMeasure
      congr 1
      funext i
      exact map_mul_left_canonicalChartMeasure_restrict R (V i)
        (measurableSet_canonicalLeftCoverCell i)
    _ = canonicalGluedMeasure V P :=
      canonicalGluedMeasure_partition_independent (fun i => R * V i) Q V P
        hQtarget hQmeas hQdisj hQcover
        canonicalLeftCoverCell_subset_target measurableSet_canonicalLeftCoverCell
        (disjoint_canonicalLeftCoverCell d) (iUnion_canonicalLeftCoverCell d)

noncomputable instance canonicalUnnormalizedHaar_isMulLeftInvariant (d : ℕ) :
    (canonicalUnnormalizedHaar d).IsMulLeftInvariant :=
  ⟨fun R => map_mul_left_canonicalUnnormalizedHaar R⟩

/-- The unnormalized mass is finite before normalization. -/
theorem canonicalUnnormalizedHaar_univ_lt_top (d : ℕ) :
    canonicalUnnormalizedHaar d Set.univ < ∞ := measure_lt_top _ _

/-- The unnormalized total mass, kept explicit throughout normalization. -/
noncomputable def canonicalHaarMass (d : ℕ) : ℝ≥0∞ := canonicalUnnormalizedHaar d Set.univ

theorem canonicalHaarMass_pos (d : ℕ) : 0 < canonicalHaarMass d :=
  canonicalUnnormalizedHaar_univ_pos d

theorem canonicalHaarMass_lt_top (d : ℕ) : canonicalHaarMass d < ∞ :=
  canonicalUnnormalizedHaar_univ_lt_top d

theorem canonicalHaarMass_ne_zero (d : ℕ) : canonicalHaarMass d ≠ 0 :=
  (canonicalHaarMass_pos d).ne'

theorem canonicalHaarMass_ne_top (d : ℕ) : canonicalHaarMass d ≠ ∞ :=
  (canonicalHaarMass_lt_top d).ne

/-- The normalized glued volume; no Haar-uniqueness theorem enters its definition. -/
noncomputable def canonicalNormalizedHaar (d : ℕ) : Measure (MatrixUnitary d) :=
  (canonicalHaarMass d)⁻¹ • canonicalUnnormalizedHaar d

noncomputable instance canonicalUnnormalizedHaar_isHaarMeasure (d : ℕ) :
    (canonicalUnnormalizedHaar d).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := inferInstance
  toIsMulLeftInvariant := inferInstance
  toIsOpenPosMeasure := inferInstance

noncomputable instance canonicalNormalizedHaar_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (canonicalNormalizedHaar d) := by
  constructor
  rw [canonicalNormalizedHaar, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (canonicalHaarMass_ne_zero d) (canonicalHaarMass_ne_top d)

noncomputable instance canonicalNormalizedHaar_isHaarMeasure (d : ℕ) :
    (canonicalNormalizedHaar d).IsHaarMeasure := by
  exact Measure.IsHaarMeasure.smul (canonicalUnnormalizedHaar d)
    (ENNReal.inv_ne_zero.mpr (canonicalHaarMass_ne_top d))
    (ENNReal.inv_ne_top.mpr (canonicalHaarMass_ne_zero d))

/-- Only the normalized, already constructed Haar candidate is identified by Haar uniqueness. -/
theorem canonicalNormalizedHaar_eq_unitaryHaar (d : ℕ) :
    canonicalNormalizedHaar d = unitaryHaar d :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Right invariance is inherited from the established normalized unitary Haar measure. -/
theorem map_mul_right_canonicalNormalizedHaar {d : ℕ} (R : MatrixUnitary d) :
    Measure.map (fun U : MatrixUnitary d => U * R) (canonicalNormalizedHaar d) =
      canonicalNormalizedHaar d := by
  rw [canonicalNormalizedHaar_eq_unitaryHaar]
  exact unitaryHaar_map_mul_right R

/-- Restriction of the global identity to any canonical chart target. -/
theorem canonicalChartMeasure_eq_mass_smul_unitaryHaar {d : ℕ} (V : MatrixUnitary d) :
    canonicalChartMeasure V = canonicalHaarMass d •
      (unitaryHaar d).restrict (canonicalSectionPhaseLeftChart V).target := by
  have h := congrArg (fun μ : Measure (MatrixUnitary d) =>
    μ.restrict (canonicalSectionPhaseLeftChart V).target) (canonicalNormalizedHaar_eq_unitaryHaar d)
  rw [canonicalNormalizedHaar, Measure.restrict_smul,
    canonicalUnnormalizedHaar_restrict_target, canonicalChartMeasure_restrict_target] at h
  rw [← h, smul_smul,
    ENNReal.mul_inv_cancel (canonicalHaarMass_ne_zero d) (canonicalHaarMass_ne_top d), one_smul]

/-- Exact forward section--phase law on every canonical chart. -/
theorem canonicalSectionPhaseLeftChart_map_sourceMeasure {d : ℕ} (V : MatrixUnitary d) :
    Measure.map (canonicalSectionPhaseLeftChart V)
      (((canonicalWeightedVolume (canonicalChartDomain d)).prod (diagonalPhaseHaar d))) =
    canonicalHaarMass d •
      (unitaryHaar d).restrict (canonicalSectionPhaseLeftChart V).target := by
  rw [← canonicalChartMeasure_eq_mass_smul_unitaryHaar V, canonicalChartMeasure_eq_map,
    canonicalSourceMeasure]

/-- Generic inverse-chart/product-Fubini step.  Normalized phase mass gives the first
marginal, and the forward scalar becomes its reciprocal under inversion. -/
theorem inverseChart_marginal_eq_inv_smul {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [OpensMeasurableSpace (α × β)]
    (e : OpenPartialHomeomorph (α × β) γ) (μ : Measure α) (η : Measure β)
    [SFinite η] [IsProbabilityMeasure η] (ν : Measure γ) (c : ℝ≥0∞)
    (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hsource : (μ.prod η).restrict e.source = μ.prod η)
    (he : AEMeasurable e (μ.prod η)) (hesymm : AEMeasurable e.symm ν)
    (hforward : Measure.map e (μ.prod η) = c • ν) :
    Measure.map (Prod.fst ∘ e.symm) ν = c⁻¹ • μ := by
  have hemem : ∀ᵐ p ∂(μ.prod η), p ∈ e.source := by
    rw [← hsource]
    exact ae_restrict_mem e.open_source.measurableSet
  have hesymm_map : AEMeasurable e.symm (Measure.map e (μ.prod η)) := by
    rw [hforward]
    exact hesymm.smul_measure c
  have hround : Measure.map e.symm (Measure.map e (μ.prod η)) = μ.prod η := by
    calc
      Measure.map e.symm (Measure.map e (μ.prod η)) =
          Measure.map (e.symm ∘ e) (μ.prod η) :=
        hesymm_map.map_map_of_aemeasurable he
      _ = Measure.map id (μ.prod η) := by
        apply Measure.map_congr
        filter_upwards [hemem] with p hp
        exact e.left_inv hp
      _ = μ.prod η := Measure.map_id
  have hinv : μ.prod η = c • Measure.map e.symm ν := by
    calc
      μ.prod η = Measure.map e.symm (Measure.map e (μ.prod η)) := hround.symm
      _ = Measure.map e.symm (c • ν) := by rw [hforward]
      _ = c • Measure.map e.symm ν := Measure.map_smul c hesymm
  have hfst : μ = c • Measure.map (Prod.fst ∘ e.symm) ν := by
    calc
      μ = Measure.map Prod.fst (μ.prod η) := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      _ = Measure.map Prod.fst (c • Measure.map e.symm ν) := by rw [hinv]
      _ = c • Measure.map Prod.fst (Measure.map e.symm ν) :=
        Measure.map_smul c measurable_fst.aemeasurable
      _ = c • Measure.map (Prod.fst ∘ e.symm) ν := by
        rw [measurable_fst.aemeasurable.map_map_of_aemeasurable hesymm]
  calc
    Measure.map (Prod.fst ∘ e.symm) ν = (c⁻¹ * c) • Measure.map (Prod.fst ∘ e.symm) ν := by
      rw [ENNReal.inv_mul_cancel hc0 hctop, one_smul]
    _ = c⁻¹ • (c • Measure.map (Prod.fst ∘ e.symm) ν) := by rw [smul_smul]
    _ = c⁻¹ • μ := by rw [← hfst]

/-- Exact inverse section marginal on every canonical chart, with the reciprocal mass. -/
theorem canonicalSectionPhaseLeftChart_marginal {d : ℕ} (V : MatrixUnitary d) :
    Measure.map (Prod.fst ∘ (canonicalSectionPhaseLeftChart V).symm)
      ((unitaryHaar d).restrict (canonicalSectionPhaseLeftChart V).target) =
    (canonicalHaarMass d)⁻¹ • canonicalWeightedVolume (canonicalChartDomain d) := by
  apply inverseChart_marginal_eq_inv_smul (canonicalSectionPhaseLeftChart V)
    (canonicalWeightedVolume (canonicalChartDomain d)) (diagonalPhaseHaar d)
    ((unitaryHaar d).restrict (canonicalSectionPhaseLeftChart V).target)
    (canonicalHaarMass d) (canonicalHaarMass_ne_zero d) (canonicalHaarMass_ne_top d)
  · exact canonicalSourceMeasure_restrict_leftSource V
  · change AEMeasurable (canonicalSectionPhaseLeftChart V) (canonicalSourceMeasure d)
    rw [← canonicalSourceMeasure_restrict_leftSource V]
    exact aemeasurable_canonicalSectionPhaseLeftChart V (canonicalSourceMeasure d)
  · exact aemeasurable_canonicalSectionPhaseLeftChart_symm V (unitaryHaar d)
  · exact canonicalSectionPhaseLeftChart_map_sourceMeasure V

/-- The source hypotheses rule out every default empty-chart branch. -/
theorem spectralOrbitChart_source_nonempty_of_hsource {D : ℕ}
    (V : MatrixUnitary (D + 1)) (O : Set (OffDiagonalCoords (D + 1)))
    (hOne : O.Nonempty)
    (hsource : (spectralOrbitChart V O).source = O ×ˢ Set.univ) :
    (spectralOrbitChart V O).source.Nonempty := by
  rcases hOne with ⟨A, hA⟩
  rw [hsource]
  exact ⟨(A, 1), hA, Set.mem_univ _⟩

/-- On `O_z`, positivity of `sinc₂` converts the general absolute-determinant
weight to the established `d = 2` weight. -/
theorem d2_weightedVolume_abs_det_eq :
    ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
      (fun A => ENNReal.ofReal |(offdiagDexpT A).det|) =
    ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
      (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖)) := by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem isOpen_O_z.measurableSet] with A hA
  rw [d2_det_offdiagDexpT, abs_of_pos (sinc₂_pos_of_mem_O_z hA)]

/-- The local section--phase law in dimension `D + 1`, matching the dimension
convention of `spectralOrbitChart`. -/
theorem localSectionPhase_eq_withDensity {D : ℕ}
    (V : MatrixUnitary (D + 1)) (O : Set (OffDiagonalCoords (D + 1)))
    (hOne : O.Nonempty) (hOopen : IsOpen O)
    (hOfinite : (volume : Measure (OffDiagonalCoords (D + 1))) O < ∞)
    (hsource : (spectralOrbitChart V O).source = O ×ˢ Set.univ)
    (hforward : ∀ p ∈ (spectralOrbitChart V O).source,
      spectralOrbitChart V O p =
        V * offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map (spectralOrbitChart V O)
        ((((volume : Measure (OffDiagonalCoords (D + 1))).restrict O).withDensity
          (fun A => ENNReal.ofReal |(offdiagDexpT A).det|)).prod
          (diagonalPhaseHaar (D + 1))) =
        c • (unitaryHaar (D + 1)).restrict (spectralOrbitChart V O).target := by
  obtain (rfl | rfl | ⟨n, rfl⟩) : D = 0 ∨ D = 1 ∨ ∃ n, D = n + 2 := by
    by_cases h0 : D = 0
    · exact Or.inl h0
    by_cases h1 : D = 1
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr ⟨D - 2, by omega⟩)
  · have hne := spectralOrbitChart_source_nonempty_of_hsource V O hOne hsource
    rw [spectralOrbitChart_d0] at hne
    change (∅ : Set (OffDiagonalCoords 1 × DiagonalPhase 1)).Nonempty at hne
    simp at hne
  · by_cases hVO : V = (1 : MatrixUnitary 2) ∧ O = O_z
    · rcases hVO with ⟨rfl, rfl⟩
      simp only [one_mul] at hforward
      obtain ⟨c, hc0, hctop, h⟩ :=
        d2_sectionPhase_eq_withDensity hOne hOopen hOfinite hsource hforward
      refine ⟨c, hc0, hctop, ?_⟩
      simpa only [Nat.reduceAdd, d2_weightedVolume_abs_det_eq] using h
    · have hne := spectralOrbitChart_source_nonempty_of_hsource V O hOne hsource
      rw [spectralOrbitChart_d2_eq_empty hVO] at hne
      change (∅ : Set (OffDiagonalCoords 2 × DiagonalPhase 2)).Nonempty at hne
      simp at hne
  · by_cases hO : O = canonicalChartDomain (n + 2 + 1)
    · subst O
      refine ⟨canonicalHaarMass (n + 2 + 1), canonicalHaarMass_pos _,
        canonicalHaarMass_lt_top _, ?_⟩
      rw [spectralOrbitChart_canonical]
      change Measure.map (canonicalSectionPhaseLeftChart V)
        ((canonicalWeightedVolume (canonicalChartDomain (n + 2 + 1))).prod
          (diagonalPhaseHaar (n + 2 + 1))) = _
      exact canonicalSectionPhaseLeftChart_map_sourceMeasure V
    · have hne := spectralOrbitChart_source_nonempty_of_hsource V O hOne hsource
      rw [spectralOrbitChart_eq_empty_of_ne_canonical V hO] at hne
      change (∅ : Set (OffDiagonalCoords (n + 2 + 1) ×
        DiagonalPhase (n + 2 + 1))).Nonempty at hne
      simp at hne

/-- The inverse section-marginal law, with the reciprocal scalar supplied by the
generic inverse-chart/product-Fubini lemma on canonical branches. -/
theorem localSectionMarginal_eq_withDensity {D : ℕ}
    (V : MatrixUnitary (D + 1)) (O : Set (OffDiagonalCoords (D + 1)))
    (hOne : O.Nonempty) (hOopen : IsOpen O)
    (hOfinite : (volume : Measure (OffDiagonalCoords (D + 1))) O < ∞)
    (hsource : (spectralOrbitChart V O).source = O ×ˢ Set.univ)
    (hforward : ∀ p ∈ (spectralOrbitChart V O).source,
      spectralOrbitChart V O p =
        V * offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map (Prod.fst ∘ (spectralOrbitChart V O).symm)
        ((unitaryHaar (D + 1)).restrict (spectralOrbitChart V O).target) =
        c • ((volume : Measure (OffDiagonalCoords (D + 1))).restrict O).withDensity
          (fun A => ENNReal.ofReal |(offdiagDexpT A).det|) := by
  obtain (rfl | rfl | ⟨n, rfl⟩) : D = 0 ∨ D = 1 ∨ ∃ n, D = n + 2 := by
    by_cases h0 : D = 0
    · exact Or.inl h0
    by_cases h1 : D = 1
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr ⟨D - 2, by omega⟩)
  · have hne := spectralOrbitChart_source_nonempty_of_hsource V O hOne hsource
    rw [spectralOrbitChart_d0] at hne
    change (∅ : Set (OffDiagonalCoords 1 × DiagonalPhase 1)).Nonempty at hne
    simp at hne
  · by_cases hVO : V = (1 : MatrixUnitary 2) ∧ O = O_z
    · rcases hVO with ⟨rfl, rfl⟩
      simp only [one_mul] at hforward
      obtain ⟨c, hc0, hctop, h⟩ :=
        d2_local_haar_restrict_sinc hOne hOopen hOfinite hsource hforward
      refine ⟨c, hc0, hctop, ?_⟩
      simpa only [Nat.reduceAdd, d2_weightedVolume_abs_det_eq] using h
    · have hne := spectralOrbitChart_source_nonempty_of_hsource V O hOne hsource
      rw [spectralOrbitChart_d2_eq_empty hVO] at hne
      change (∅ : Set (OffDiagonalCoords 2 × DiagonalPhase 2)).Nonempty at hne
      simp at hne
  · by_cases hO : O = canonicalChartDomain (n + 2 + 1)
    · subst O
      refine ⟨(canonicalHaarMass (n + 2 + 1))⁻¹,
        (ENNReal.inv_ne_zero.mpr (canonicalHaarMass_ne_top _)).bot_lt,
        lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (canonicalHaarMass_ne_zero _)), ?_⟩
      rw [spectralOrbitChart_canonical]
      change Measure.map (Prod.fst ∘ (canonicalSectionPhaseLeftChart V).symm)
        ((unitaryHaar (n + 2 + 1)).restrict (canonicalSectionPhaseLeftChart V).target) =
        _ • canonicalWeightedVolume (canonicalChartDomain (n + 2 + 1))
      exact canonicalSectionPhaseLeftChart_marginal V
    · have hne := spectralOrbitChart_source_nonempty_of_hsource V O hOne hsource
      rw [spectralOrbitChart_eq_empty_of_ne_canonical V hO] at hne
      change (∅ : Set (OffDiagonalCoords (n + 2 + 1) ×
        DiagonalPhase (n + 2 + 1))).Nonempty at hne
      simp at hne

end

end Tensorization.WishartLaw
