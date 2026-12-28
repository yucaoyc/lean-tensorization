module

public import Tensorization.Probability.WishartLaw.HaarOrbit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.IsLocalHomeomorph

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius Polynomial Topology Pointwise
open Tensorization Tensorization.HaarGaussian

noncomputable section

/-- Euclidean coordinates for the ambient section--phase extension.  The last
coordinate is the Hermitian complement; it is zero on the section--phase locus. -/
abbrev CanonicalAmbientCoords (d : ℕ) :=
  OffDiagonalCoords d × ((Fin d → ℝ) × HermitianCoords d)

/-- Diagonal unitary matrix associated with real angle coordinates. -/
def canonicalAngleMatrix {d : ℕ} (θ : Fin d → ℝ) : CMatrix d :=
  Matrix.diagonal fun i => Complex.exp (θ i * Complex.I)

@[simp] theorem canonicalAngleMatrix_zero {d : ℕ} :
    canonicalAngleMatrix (0 : Fin d → ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [canonicalAngleMatrix, h, Matrix.one_apply]

/-- The Hermitian factor used to extend the section--phase map to an ambient
matrix chart. -/
def canonicalHermitianFactor {d : ℕ} (K : HermitianCoords d) : CMatrix d :=
  1 + matrixOfHermitianCoords K

/-- Ambient Euclidean extension of the section--phase parametrization. -/
noncomputable def canonicalAmbientMap {d : ℕ} :
    CanonicalAmbientCoords d → CMatrix d := fun p =>
  NormedSpace.exp (offdiagInputCLM p.1) * canonicalAngleMatrix p.2.1 *
    canonicalHermitianFactor p.2.2

/-- Derivative of the diagonal angle factor at zero. -/
def canonicalAngleDerivLinearMap {d : ℕ} : (Fin d → ℝ) →ₗ[ℝ] CMatrix d where
  toFun θ := Matrix.diagonal fun i => (θ i : ℂ) * Complex.I
  map_add' θ φ := by
    ext i j
    by_cases h : i = j <;> simp [h]; ring
  map_smul' c θ := by
    ext i j
    by_cases h : i = j <;> simp [h, Complex.real_smul]
    ring

noncomputable def canonicalAngleDerivCLM {d : ℕ} : (Fin d → ℝ) →L[ℝ] CMatrix d :=
  LinearMap.toContinuousLinearMap canonicalAngleDerivLinearMap

@[simp] theorem canonicalAngleDerivCLM_apply {d : ℕ} (θ : Fin d → ℝ) :
    canonicalAngleDerivCLM θ = Matrix.diagonal (fun i => (θ i : ℂ) * Complex.I) := rfl

/-- Linear Hermitian-complement inclusion. -/
def canonicalHermitianLinearMap {d : ℕ} : HermitianCoords d →ₗ[ℝ] CMatrix d where
  toFun := matrixOfHermitianCoords
  map_add' K L := by
    ext i j
    by_cases h : i < j <;> by_cases h' : j < i <;>
      simp [matrixOfHermitianCoords, hermitianOffRe, hermitianOffIm, hermitianDiag,
        h, h'] <;> ring
  map_smul' c K := by
    ext i j
    by_cases h : i < j <;> by_cases h' : j < i <;>
      simp [matrixOfHermitianCoords, hermitianOffRe, hermitianOffIm, hermitianDiag,
        h, h', Complex.real_smul] <;> ring

noncomputable def canonicalHermitianCLM {d : ℕ} : HermitianCoords d →L[ℝ] CMatrix d :=
  LinearMap.toContinuousLinearMap canonicalHermitianLinearMap

@[simp] theorem canonicalHermitianCLM_apply {d : ℕ} (K : HermitianCoords d) :
    canonicalHermitianCLM K = matrixOfHermitianCoords K := rfl

@[simp] theorem canonicalAmbientMap_zero {d : ℕ} :
    canonicalAmbientMap (0 : CanonicalAmbientCoords d) = 1 := by
  simp [canonicalAmbientMap, canonicalHermitianFactor, ← canonicalHermitianCLM_apply]

/-- The derivative of `canonicalAmbientMap` at the zero coordinate. -/
def canonicalAmbientDerivZeroLinearMap {d : ℕ} :
    CanonicalAmbientCoords d →ₗ[ℝ] CMatrix d where
  toFun p := offdiagInputCLM p.1 + canonicalAngleDerivCLM p.2.1 +
    canonicalHermitianCLM p.2.2
  map_add' p q := by
    change offdiagInputCLM (p.1 + q.1) + canonicalAngleDerivCLM (p.2.1 + q.2.1) +
      canonicalHermitianCLM (p.2.2 + q.2.2) = _
    simp only [map_add]
    abel
  map_smul' c p := by
    change offdiagInputCLM (c • p.1) + canonicalAngleDerivCLM (c • p.2.1) +
      canonicalHermitianCLM (c • p.2.2) = _
    simp only [map_smul, RingHom.id_apply]
    module

noncomputable def canonicalAmbientDerivZeroCLM {d : ℕ} :
    CanonicalAmbientCoords d →L[ℝ] CMatrix d :=
  LinearMap.toContinuousLinearMap canonicalAmbientDerivZeroLinearMap

@[simp] theorem canonicalAmbientDerivZeroCLM_apply {d : ℕ}
    (p : CanonicalAmbientCoords d) :
    canonicalAmbientDerivZeroCLM p = offdiagInputCLM p.1 +
      canonicalAngleDerivCLM p.2.1 + canonicalHermitianCLM p.2.2 := rfl

/-- Skew-adjoint part of a matrix, in real coordinates. -/
def canonicalSkewPart {d : ℕ} (M : CMatrix d) : CMatrix d :=
  (2 : ℝ)⁻¹ • (M - star M)

/-- Self-adjoint part of a matrix, in real coordinates. -/
def canonicalSelfAdjointPart {d : ℕ} (M : CMatrix d) : CMatrix d :=
  (2 : ℝ)⁻¹ • (M + star M)

@[simp] theorem star_canonicalSkewPart {d : ℕ} (M : CMatrix d) :
    star (canonicalSkewPart M) = -canonicalSkewPart M := by
  simp [canonicalSkewPart, star_smul, sub_eq_add_neg, add_comm]

@[simp] theorem star_canonicalSelfAdjointPart {d : ℕ} (M : CMatrix d) :
    star (canonicalSelfAdjointPart M) = canonicalSelfAdjointPart M := by
  simp [canonicalSelfAdjointPart, star_add, star_smul, add_comm]

@[simp] theorem canonicalSkewPart_add_selfAdjointPart {d : ℕ} (M : CMatrix d) :
    canonicalSkewPart M + canonicalSelfAdjointPart M = M := by
  simp only [canonicalSkewPart, canonicalSelfAdjointPart, smul_add, smul_sub]
  module

/-- Real-linear skew-adjoint projection. -/
def canonicalSkewPartLinearMap {d : ℕ} : CMatrix d →ₗ[ℝ] CMatrix d where
  toFun := canonicalSkewPart
  map_add' M N := by
    simp only [canonicalSkewPart, star_add]
    module
  map_smul' c M := by
    simp only [canonicalSkewPart, star_smul, smul_sub, smul_smul, RingHom.id_apply]
    module

/-- Real-linear self-adjoint projection. -/
def canonicalSelfAdjointPartLinearMap {d : ℕ} : CMatrix d →ₗ[ℝ] CMatrix d where
  toFun := canonicalSelfAdjointPart
  map_add' M N := by
    simp only [canonicalSelfAdjointPart, star_add, smul_add]
    module
  map_smul' c M := by
    simp only [canonicalSelfAdjointPart, star_smul, smul_add, smul_smul, RingHom.id_apply]
    module

/-- Hermitian coordinates of the self-adjoint part, as a real-linear map. -/
def canonicalHermitianCoordsLinearMap {d : ℕ} : CMatrix d →ₗ[ℝ] HermitianCoords d where
  toFun := hermitianCoordsOfMatrix
  map_add' M N := by
    apply WithLp.ofLp_injective 2
    funext q
    rcases q with i | ⟨ij, b⟩
    · simp [hermitianCoordsOfMatrix]
    · by_cases hb : b = 0 <;> simp [hermitianCoordsOfMatrix, hb]
  map_smul' c M := by
    apply WithLp.ofLp_injective 2
    funext q
    rcases q with i | ⟨ij, b⟩
    · simp [hermitianCoordsOfMatrix, Complex.real_smul]
    · by_cases hb : b = 0 <;>
        simp [hermitianCoordsOfMatrix, hb, Complex.real_smul]

/-- Recovered real-angle coordinates from the diagonal of the skew part. -/
def canonicalAngleRecoverLinearMap {d : ℕ} : CMatrix d →ₗ[ℝ] (Fin d → ℝ) where
  toFun M i := (canonicalSkewPart M i i).im
  map_add' M N := by
    funext i
    simp [canonicalSkewPart]
    ring
  map_smul' c M := by
    funext i
    simp [canonicalSkewPart, Complex.real_smul, RingHom.id_apply]
    ring

/-- Explicit inverse of the zero derivative. -/
def canonicalAmbientInvZeroLinearMap {d : ℕ} :
    CMatrix d →ₗ[ℝ] CanonicalAmbientCoords d :=
  (offdiagProjectionLinearMap.comp canonicalSkewPartLinearMap).prod
    (canonicalAngleRecoverLinearMap.prod
      (canonicalHermitianCoordsLinearMap.comp canonicalSelfAdjointPartLinearMap))

@[simp] theorem canonicalAmbientInvZeroLinearMap_apply {d : ℕ} (M : CMatrix d) :
    canonicalAmbientInvZeroLinearMap M =
      (offdiagProjectionCLM (canonicalSkewPart M),
        (fun i => (canonicalSkewPart M i i).im,
          hermitianCoordsOfMatrix (canonicalSelfAdjointPart M))) := rfl

@[simp] theorem star_canonicalAngleDeriv {d : ℕ} (θ : Fin d → ℝ) :
    star (canonicalAngleDerivCLM θ) = -canonicalAngleDerivCLM θ := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [canonicalAngleDerivCLM_apply, RCLike.star_def]
  · simp [canonicalAngleDerivCLM_apply, h, Ne.symm h]

@[simp] theorem star_canonicalHermitianCLM {d : ℕ} (K : HermitianCoords d) :
    star (canonicalHermitianCLM K) = canonicalHermitianCLM K :=
  matrixOfHermitianCoords_isHermitian K

/-- The skew and self-adjoint parts separate a sum with the indicated starred
properties. -/
theorem canonicalSkewPart_eq_of_star {d : ℕ} {S K : CMatrix d}
    (hS : star S = -S) (hK : star K = K) :
    canonicalSkewPart (S + K) = S := by
  simp [canonicalSkewPart, hS, hK]
  module

theorem canonicalSelfAdjointPart_eq_of_star {d : ℕ} {S K : CMatrix d}
    (hS : star S = -S) (hK : star K = K) :
    canonicalSelfAdjointPart (S + K) = K := by
  simp [canonicalSelfAdjointPart, hS, hK]
  module

@[simp] theorem canonicalSkewPart_offdiag_add_angle {d : ℕ}
    (A : OffDiagonalCoords d) (θ : Fin d → ℝ) :
    canonicalSkewPart (offdiagInputCLM A + canonicalAngleDerivCLM θ) =
      offdiagInputCLM A + canonicalAngleDerivCLM θ := by
  simp only [canonicalSkewPart, star_add, spectral_offdiagInput_skew,
    star_canonicalAngleDeriv]
  module

@[simp] theorem canonicalSelfAdjointPart_offdiag_add_angle_add_hermitian {d : ℕ}
    (A : OffDiagonalCoords d) (θ : Fin d → ℝ) (K : HermitianCoords d) :
    canonicalSelfAdjointPart
      (offdiagInputCLM A + canonicalAngleDerivCLM θ + canonicalHermitianCLM K) =
        canonicalHermitianCLM K := by
  apply canonicalSelfAdjointPart_eq_of_star
  · rw [star_add, spectral_offdiagInput_skew, star_canonicalAngleDeriv]
    abel
  · exact star_canonicalHermitianCLM K

/-- On a skew-adjoint matrix, the recovered angle derivative is its diagonal. -/
theorem canonicalAngleDeriv_recover_of_skew {d : ℕ} {L : CMatrix d}
    (hL : star L = -L) :
    Matrix.diagonal (fun i => ((L i i).im : ℂ) * Complex.I) =
      Matrix.diagonal (fun i => L i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    have h := congrArg Complex.re (congrFun (congrFun hL i) i)
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      RCLike.star_def, Matrix.neg_apply, Complex.neg_re, Complex.conj_re] at h
    have hre : (L i i).re = 0 := by linarith
    apply Complex.ext
    · simp [hre]
    · simp
  · simp [Matrix.diagonal_apply_ne _ hij]

@[simp] theorem canonicalAmbientDerivZero_invZero {d : ℕ} (M : CMatrix d) :
    canonicalAmbientDerivZeroLinearMap (canonicalAmbientInvZeroLinearMap M) = M := by
  change offdiagInputCLM (offdiagProjectionCLM (canonicalSkewPart M)) +
    canonicalAngleDerivCLM (fun i => (canonicalSkewPart M i i).im) +
      matrixOfHermitianCoords (hermitianCoordsOfMatrix (canonicalSelfAdjointPart M)) = M
  rw [canonicalAngleDerivCLM_apply, canonicalAngleDeriv_recover_of_skew
    (star_canonicalSkewPart M)]
  rw [← spectral_offdiag_decompose (star_canonicalSkewPart M)]
  rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _
    (star_canonicalSelfAdjointPart M)]
  exact canonicalSkewPart_add_selfAdjointPart M

@[simp] theorem canonicalAmbientInvZero_derivZero {d : ℕ}
    (p : CanonicalAmbientCoords d) :
    canonicalAmbientInvZeroLinearMap (canonicalAmbientDerivZeroLinearMap p) = p := by
  have hskew : canonicalSkewPart
      (offdiagInputCLM p.1 + canonicalAngleDerivCLM p.2.1 + canonicalHermitianCLM p.2.2) =
        offdiagInputCLM p.1 + canonicalAngleDerivCLM p.2.1 := by
    exact canonicalSkewPart_eq_of_star
      (by rw [star_add, spectral_offdiagInput_skew, star_canonicalAngleDeriv]; abel)
      (star_canonicalHermitianCLM p.2.2)
  have hself := canonicalSelfAdjointPart_offdiag_add_angle_add_hermitian p.1 p.2.1 p.2.2
  apply Prod.ext
  · change offdiagProjectionCLM
      (canonicalSkewPart (offdiagInputCLM p.1 + canonicalAngleDerivCLM p.2.1 +
        canonicalHermitianCLM p.2.2)) = p.1
    rw [hskew, map_add, offdiagProjectionCLM_offdiagInputCLM]
    have hz : offdiagProjectionCLM (canonicalAngleDerivCLM p.2.1) = 0 := by
      apply WithLp.ofLp_injective 2
      funext q
      rcases q with ⟨ij, b⟩
      simp [offdiagProjectionCLM_apply, canonicalAngleDerivCLM_apply,
        Matrix.diagonal_apply_ne _ (ne_of_lt ij.2)]
    rw [hz, add_zero]
  · apply Prod.ext
    · funext i
      change (canonicalSkewPart (offdiagInputCLM p.1 + canonicalAngleDerivCLM p.2.1 +
        canonicalHermitianCLM p.2.2) i i).im = p.2.1 i
      rw [hskew]
      simp [canonicalAngleDerivCLM_apply, offdiagInputCLM_apply]
    · change hermitianCoordsOfMatrix (canonicalSelfAdjointPart
        (offdiagInputCLM p.1 + canonicalAngleDerivCLM p.2.1 + canonicalHermitianCLM p.2.2)) = p.2.2
      rw [hself, canonicalHermitianCLM_apply, hermitianCoordsOfMatrix_matrixOfHermitianCoords]

/-- The zero derivative as a continuous linear equivalence. -/
noncomputable def canonicalAmbientDerivZero {d : ℕ} :
    CanonicalAmbientCoords d ≃L[ℝ] CMatrix d :=
  (⟨canonicalAmbientDerivZeroLinearMap, canonicalAmbientInvZeroLinearMap,
    canonicalAmbientInvZero_derivZero, canonicalAmbientDerivZero_invZero⟩ :
      CanonicalAmbientCoords d ≃ₗ[ℝ] CMatrix d).toContinuousLinearEquiv

@[simp] theorem canonicalAmbientDerivZero_apply {d : ℕ} (p : CanonicalAmbientCoords d) :
    canonicalAmbientDerivZero p = offdiagInputCLM p.1 + canonicalAngleDerivCLM p.2.1 +
      canonicalHermitianCLM p.2.2 := rfl

/-- Derivative of the diagonal angle factor at an arbitrary angle. -/
def canonicalAngleDerivAtLinearMap {d : ℕ} (θ : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] CMatrix d where
  toFun φ := Matrix.diagonal fun i =>
    Complex.exp (θ i * Complex.I) * ((φ i : ℂ) * Complex.I)
  map_add' φ ψ := by
    ext i j
    by_cases h : i = j <;> simp [h]; ring
  map_smul' c φ := by
    ext i j
    by_cases h : i = j <;> simp [h, Complex.real_smul]; ring

noncomputable def canonicalAngleDerivAtCLM {d : ℕ} (θ : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] CMatrix d :=
  LinearMap.toContinuousLinearMap (canonicalAngleDerivAtLinearMap θ)

@[simp] theorem canonicalAngleDerivAtCLM_apply {d : ℕ} (θ φ : Fin d → ℝ) :
    canonicalAngleDerivAtCLM θ φ = Matrix.diagonal (fun i =>
      Complex.exp (θ i * Complex.I) * ((φ i : ℂ) * Complex.I)) := rfl

@[simp] theorem canonicalAngleDerivAtCLM_zero {d : ℕ} :
    canonicalAngleDerivAtCLM (0 : Fin d → ℝ) = canonicalAngleDerivCLM := by
  ext θ i j
  by_cases h : i = j <;> simp [canonicalAngleDerivCLM_apply, h]

/-- Ordinary Euclidean derivative of the angle matrix. -/
theorem hasFDerivAt_canonicalAngleMatrix {d : ℕ} (θ : Fin d → ℝ) :
    HasFDerivAt canonicalAngleMatrix (canonicalAngleDerivAtCLM θ) θ := by
  apply hasFDerivAt_pi'.2
  intro i
  apply hasFDerivAt_pi'.2
  intro j
  by_cases hij : i = j
  · subst j
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp θ (hasFDerivAt_apply i θ)).mul_const
      Complex.I).cexp
    convert h using 1
    · ext φ
      simp [canonicalAngleMatrix]
    · apply ContinuousLinearMap.ext
      intro φ
      rw [ContinuousLinearMap.comp_apply]
      change canonicalAngleDerivAtCLM θ φ i i = _
      simp [canonicalAngleDerivAtCLM_apply, mul_comm]
  · convert (hasFDerivAt_const (x := θ) (c := (0 : ℂ))) using 1
    · ext φ
      simp [canonicalAngleMatrix, Matrix.diagonal_apply_ne _ hij]
    · apply ContinuousLinearMap.ext
      intro φ
      rw [ContinuousLinearMap.comp_apply]
      change canonicalAngleDerivAtCLM θ φ i j = 0
      simp [canonicalAngleDerivAtCLM_apply, Matrix.diagonal_apply_ne _ hij]

/-- Left-trivialized exponential derivative rewritten without the private
spectral API. -/
theorem fderiv_exp_eq_exp_dexpLeft_canonical {d : ℕ} (A B : CMatrix d) :
    fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A B =
      NormedSpace.exp A * dexpLeftCLM A B := by
  rw [dexpLeftCLM_apply, ← Matrix.mul_assoc]
  have hright : NormedSpace.exp A * NormedSpace.exp (-A) = (1 : CMatrix d) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right]
    simp
  rw [hright, Matrix.one_mul]

/-- Derivative of the exponential section in ambient matrix coordinates. -/
noncomputable def canonicalSectionDerivCLM {d : ℕ} (A : OffDiagonalCoords d) :
    OffDiagonalCoords d →L[ℝ] CMatrix d :=
  ((ContinuousLinearMap.mul ℝ (CMatrix d)) (NormedSpace.exp (offdiagInputCLM A))).comp
    ((dexpLeftCLM (offdiagInputCLM A)).comp offdiagInputCLM)

@[simp] theorem canonicalSectionDerivCLM_apply {d : ℕ} (A B : OffDiagonalCoords d) :
    canonicalSectionDerivCLM A B = NormedSpace.exp (offdiagInputCLM A) *
      dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) := rfl

theorem hasFDerivAt_exp_offdiagInput {d : ℕ} (A : OffDiagonalCoords d) :
    HasFDerivAt (fun B : OffDiagonalCoords d => NormedSpace.exp (offdiagInputCLM B))
      (canonicalSectionDerivCLM A) A := by
  have h : HasFDerivAt
      (fun B : OffDiagonalCoords d => NormedSpace.exp (offdiagInputCLM B))
      ((fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M)
        (offdiagInputCLM A)).comp offdiagInputCLM) A :=
    ((contDiff_matrixExp_dexp (d := d) (k := 1)).differentiable one_ne_zero
      (offdiagInputCLM A)).hasFDerivAt.comp A offdiagInputCLM.hasFDerivAt
  have heq : (fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M)
      (offdiagInputCLM A)).comp offdiagInputCLM = canonicalSectionDerivCLM A := by
    apply ContinuousLinearMap.ext
    intro B
    exact fderiv_exp_eq_exp_dexpLeft_canonical (offdiagInputCLM A)
      (offdiagInputCLM B)
  rwa [heq] at h

@[simp] theorem canonicalSectionDerivCLM_zero {d : ℕ} :
    canonicalSectionDerivCLM (0 : OffDiagonalCoords d) = offdiagInputCLM := by
  ext B
  simp [canonicalSectionDerivCLM_apply]

/-- Product-rule derivative of the ambient extension. -/
def canonicalAmbientDerivAtLinearMap {d : ℕ} (p : CanonicalAmbientCoords d) :
    CanonicalAmbientCoords d →ₗ[ℝ] CMatrix d where
  toFun δ := canonicalSectionDerivCLM p.1 δ.1 * canonicalAngleMatrix p.2.1 *
      canonicalHermitianFactor p.2.2 +
    NormedSpace.exp (offdiagInputCLM p.1) * canonicalAngleDerivAtCLM p.2.1 δ.2.1 *
      canonicalHermitianFactor p.2.2 +
    NormedSpace.exp (offdiagInputCLM p.1) * canonicalAngleMatrix p.2.1 *
      canonicalHermitianCLM δ.2.2
  map_add' δ ε := by
    change canonicalSectionDerivCLM p.1 (δ.1 + ε.1) * _ * _ + _ *
      canonicalAngleDerivAtCLM p.2.1 (δ.2.1 + ε.2.1) * _ + _ * _ *
        canonicalHermitianCLM (δ.2.2 + ε.2.2) = _
    simp only [map_add]
    noncomm_ring
  map_smul' c δ := by
    change canonicalSectionDerivCLM p.1 (c • δ.1) * _ * _ + _ *
      canonicalAngleDerivAtCLM p.2.1 (c • δ.2.1) * _ + _ * _ *
        canonicalHermitianCLM (c • δ.2.2) = _
    simp only [map_smul, RingHom.id_apply]
    noncomm_ring
    module

noncomputable def canonicalAmbientDerivAtCLM {d : ℕ} (p : CanonicalAmbientCoords d) :
    CanonicalAmbientCoords d →L[ℝ] CMatrix d :=
  LinearMap.toContinuousLinearMap (canonicalAmbientDerivAtLinearMap p)

@[simp] theorem canonicalAmbientDerivAtCLM_apply {d : ℕ}
    (p δ : CanonicalAmbientCoords d) :
    canonicalAmbientDerivAtCLM p δ = canonicalSectionDerivCLM p.1 δ.1 *
        canonicalAngleMatrix p.2.1 * canonicalHermitianFactor p.2.2 +
      NormedSpace.exp (offdiagInputCLM p.1) * canonicalAngleDerivAtCLM p.2.1 δ.2.1 *
        canonicalHermitianFactor p.2.2 +
      NormedSpace.exp (offdiagInputCLM p.1) * canonicalAngleMatrix p.2.1 *
        canonicalHermitianCLM δ.2.2 := rfl

/-- Derivative maps with the normed product and Frobenius-matrix instances used by
Mathlib's bilinear calculus API. -/
abbrev CanonicalNormedDeriv (d : ℕ) :=
  @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
    (CanonicalAmbientCoords d)
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Prod.normedAddCommGroup.toAddCommMonoid
    (CMatrix d)
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
    Prod.normedSpace.toModule Matrix.frobeniusNormedSpace.toModule

@[simp] theorem canonical_mul_precompR_apply {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : CMatrix d) (L : E →L[ℝ] CMatrix d) (x : E) :
    ((ContinuousLinearMap.precompR E (ContinuousLinearMap.mul ℝ (CMatrix d)) M) L) x =
      M * L x := rfl

@[simp] theorem canonical_mul_precompL_apply {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : CMatrix d) (L : E →L[ℝ] CMatrix d) (x : E) :
    ((ContinuousLinearMap.precompL E (ContinuousLinearMap.mul ℝ (CMatrix d)) L) M) x =
      L x * M := rfl

/-- The explicit formula is the ordinary Fréchet derivative of the ambient map. -/
theorem hasFDerivAt_canonicalAmbientMap {d : ℕ} (p : CanonicalAmbientCoords d) :
    @HasFDerivAt ℝ _ (CanonicalAmbientCoords d)
      Prod.normedAddCommGroup.toAddCommGroup Prod.normedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (CMatrix d) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      canonicalAmbientMap (canonicalAmbientDerivAtCLM p) p := by
  let _ : AddCommGroup (CanonicalAmbientCoords d) := Prod.normedAddCommGroup.toAddCommGroup
  let _ : Module ℝ (CanonicalAmbientCoords d) := Prod.normedSpace.toModule
  let _ : TopologicalSpace (CanonicalAmbientCoords d) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let B : CMatrix d →L[ℝ] CMatrix d →L[ℝ] CMatrix d := ContinuousLinearMap.mul ℝ (CMatrix d)
  let S : CanonicalAmbientCoords d → CMatrix d := fun q => NormedSpace.exp (offdiagInputCLM q.1)
  let D : CanonicalAmbientCoords d → CMatrix d := fun q => canonicalAngleMatrix q.2.1
  let H : CanonicalAmbientCoords d → CMatrix d := fun q => canonicalHermitianFactor q.2.2
  let S' : CanonicalNormedDeriv d :=
    (canonicalSectionDerivCLM p.1).comp
      (ContinuousLinearMap.fst ℝ (OffDiagonalCoords d) ((Fin d → ℝ) × HermitianCoords d))
  let D' : CanonicalNormedDeriv d :=
    (canonicalAngleDerivAtCLM p.2.1).comp
      ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (HermitianCoords d)).comp
        (ContinuousLinearMap.snd ℝ (OffDiagonalCoords d) ((Fin d → ℝ) × HermitianCoords d)))
  let H' : CanonicalNormedDeriv d :=
    canonicalHermitianCLM.comp
      ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (HermitianCoords d)).comp
        (ContinuousLinearMap.snd ℝ (OffDiagonalCoords d) ((Fin d → ℝ) × HermitianCoords d)))
  have hS : @HasFDerivAt ℝ _ (CanonicalAmbientCoords d)
      Prod.normedAddCommGroup.toAddCommGroup Prod.normedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (CMatrix d) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace S S' p := by
    convert! (hasFDerivAt_exp_offdiagInput p.1).comp p hasFDerivAt_fst using 1
  have hD : @HasFDerivAt ℝ _ (CanonicalAmbientCoords d)
      Prod.normedAddCommGroup.toAddCommGroup Prod.normedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (CMatrix d) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace D D' p := by
    convert! (hasFDerivAt_canonicalAngleMatrix p.2.1).comp p hasFDerivAt_snd.fst using 1
  have hK : @HasFDerivAt ℝ _ (CanonicalAmbientCoords d)
      Prod.normedAddCommGroup.toAddCommGroup Prod.normedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (CMatrix d) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun q : CanonicalAmbientCoords d => canonicalHermitianCLM q.2.2) H' p :=
    canonicalHermitianCLM.hasFDerivAt.comp p hasFDerivAt_snd.snd
  have hH : @HasFDerivAt ℝ _ (CanonicalAmbientCoords d)
      Prod.normedAddCommGroup.toAddCommGroup Prod.normedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (CMatrix d) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace H H' p := by
    have h := (hasFDerivAt_const (x := p) (c := (1 : CMatrix d))).add hK
    erw [zero_add] at h
    have hfun : ((fun _ : CanonicalAmbientCoords d => (1 : CMatrix d)) +
        fun q => canonicalHermitianCLM q.2.2) = H := by
      funext q
      rfl
    rw [← hfun]
    exact h
  have hSD := B.hasFDerivAt_of_bilinear hS hD
  have hfull := B.hasFDerivAt_of_bilinear hSD hH
  have hderiv : fderiv ℝ (fun y => B (B (S y) (D y)) (H y)) p =
      canonicalAmbientDerivAtCLM p := by
    erw [hfull.fderiv]
    apply ContinuousLinearMap.ext
    intro δ
    erw [canonicalAmbientDerivAtCLM_apply]
    simp only [B, add_apply]
    dsimp [S, D, H, S', D', H']
    simp only [add_apply, canonical_mul_precompR_apply, canonical_mul_precompL_apply,
      ContinuousLinearMap.comp_apply, canonicalSectionDerivCLM_apply,
      canonicalAngleDerivAtCLM_apply, canonicalHermitianFactor]
    dsimp
    noncomm_ring
  have hcanonical := hfull.differentiableAt.hasFDerivAt
  erw [hderiv] at hcanonical
  unfold canonicalAmbientMap
  simpa [B, S, D, H, canonicalHermitianFactor,
    ContinuousLinearMap.mul_apply', Function.comp_def] using hcanonical

/-- Real-continuous-linear diagonal-matrix inclusion. -/
noncomputable def canonicalDiagonalCLM {d : ℕ} : (Fin d → ℂ) →L[ℝ] CMatrix d :=
  LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin d) ℝ ℂ)

@[simp] theorem canonicalDiagonalCLM_apply {d : ℕ} (z : Fin d → ℂ) :
    canonicalDiagonalCLM z = Matrix.diagonal z := rfl

/-- The ambient extension is smooth in ordinary Euclidean/matrix coordinates. -/
theorem contDiff_canonicalAmbientMap {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (canonicalAmbientMap (d := d)) := by
  have hS : ContDiff ℝ k (fun A : OffDiagonalCoords d =>
      NormedSpace.exp (offdiagInputCLM A)) :=
    contDiff_matrixExp_dexp.comp offdiagInputCLM.contDiff
  have hv : ContDiff ℝ k (fun θ : Fin d → ℝ => fun i =>
      Complex.exp (θ i * Complex.I)) := by
    apply contDiff_pi.2
    intro i
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)).mul
      contDiff_const).cexp
  have hθ : ContDiff ℝ k (canonicalAngleMatrix (d := d)) :=
    canonicalDiagonalCLM.contDiff.comp hv
  exact ((hS.comp contDiff_fst).mul (hθ.comp contDiff_snd.fst)).mul
    (contDiff_const.add (canonicalHermitianCLM.contDiff.comp contDiff_snd.snd))

/-- Ordinary inverse-function-theorem data at zero. -/
theorem hasFDerivAt_canonicalAmbientMap_zero {d : ℕ} :
    @HasFDerivAt ℝ _ (CanonicalAmbientCoords d)
      Prod.normedAddCommGroup.toAddCommGroup Prod.normedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (CMatrix d) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (canonicalAmbientMap (d := d))
      (canonicalAmbientDerivZero (d := d)).toContinuousLinearMap
      (0 : CanonicalAmbientCoords d) := by
  have h := hasFDerivAt_canonicalAmbientMap (0 : CanonicalAmbientCoords d)
  have heq : canonicalAmbientDerivAtCLM (0 : CanonicalAmbientCoords d) =
      (canonicalAmbientDerivZero (d := d)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro δ
    have hK0 : matrixOfHermitianCoords (0 : HermitianCoords d) = 0 :=
      map_zero canonicalHermitianCLM
    simp [canonicalAmbientDerivAtCLM_apply, canonicalAmbientDerivZero_apply,
      canonicalHermitianFactor, hK0]
  rwa [heq] at h

/-- The open locus on which the projected exponential derivative is invertible. -/
def canonicalDetRegularSet (d : ℕ) : Set (OffDiagonalCoords d) :=
  {A | (offdiagDexpT A).det ≠ 0}

theorem continuous_det_offdiagDexpT {d : ℕ} :
    Continuous (fun A : OffDiagonalCoords d => (offdiagDexpT A).det) :=
  ContinuousLinearMap.continuous_det.comp continuous_offdiagDexpT

theorem isOpen_canonicalDetRegularSet (d : ℕ) : IsOpen (canonicalDetRegularSet d) := by
  simpa [canonicalDetRegularSet] using
    (isOpen_ne (X := ℝ) (x := 0)).preimage continuous_det_offdiagDexpT

@[simp] theorem zero_mem_canonicalDetRegularSet (d : ℕ) :
    (0 : OffDiagonalCoords d) ∈ canonicalDetRegularSet d := by
  simp [canonicalDetRegularSet, ContinuousLinearMap.det]

/-- A positive radius controlling the projected exponential derivative. -/
theorem exists_canonical_radius (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : OffDiagonalCoords d) r ⊆ canonicalDetRegularSet d := by
  rcases Metric.isOpen_iff.mp (isOpen_canonicalDetRegularSet d) 0
    (zero_mem_canonicalDetRegularSet d) with ⟨r, hr, hball⟩
  exact ⟨r, hr, hball⟩

noncomputable def canonicalRadius (d : ℕ) : ℝ := Classical.choose (exists_canonical_radius d)

theorem canonicalRadius_pos (d : ℕ) : 0 < canonicalRadius d :=
  (Classical.choose_spec (exists_canonical_radius d)).1

theorem ball_canonicalRadius_subset (d : ℕ) :
    Metric.ball (0 : OffDiagonalCoords d) (canonicalRadius d) ⊆ canonicalDetRegularSet d :=
  (Classical.choose_spec (exists_canonical_radius d)).2

/-- The named controlled off-diagonal domain. -/
def canonicalOffdiagDomain (d : ℕ) : Set (OffDiagonalCoords d) :=
  Metric.ball 0 (canonicalRadius d)

theorem isOpen_canonicalOffdiagDomain (d : ℕ) : IsOpen (canonicalOffdiagDomain d) :=
  Metric.isOpen_ball

theorem isBounded_canonicalOffdiagDomain (d : ℕ) :
    Bornology.IsBounded (canonicalOffdiagDomain d) :=
  Metric.isBounded_ball

theorem zero_mem_canonicalOffdiagDomain (d : ℕ) :
    (0 : OffDiagonalCoords d) ∈ canonicalOffdiagDomain d :=
  Metric.mem_ball_self (canonicalRadius_pos d)

theorem nonempty_canonicalOffdiagDomain (d : ℕ) :
    (canonicalOffdiagDomain d).Nonempty :=
  ⟨0, zero_mem_canonicalOffdiagDomain d⟩

theorem canonicalOffdiagDomain_subset (d : ℕ) :
    canonicalOffdiagDomain d ⊆ canonicalDetRegularSet d :=
  ball_canonicalRadius_subset d

theorem det_offdiagDexpT_ne_zero_of_mem_canonicalDomain {d : ℕ}
    {A : OffDiagonalCoords d} (hA : A ∈ canonicalOffdiagDomain d) :
    (offdiagDexpT A).det ≠ 0 :=
  canonicalOffdiagDomain_subset d hA

/-- The absolute determinant weight used by the canonical section chart. -/
def canonicalWeight {d : ℕ} (A : OffDiagonalCoords d) : ℝ≥0∞ :=
  ENNReal.ofReal |(offdiagDexpT A).det|

theorem continuous_canonicalWeight {d : ℕ} : Continuous (canonicalWeight (d := d)) :=
  ENNReal.continuous_ofReal.comp (continuous_det_offdiagDexpT.abs)

theorem measurable_canonicalWeight {d : ℕ} : Measurable (canonicalWeight (d := d)) :=
  continuous_canonicalWeight.measurable

@[simp] theorem canonicalWeight_zero {d : ℕ} : canonicalWeight (0 : OffDiagonalCoords d) = 1 := by
  simp [canonicalWeight, ContinuousLinearMap.det]

theorem canonicalWeight_pos {d : ℕ} {A : OffDiagonalCoords d}
    (hA : A ∈ canonicalDetRegularSet d) : 0 < canonicalWeight A := by
  exact ENNReal.ofReal_pos.mpr (abs_pos.mpr hA)

/-- The determinant-weighted volume on an off-diagonal domain. -/
noncomputable def canonicalWeightedVolume {d : ℕ} (O : Set (OffDiagonalCoords d)) :
    Measure (OffDiagonalCoords d) :=
  (volume.restrict O).withDensity canonicalWeight

/-- Continuous determinant weights are integrable on every bounded set, using the
compact closure in the finite-dimensional proper space. -/
theorem integrableOn_canonicalWeight_of_isBounded {d : ℕ} {O : Set (OffDiagonalCoords d)}
    (hO : Bornology.IsBounded O) :
    IntegrableOn (fun A : OffDiagonalCoords d => |(offdiagDexpT A).det|) O volume := by
  have hcompact : IsCompact (closure O) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hO.closure
  exact (continuous_det_offdiagDexpT.abs.continuousOn.integrableOn_compact hcompact).mono_set
    subset_closure

theorem canonicalWeightedVolume_univ_ne_top {d : ℕ} {O : Set (OffDiagonalCoords d)}
    (hO : Bornology.IsBounded O) : canonicalWeightedVolume O Set.univ ≠ ∞ := by
  rw [canonicalWeightedVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_canonicalWeight_of_isBounded hO
  exact (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
    (Filter.Eventually.of_forall fun A => abs_nonneg (offdiagDexpT A).det)).2 hint

theorem canonicalWeightedVolume_lt_top {d : ℕ} {O : Set (OffDiagonalCoords d)}
    (hO : Bornology.IsBounded O) (s : Set (OffDiagonalCoords d)) :
    canonicalWeightedVolume O s < ∞ :=
  (measure_mono (Set.subset_univ s)).trans_lt (lt_top_iff_ne_top.mpr
    (canonicalWeightedVolume_univ_ne_top hO))

/-- Nonempty open subsets of the regular locus have strictly positive weighted mass. -/
theorem canonicalWeightedVolume_pos_of_isOpen {d : ℕ} {O s : Set (OffDiagonalCoords d)}
    (hsO : s ⊆ O) (hreg : O ⊆ canonicalDetRegularSet d)
    (hs : IsOpen s) (hne : s.Nonempty) : 0 < canonicalWeightedVolume O s := by
  have hsmeas : MeasurableSet s := hs.measurableSet
  rw [canonicalWeightedVolume, withDensity_apply _ hsmeas]
  apply (setLIntegral_pos_iff measurable_canonicalWeight).2
  have hsupp : Function.support (canonicalWeight (d := d)) ∩ s = s := by
    apply Set.inter_eq_right.mpr
    intro A hA
    exact ne_of_gt (canonicalWeight_pos (hreg (hsO hA)))
  rw [Measure.restrict_apply (measurableSet_support measurable_canonicalWeight |>.inter hsmeas),
    hsupp, Set.inter_eq_left.mpr hsO]
  exact hs.measure_pos volume hne

theorem canonicalWeightedVolume_canonicalDomain_univ_ne_top (d : ℕ) :
    canonicalWeightedVolume (canonicalOffdiagDomain d) Set.univ ≠ ∞ :=
  canonicalWeightedVolume_univ_ne_top (isBounded_canonicalOffdiagDomain d)

theorem canonicalWeightedVolume_canonicalDomain_pos_of_isOpen {d : ℕ}
    {s : Set (OffDiagonalCoords d)} (hs : s ⊆ canonicalOffdiagDomain d)
    (hopen : IsOpen s) (hne : s.Nonempty) :
    0 < canonicalWeightedVolume (canonicalOffdiagDomain d) s :=
  canonicalWeightedVolume_pos_of_isOpen hs (canonicalOffdiagDomain_subset d) hopen hne

/-- The ordinary Euclidean/matrix inverse-function-theorem chart at the identity. -/
noncomputable def canonicalAmbientLocalChart (d : ℕ) :
    OpenPartialHomeomorph (CanonicalAmbientCoords d) (CMatrix d) :=
  (contDiff_canonicalAmbientMap (d := d) (k := 1)).contDiffAt.toOpenPartialHomeomorph
    canonicalAmbientMap hasFDerivAt_canonicalAmbientMap_zero one_ne_zero

@[simp] theorem canonicalAmbientLocalChart_apply {d : ℕ} (p : CanonicalAmbientCoords d) :
    canonicalAmbientLocalChart d p = canonicalAmbientMap p := rfl

theorem zero_mem_canonicalAmbientLocalChart_source (d : ℕ) :
    (0 : CanonicalAmbientCoords d) ∈ (canonicalAmbientLocalChart d).source :=
  (contDiff_canonicalAmbientMap (d := d) (k := 1)).contDiffAt.mem_toOpenPartialHomeomorph_source
    hasFDerivAt_canonicalAmbientMap_zero one_ne_zero

theorem one_mem_canonicalAmbientLocalChart_target (d : ℕ) :
    (1 : CMatrix d) ∈ (canonicalAmbientLocalChart d).target := by
  have h := (contDiff_canonicalAmbientMap (d := d) (k := 1)).contDiffAt.image_mem_toOpenPartialHomeomorph_target
    hasFDerivAt_canonicalAmbientMap_zero one_ne_zero
  simpa only [canonicalAmbientLocalChart, canonicalAmbientMap_zero] using h

theorem canonicalAmbientLocalChart_apply_symm_apply {d : ℕ} {M : CMatrix d}
    (hM : M ∈ (canonicalAmbientLocalChart d).target) :
    canonicalAmbientLocalChart d ((canonicalAmbientLocalChart d).symm M) = M :=
  (canonicalAmbientLocalChart d).right_inv hM

theorem canonicalAmbientLocalChart_symm_apply_apply {d : ℕ} {p : CanonicalAmbientCoords d}
    (hp : p ∈ (canonicalAmbientLocalChart d).source) :
    (canonicalAmbientLocalChart d).symm (canonicalAmbientLocalChart d p) = p :=
  (canonicalAmbientLocalChart d).left_inv hp

/-- The ambient local inverse is `C¹` at the identity in ordinary matrix coordinates. -/
theorem contDiffAt_canonicalAmbientLocalChart_symm (d : ℕ) :
    ContDiffAt ℝ 1 (canonicalAmbientLocalChart d).symm 1 := by
  have h := (contDiff_canonicalAmbientMap (d := d) (k := 1)).contDiffAt.to_localInverse
    hasFDerivAt_canonicalAmbientMap_zero one_ne_zero
  change ContDiffAt ℝ 1 (canonicalAmbientLocalChart d).symm (canonicalAmbientMap 0) at h
  simpa only [canonicalAmbientMap_zero] using h

/-- Relative section matrix `S(B)⁻¹S(A)`, written using ordinary matrix exponentials. -/
noncomputable def canonicalRelativeMatrix {d : ℕ}
    (p : OffDiagonalCoords d × OffDiagonalCoords d) : CMatrix d :=
  NormedSpace.exp (-offdiagInputCLM p.2) * NormedSpace.exp (offdiagInputCLM p.1)

noncomputable def canonicalRelativeEntry {d : ℕ}
    (p : OffDiagonalCoords d × OffDiagonalCoords d) (i : Fin d) : ℂ :=
  canonicalRelativeMatrix p i i

@[simp] theorem canonicalRelativeMatrix_zero {d : ℕ} :
    canonicalRelativeMatrix (0 : OffDiagonalCoords d × OffDiagonalCoords d) = 1 := by
  simp [canonicalRelativeMatrix]

@[simp] theorem canonicalRelativeEntry_zero {d : ℕ} (i : Fin d) :
    canonicalRelativeEntry (0 : OffDiagonalCoords d × OffDiagonalCoords d) i = 1 := by
  simp [canonicalRelativeEntry]

theorem continuous_canonicalRelativeMatrix {d : ℕ} :
    Continuous (canonicalRelativeMatrix (d := d)) := by
  apply Continuous.mul
  · exact (contDiff_matrixExp_dexp (d := d) (k := 0)).continuous.comp
      ((offdiagInputCLM.continuous.comp continuous_snd).neg)
  · exact (contDiff_matrixExp_dexp (d := d) (k := 0)).continuous.comp
      (offdiagInputCLM.continuous.comp continuous_fst)

theorem continuous_canonicalRelativeEntry {d : ℕ} (i : Fin d) :
    Continuous (fun p : OffDiagonalCoords d × OffDiagonalCoords d => canonicalRelativeEntry p i) :=
  continuous_canonicalRelativeMatrix.matrix_elem i i

/-- Small relative sections have diagonal entries with small principal arguments. -/
theorem exists_canonical_phaseControlRadius (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ A B : OffDiagonalCoords d, ‖A‖ < ρ → ‖B‖ < ρ → ∀ i,
      |Complex.arg (canonicalRelativeEntry (A, B) i)| < ε := by
  have hset : {x : ℝ | |x| < ε} ∈ 𝓝 (0 : ℝ) := by
    rw [show {x : ℝ | |x| < ε} = Metric.ball 0 ε by
      ext x
      simp [Metric.mem_ball]]
    exact Metric.ball_mem_nhds 0 hε
  have h₁ : (1 : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    constructor
    · simp only [Complex.arg_one]
      exact Ne.symm Real.pi_ne_zero
    · exact one_ne_zero
  have hev : ∀ᶠ p in 𝓝 (0 : OffDiagonalCoords d × OffDiagonalCoords d), ∀ i,
      |Complex.arg (canonicalRelativeEntry p i)| < ε := by
    apply Filter.eventually_all.2
    intro i
    have hcont : ContinuousAt (fun p : OffDiagonalCoords d × OffDiagonalCoords d =>
        Complex.arg (canonicalRelativeEntry p i)) 0 := by
      simpa only [Function.comp_def] using (Complex.continuousAt_arg h₁).comp_of_eq
        (continuous_canonicalRelativeEntry i).continuousAt (canonicalRelativeEntry_zero i)
    have hset' : {x : ℝ | |x| < ε} ∈ 𝓝
        (Complex.arg (canonicalRelativeEntry (0 : OffDiagonalCoords d × OffDiagonalCoords d) i)) := by
      simpa only [canonicalRelativeEntry_zero, Complex.arg_one] using hset
    exact hcont.eventually hset'
  rcases Metric.mem_nhds_iff.mp hev with ⟨ρ, hρ, hball⟩
  refine ⟨ρ, hρ, fun A B hA hB i => hball ?_ i⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk]
  exact max_lt hA hB

/-- A radius whose ambient-coordinate ball lies in the zero-IFT source. -/
theorem exists_canonicalIFTRadius (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : CanonicalAmbientCoords d) r ⊆
      (canonicalAmbientLocalChart d).source := by
  rcases Metric.isOpen_iff.mp (canonicalAmbientLocalChart d).open_source 0
    (zero_mem_canonicalAmbientLocalChart_source d) with ⟨r, hr, hball⟩
  exact ⟨r, hr, hball⟩

noncomputable def canonicalIFTRadius (d : ℕ) : ℝ := Classical.choose (exists_canonicalIFTRadius d)

theorem canonicalIFTRadius_pos (d : ℕ) : 0 < canonicalIFTRadius d :=
  (Classical.choose_spec (exists_canonicalIFTRadius d)).1

theorem ball_canonicalIFTRadius_subset (d : ℕ) :
    Metric.ball (0 : CanonicalAmbientCoords d) (canonicalIFTRadius d) ⊆
      (canonicalAmbientLocalChart d).source :=
  (Classical.choose_spec (exists_canonicalIFTRadius d)).2

/-- Angle radius used for principal-argument lifts of relative phases. -/
noncomputable def canonicalAngleRadius (d : ℕ) : ℝ := min (canonicalIFTRadius d) (Real.pi / 2)

theorem canonicalAngleRadius_pos (d : ℕ) : 0 < canonicalAngleRadius d := by
  exact lt_min (canonicalIFTRadius_pos d) (by positivity)

theorem canonicalAngleRadius_le_IFT (d : ℕ) : canonicalAngleRadius d ≤ canonicalIFTRadius d :=
  min_le_left _ _

theorem canonicalAngleRadius_le_pi_div_two (d : ℕ) : canonicalAngleRadius d ≤ Real.pi / 2 :=
  min_le_right _ _

/-- Off-diagonal radius for full section--phase injectivity. -/
noncomputable def canonicalPhaseControlRadius (d : ℕ) : ℝ :=
  Classical.choose (exists_canonical_phaseControlRadius d (canonicalAngleRadius_pos d))

theorem canonicalPhaseControlRadius_pos (d : ℕ) : 0 < canonicalPhaseControlRadius d :=
  (Classical.choose_spec (exists_canonical_phaseControlRadius d (canonicalAngleRadius_pos d))).1

theorem canonicalPhaseControlRadius_control {d : ℕ} {A B : OffDiagonalCoords d}
    (hA : ‖A‖ < canonicalPhaseControlRadius d) (hB : ‖B‖ < canonicalPhaseControlRadius d) (i : Fin d) :
    |Complex.arg (canonicalRelativeEntry (A, B) i)| < canonicalAngleRadius d :=
  (Classical.choose_spec (exists_canonical_phaseControlRadius d (canonicalAngleRadius_pos d))).2
    A B hA hB i

noncomputable def canonicalChartRadius (d : ℕ) : ℝ :=
  min (canonicalRadius d) (min (canonicalIFTRadius d) (canonicalPhaseControlRadius d))

theorem canonicalChartRadius_pos (d : ℕ) : 0 < canonicalChartRadius d := by
  exact lt_min (canonicalRadius_pos d)
    (lt_min (canonicalIFTRadius_pos d) (canonicalPhaseControlRadius_pos d))

theorem canonicalChartRadius_le_det (d : ℕ) : canonicalChartRadius d ≤ canonicalRadius d :=
  min_le_left _ _

theorem canonicalChartRadius_le_IFT (d : ℕ) : canonicalChartRadius d ≤ canonicalIFTRadius d :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem canonicalChartRadius_le_phaseControl (d : ℕ) :
    canonicalChartRadius d ≤ canonicalPhaseControlRadius d :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- The controlled domain used by the full section--phase chart. -/
def canonicalChartDomain (d : ℕ) : Set (OffDiagonalCoords d) := Metric.ball 0 (canonicalChartRadius d)

theorem isOpen_canonicalChartDomain (d : ℕ) : IsOpen (canonicalChartDomain d) := Metric.isOpen_ball

theorem isBounded_canonicalChartDomain (d : ℕ) : Bornology.IsBounded (canonicalChartDomain d) :=
  Metric.isBounded_ball

theorem zero_mem_canonicalChartDomain (d : ℕ) : (0 : OffDiagonalCoords d) ∈ canonicalChartDomain d :=
  Metric.mem_ball_self (canonicalChartRadius_pos d)

theorem nonempty_canonicalChartDomain (d : ℕ) : (canonicalChartDomain d).Nonempty :=
  ⟨0, zero_mem_canonicalChartDomain d⟩

theorem canonicalChartDomain_subset_det (d : ℕ) : canonicalChartDomain d ⊆ canonicalDetRegularSet d :=
  (Metric.ball_subset_ball (canonicalChartRadius_le_det d)).trans (canonicalOffdiagDomain_subset d)

theorem canonicalChartDomain_subset_offdiagDomain (d : ℕ) :
    canonicalChartDomain d ⊆ canonicalOffdiagDomain d :=
  Metric.ball_subset_ball (canonicalChartRadius_le_det d)

theorem det_offdiagDexpT_ne_zero_of_mem_chartDomain {d : ℕ} {A : OffDiagonalCoords d}
    (hA : A ∈ canonicalChartDomain d) : (offdiagDexpT A).det ≠ 0 :=
  canonicalChartDomain_subset_det d hA

theorem norm_lt_canonicalIFTRadius_of_mem_chartDomain {d : ℕ} {A : OffDiagonalCoords d}
    (hA : A ∈ canonicalChartDomain d) : ‖A‖ < canonicalIFTRadius d := by
  have h : ‖A‖ < canonicalChartRadius d := by simpa [canonicalChartDomain, Metric.mem_ball,
    dist_zero_right] using hA
  exact h.trans_le (canonicalChartRadius_le_IFT d)

theorem canonicalRelativeEntry_arg_lt_angleRadius {d : ℕ} {A B : OffDiagonalCoords d}
    (hA : A ∈ canonicalChartDomain d) (hB : B ∈ canonicalChartDomain d) (i : Fin d) :
    |Complex.arg (canonicalRelativeEntry (A, B) i)| < canonicalAngleRadius d := by
  apply canonicalPhaseControlRadius_control (i := i)
  · have h : ‖A‖ < canonicalChartRadius d := by simpa [canonicalChartDomain, Metric.mem_ball,
      dist_zero_right] using hA
    exact h.trans_le (canonicalChartRadius_le_phaseControl d)
  · have h : ‖B‖ < canonicalChartRadius d := by simpa [canonicalChartDomain, Metric.mem_ball,
      dist_zero_right] using hB
    exact h.trans_le (canonicalChartRadius_le_phaseControl d)

/-- Explicit membership in the zero-IFT source from separate section and angle bounds. -/
theorem canonicalAmbient_mem_source_of_norm_lt {d : ℕ} {A : OffDiagonalCoords d} {θ : Fin d → ℝ}
    (hA : ‖A‖ < canonicalIFTRadius d) (hθ : ‖θ‖ < canonicalIFTRadius d) :
    (A, θ, 0) ∈ (canonicalAmbientLocalChart d).source := by
  apply ball_canonicalIFTRadius_subset d
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg θ)]
  exact max_lt hA hθ

theorem canonicalWeightedVolume_chartDomain_univ_ne_top (d : ℕ) :
    canonicalWeightedVolume (canonicalChartDomain d) Set.univ ≠ ∞ :=
  canonicalWeightedVolume_univ_ne_top (isBounded_canonicalChartDomain d)

theorem canonicalWeightedVolume_chartDomain_pos_of_isOpen {d : ℕ} {s : Set (OffDiagonalCoords d)}
    (hs : s ⊆ canonicalChartDomain d) (hopen : IsOpen s) (hne : s.Nonempty) :
    0 < canonicalWeightedVolume (canonicalChartDomain d) s :=
  canonicalWeightedVolume_pos_of_isOpen hs (canonicalChartDomain_subset_det d) hopen hne

/-- Circle phases associated with real angle coordinates. -/
noncomputable def canonicalAnglePhase {d : ℕ} (θ : Fin d → ℝ) : DiagonalPhase d :=
  fun i => Circle.exp (θ i)

theorem continuous_canonicalAnglePhase {d : ℕ} : Continuous (canonicalAnglePhase (d := d)) := by
  exact continuous_pi fun i => Circle.exp.continuous.comp (continuous_apply i)

theorem measurable_canonicalAnglePhase {d : ℕ} : Measurable (canonicalAnglePhase (d := d)) :=
  continuous_canonicalAnglePhase.measurable

theorem canonicalAngleMatrix_eq_diagonalPhaseMatrix {d : ℕ} (θ : Fin d → ℝ) :
    canonicalAngleMatrix θ = (diagonalPhaseMatrix (canonicalAnglePhase θ) : CMatrix d) := rfl

@[simp] theorem offdiagSpectralUnitary_zero_canonical {d : ℕ} :
    offdiagSpectralUnitary (0 : OffDiagonalCoords d) = 1 := by
  apply Subtype.ext
  simp [coe_offdiagSpectralUnitary]

@[simp] theorem diagonalPhaseMatrix_one_canonical {d : ℕ} :
    diagonalPhaseMatrix (1 : DiagonalPhase d) = 1 := by
  apply Subtype.ext
  simp [diagonalPhaseMatrix_coe, Matrix.diagonal_one]

theorem diagonalPhaseMatrix_mul_canonical {d : ℕ} (s t : DiagonalPhase d) :
    diagonalPhaseMatrix (s * t) = diagonalPhaseMatrix s * diagonalPhaseMatrix t := by
  apply Subtype.ext
  simpa only [diagonalPhaseMatrix_coe, Submonoid.coe_mul, Pi.mul_apply, Circle.coe_mul] using
    (Matrix.diagonal_mul_diagonal (fun i => (s i : ℂ)) (fun i => (t i : ℂ))).symm

@[simp] theorem diagonalPhaseMatrix_inv_canonical {d : ℕ} (s : DiagonalPhase d) :
    diagonalPhaseMatrix s⁻¹ = (diagonalPhaseMatrix s)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← diagonalPhaseMatrix_mul_canonical, inv_mul_cancel, diagonalPhaseMatrix_one_canonical]

@[simp] theorem star_canonicalAngleMatrix {d : ℕ} (θ : Fin d → ℝ) :
    star (canonicalAngleMatrix θ) = canonicalAngleMatrix (-θ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [canonicalAngleMatrix, RCLike.star_def, ← Complex.exp_conj]
  · simp [canonicalAngleMatrix, h, Ne.symm h]

@[simp] theorem canonicalAngleMatrix_mul_neg {d : ℕ} (θ : Fin d → ℝ) :
    canonicalAngleMatrix θ * canonicalAngleMatrix (-θ) = 1 := by
  rw [canonicalAngleMatrix, canonicalAngleMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [← Complex.exp_add]
  · simp [h]

@[simp] theorem canonicalAngleMatrix_neg_mul {d : ℕ} (θ : Fin d → ℝ) :
    canonicalAngleMatrix (-θ) * canonicalAngleMatrix θ = 1 := by
  rw [canonicalAngleMatrix, canonicalAngleMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [← Complex.exp_add]
  · simp [h]

theorem canonicalAngleDerivAtCLM_eq_mul {d : ℕ} (θ φ : Fin d → ℝ) :
    canonicalAngleDerivAtCLM θ φ = canonicalAngleMatrix θ * canonicalAngleDerivCLM φ := by
  rw [canonicalAngleMatrix, canonicalAngleDerivAtCLM_apply, canonicalAngleDerivCLM_apply,
    Matrix.diagonal_mul_diagonal]

/-- The left-trivialized exponential derivative preserves skew-adjointness on the
section tangent space. -/
theorem star_dexpLeftCLM_offdiagInput {d : ℕ} (A B : OffDiagonalCoords d) :
    star (dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B)) =
      -dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) := by
  let A₀ := offdiagInputCLM A
  let B₀ := offdiagInputCLM B
  have hline : HasDerivAt (fun s : ℝ => NormedSpace.exp (A₀ + s • B₀))
      (fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A₀ B₀) 0 :=
    ((contDiff_matrixExp_dexp (d := d) (k := 1)).differentiable one_ne_zero
      A₀).hasFDerivAt.hasLineDerivAt B₀
  have hstar : HasDerivAt (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)))
      (star (fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A₀ B₀)) 0 := by
    convert! (starL' ℝ : CMatrix d ≃L[ℝ] CMatrix d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      0 hline using 1
  have hprod := hstar.mul hline
  have hfun : (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)) *
      NormedSpace.exp (A₀ + s • B₀)) = (fun _ => (1 : CMatrix d)) := by
    funext s
    have hM : A₀ + s • B₀ = offdiagInputCLM (A + s • B) := by
      simp only [A₀, B₀, map_add, map_smul]
    have hu : NormedSpace.exp (A₀ + s • B₀) ∈ unitary (CMatrix d) := by
      apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      rw [skewAdjoint.mem_iff, hM, spectral_offdiagInput_skew]
    exact Unitary.coe_star_mul_self ⟨NormedSpace.exp (A₀ + s • B₀), hu⟩
  change HasDerivAt (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)) *
    NormedSpace.exp (A₀ + s • B₀)) _ 0 at hprod
  rw [hfun] at hprod
  have hzero := hprod.unique (hasDerivAt_const (0 : ℝ) (1 : CMatrix d))
  simp only [zero_smul, add_zero] at hzero
  have hExpNeg : NormedSpace.exp (-A₀) = star (NormedSpace.exp A₀) := by
    have hskew : star A₀ = -A₀ := spectral_offdiagInput_skew A
    change NormedSpace.exp (-A₀) = (NormedSpace.exp A₀)ᴴ
    calc
      NormedSpace.exp (-A₀) = NormedSpace.exp (star A₀) := congrArg _ hskew.symm
      _ = (NormedSpace.exp A₀)ᴴ := Matrix.exp_conjTranspose A₀
  rw [dexpLeftCLM_apply, hExpNeg, star_mul, star_star]
  change star (fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A₀ B₀) * NormedSpace.exp A₀ =
    -(star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A₀ B₀)
  calc
    _ = (star (fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A₀ B₀) * NormedSpace.exp A₀ +
        star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A₀ B₀) -
          star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A₀ B₀ := by
            abel
    _ = _ := by rw [hzero]; noncomm_ring

theorem canonicalAngleMatrix_mul_angleDeriv {d : ℕ} (θ φ : Fin d → ℝ) :
    canonicalAngleMatrix θ * canonicalAngleDerivCLM φ =
      canonicalAngleDerivCLM φ * canonicalAngleMatrix θ := by
  rw [canonicalAngleMatrix, canonicalAngleDerivCLM_apply,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- At a regular section--phase point, the ambient derivative is injective.  After
cancelling the exponential and diagonal-phase factors, the zero-derivative
 decomposition first recovers `offdiagDexpT A δA`; subtracting the skew diagonal
then recovers the phase angle, and the self-adjoint summand recovers the Hermitian
complement. -/
theorem canonicalAmbientDerivAtLinearMap_injective {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) :
    Function.Injective (canonicalAmbientDerivAtLinearMap (A, θ, 0)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro δ hδ
  let X : CMatrix d := offdiagInputCLM A
  let S : CMatrix d := NormedSpace.exp X
  let D : CMatrix d := canonicalAngleMatrix θ
  let Dn : CMatrix d := canonicalAngleMatrix (-θ)
  let L : CMatrix d := dexpLeftCLM X (offdiagInputCLM δ.1)
  let J : CMatrix d := canonicalAngleDerivCLM δ.2.1
  let K : CMatrix d := canonicalHermitianCLM δ.2.2
  let K' : CMatrix d := D * K * Dn
  let ψ : Fin d → ℝ := fun i => (L i i).im
  have hmatrix0 : matrixOfHermitianCoords (0 : HermitianCoords d) = 0 :=
    map_zero canonicalHermitianCLM
  have hcoords0 : hermitianCoordsOfMatrix (0 : CMatrix d) = 0 :=
    map_zero canonicalHermitianCoordsLinearMap
  have hSD : NormedSpace.exp (-X) * S = (1 : CMatrix d) := by
    dsimp [S]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left]
    simp
  have hDDn : D * Dn = (1 : CMatrix d) := canonicalAngleMatrix_mul_neg θ
  have hDnD : Dn * D = (1 : CMatrix d) := canonicalAngleMatrix_neg_mul θ
  have hJD : J * D = D * J := (canonicalAngleMatrix_mul_angleDeriv θ δ.2.1).symm
  have hK : star K = K := star_canonicalHermitianCLM δ.2.2
  have hderiv : canonicalAmbientDerivAtLinearMap (A, θ, 0) δ =
      S * ((L + J + K') * D) := by
    change canonicalSectionDerivCLM A δ.1 * D * canonicalHermitianFactor 0 +
      S * canonicalAngleDerivAtCLM θ δ.2.1 * canonicalHermitianFactor 0 +
        S * D * canonicalHermitianCLM δ.2.2 = _
    simp only [canonicalHermitianFactor, hmatrix0, mul_one, add_zero,
      canonicalSectionDerivCLM_apply, canonicalAngleDerivAtCLM_eq_mul]
    change S * L * D + S * (D * J) + S * D * K = S * ((L + J + K') * D)
    have hKD : D * K * Dn * D = D * K := by
      calc
        D * K * Dn * D = D * K * (Dn * D) := by rw [Matrix.mul_assoc]
        _ = D * K := by rw [hDnD, mul_one]
    calc
      _ = S * (L * D + D * J + D * K) := by
        simp only [mul_add, Matrix.mul_assoc]
      _ = S * (L * D + J * D + D * K * Dn * D) := by rw [hJD, hKD]
      _ = _ := by
        dsimp only [K']
        simp only [add_mul, mul_add, Matrix.mul_assoc, hDnD, mul_one]
  have hn : L + J + K' = 0 := by
    calc
      L + J + K' = (NormedSpace.exp (-X) * S) * (L + J + K') * (D * Dn) := by
        rw [hSD, hDDn]
        simp
      _ = NormedSpace.exp (-X) * (S * ((L + J + K') * D)) * Dn := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [← hderiv, hδ]; simp
  have hLskew : star L = -L := star_dexpLeftCLM_offdiagInput A δ.1
  have hK' : star K' = K' := by
    dsimp only [K', D, Dn]
    simp only [star_mul, star_canonicalAngleMatrix, hK, neg_neg, Matrix.mul_assoc]
  have hdecomp : L = offdiagInputCLM (offdiagDexpT A δ.1) +
      Matrix.diagonal (fun i => L i i) := by
    exact spectral_offdiag_decompose hLskew
  have hψ : canonicalAngleDerivCLM ψ = Matrix.diagonal (fun i => L i i) :=
    canonicalAngleDeriv_recover_of_skew hLskew
  let q : CanonicalAmbientCoords d :=
    (offdiagDexpT A δ.1, δ.2.1 + ψ, hermitianCoordsOfMatrix K')
  have hq : canonicalAmbientDerivZeroLinearMap q = 0 := by
    change offdiagInputCLM (offdiagDexpT A δ.1) +
      canonicalAngleDerivCLM (δ.2.1 + ψ) +
        matrixOfHermitianCoords (hermitianCoordsOfMatrix K') = 0
    rw [map_add, hψ, matrixOfHermitianCoords_hermitianCoordsOfMatrix _ hK']
    change offdiagInputCLM (offdiagDexpT A δ.1) +
      (J + Matrix.diagonal (fun i => L i i)) + K' = 0
    calc
      _ = (offdiagInputCLM (offdiagDexpT A δ.1) +
          Matrix.diagonal (fun i => L i i)) + J + K' := by abel
      _ = L + J + K' := by rw [← hdecomp]
      _ = 0 := hn
  have hq0 : q = 0 := by
    apply (canonicalAmbientDerivZero (d := d)).injective
    change canonicalAmbientDerivZeroLinearMap q = canonicalAmbientDerivZeroLinearMap 0
    rw [hq, map_zero]
  have hT : offdiagDexpT A δ.1 = 0 := congrArg Prod.fst hq0
  have hδA : δ.1 = 0 := by
    apply ((offdiagDexpT A).toContinuousLinearEquivOfDetNeZero hA).injective
    simpa using hT
  have hL0 : L = 0 := by
    dsimp [L]
    rw [hδA]
    simp
  have hψ0 : ψ = 0 := by
    funext i
    simp [ψ, hL0]
  have hδθ : δ.2.1 = 0 := by
    have h := congrArg (fun p : CanonicalAmbientCoords d => p.2.1) hq0
    change δ.2.1 + ψ = 0 at h
    simpa [hψ0] using h
  have hcoords : hermitianCoordsOfMatrix K' = 0 := by
    exact congrArg (fun p : CanonicalAmbientCoords d => p.2.2) hq0
  have hK'0 : K' = 0 := by
    have h := congrArg matrixOfHermitianCoords hcoords
    simpa [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ hK', hmatrix0] using h
  have hK0 : K = 0 := by
    calc
      K = (Dn * D) * K * (Dn * D) := by rw [hDnD]; simp
      _ = Dn * K' * D := by dsimp [K']; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hK'0]; simp
  have hδK : δ.2.2 = 0 := by
    have h := congrArg hermitianCoordsOfMatrix hK0
    simpa [K, canonicalHermitianCLM_apply, hermitianCoordsOfMatrix_matrixOfHermitianCoords,
      hcoords0] using h
  exact Prod.ext hδA (Prod.ext hδθ hδK)

/-- The arbitrary-point ambient derivative as a continuous linear equivalence. -/
noncomputable def canonicalAmbientDerivAt {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) :
    CanonicalAmbientCoords d ≃L[ℝ] CMatrix d :=
  (LinearEquiv.ofBijective (canonicalAmbientDerivAtLinearMap (A, θ, 0))
    ⟨canonicalAmbientDerivAtLinearMap_injective hA θ,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (canonicalAmbientDerivZero (d := d)).toLinearEquiv.finrank_eq).mp
          (canonicalAmbientDerivAtLinearMap_injective hA θ)⟩).toContinuousLinearEquiv

@[simp] theorem canonicalAmbientDerivAt_apply {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) (δ : CanonicalAmbientCoords d) :
    canonicalAmbientDerivAt hA θ δ = canonicalAmbientDerivAtCLM (A, θ, 0) δ := rfl

/-- Ordinary inverse-function-theorem derivative at an arbitrary regular
section--phase point. -/
theorem hasFDerivAt_canonicalAmbientMap_regular {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) :
    @HasFDerivAt ℝ _ (CanonicalAmbientCoords d)
      Prod.normedAddCommGroup.toAddCommGroup Prod.normedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (CMatrix d) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (canonicalAmbientMap (d := d))
      (canonicalAmbientDerivAt hA θ).toContinuousLinearMap
      (A, θ, 0) := by
  have h := hasFDerivAt_canonicalAmbientMap (A, θ, (0 : HermitianCoords d))
  have heq : canonicalAmbientDerivAtCLM (A, θ, (0 : HermitianCoords d)) =
      (canonicalAmbientDerivAt hA θ).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro δ
    rfl
  rwa [heq] at h

/-- The exponential section takes values in the unitary group. -/
theorem canonicalSection_exp_mem_unitary {d : ℕ} (A : OffDiagonalCoords d) :
    NormedSpace.exp (offdiagInputCLM A) ∈ unitary (CMatrix d) := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, spectral_offdiagInput_skew]

theorem canonicalAngleMatrix_mem_unitary {d : ℕ} (θ : Fin d → ℝ) :
    canonicalAngleMatrix θ ∈ unitary (CMatrix d) := by
  rw [Unitary.mem_iff]
  simp

/-- Cancel the unitary section and phase factors from an ambient output. -/
theorem canonicalHermitianFactor_mem_unitary_of_ambient {d : ℕ}
    {A : OffDiagonalCoords d} {θ : Fin d → ℝ} {K : HermitianCoords d} {U : CMatrix d}
    (hU : canonicalAmbientMap (A, θ, K) = U) (hUunit : U ∈ unitary (CMatrix d)) :
    canonicalHermitianFactor K ∈ unitary (CMatrix d) := by
  have hSD : NormedSpace.exp (offdiagInputCLM A) * canonicalAngleMatrix θ ∈
      unitary (CMatrix d) :=
    (unitary (CMatrix d)).mul_mem (canonicalSection_exp_mem_unitary A)
      (canonicalAngleMatrix_mem_unitary θ)
  have hcancel : star (NormedSpace.exp (offdiagInputCLM A) * canonicalAngleMatrix θ) * U =
      canonicalHermitianFactor K := by
    rw [← hU]
    change star (NormedSpace.exp (offdiagInputCLM A) * canonicalAngleMatrix θ) *
      (NormedSpace.exp (offdiagInputCLM A) * canonicalAngleMatrix θ *
        canonicalHermitianFactor K) = _
    calc
      _ = (star (NormedSpace.exp (offdiagInputCLM A) * canonicalAngleMatrix θ) *
          (NormedSpace.exp (offdiagInputCLM A) * canonicalAngleMatrix θ)) *
            canonicalHermitianFactor K := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(Unitary.mem_iff.mp hSD).1, one_mul]
  rw [← hcancel]
  exact (unitary (CMatrix d)).mul_mem (Unitary.star_mem hSD) hUunit

/-- A Hermitian unitary factor sufficiently close to the identity is the identity. -/
theorem canonicalHermitianCoords_eq_zero_of_mem_unitary {d : ℕ} {K : HermitianCoords d}
    (hH : canonicalHermitianFactor K ∈ unitary (CMatrix d))
    (hnorm : ‖matrixOfHermitianCoords K‖ < 2) : K = 0 := by
  let N : CMatrix d := matrixOfHermitianCoords K
  let H : CMatrix d := canonicalHermitianFactor K
  have hHerm : star H = H := by
    dsimp [H, canonicalHermitianFactor]
    rw [star_add, star_one]
    congr 1
    exact star_canonicalHermitianCLM K
  have hsq : H * H = 1 := by
    calc
      H * H = H * star H := by rw [hHerm]
      _ = 1 := (Unitary.mem_iff.mp hH).2
  have hfactor : (H - 1) * (H + 1) = 0 := by
    calc
      (H - 1) * (H + 1) = H * H - 1 := by noncomm_ring
      _ = 0 := by rw [hsq, sub_self]
  have hn : ‖-((2 : ℝ)⁻¹ • N)‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hN : ‖N‖ < 2 := hnorm
    dsimp [N] at *
    norm_num at *
    linarith
  have hu : IsUnit (1 - (-((2 : ℝ)⁻¹ • N))) := isUnit_one_sub_of_norm_lt_one hn
  have hu' : IsUnit (H + 1) := by
    have heq : H + 1 = (2 : ℂ) • (1 - (-((2 : ℝ)⁻¹ • N))) := by
      dsimp [H, N, canonicalHermitianFactor]
      ext i j
      simp [Complex.real_smul]
      ring
    rw [heq, Algebra.smul_def]
    exact (IsUnit.map (algebraMap ℂ (CMatrix d))
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0))).mul hu
  have hzero : H - 1 = 0 := hu'.mul_left_eq_zero.mp hfactor
  have hN0 : N = 0 := by
    simpa [H, canonicalHermitianFactor] using hzero
  have h := congrArg hermitianCoordsOfMatrix hN0
  have hzeroCoords : hermitianCoordsOfMatrix (0 : CMatrix d) = 0 :=
    map_zero canonicalHermitianCoordsLinearMap
  simpa [N, hermitianCoordsOfMatrix_matrixOfHermitianCoords, hzeroCoords] using h

/-- The ordinary ambient IFT chart centered at an arbitrary regular
section--phase point. -/
noncomputable def canonicalAmbientLocalChartAt {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) :
    OpenPartialHomeomorph (CanonicalAmbientCoords d) (CMatrix d) :=
  (contDiff_canonicalAmbientMap (d := d) (k := 1)).contDiffAt.toOpenPartialHomeomorph
    canonicalAmbientMap (hasFDerivAt_canonicalAmbientMap_regular hA θ) one_ne_zero

@[simp] theorem canonicalAmbientLocalChartAt_apply {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) (p : CanonicalAmbientCoords d) :
    canonicalAmbientLocalChartAt hA θ p = canonicalAmbientMap p := rfl

theorem canonicalAmbientLocalChartAt_mem_source {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) :
    (A, θ, (0 : HermitianCoords d)) ∈ (canonicalAmbientLocalChartAt hA θ).source :=
  (contDiff_canonicalAmbientMap (d := d) (k := 1)).contDiffAt.mem_toOpenPartialHomeomorph_source
    (hasFDerivAt_canonicalAmbientMap_regular hA θ) one_ne_zero

theorem canonicalAmbientLocalChartAt_mem_target {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) :
    canonicalAmbientMap (A, θ, (0 : HermitianCoords d)) ∈
      (canonicalAmbientLocalChartAt hA θ).target :=
  (contDiff_canonicalAmbientMap (d := d) (k := 1)).contDiffAt.image_mem_toOpenPartialHomeomorph_target
    (hasFDerivAt_canonicalAmbientMap_regular hA θ) one_ne_zero

theorem canonicalAmbientLocalChartAt_left_inv {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) {p : CanonicalAmbientCoords d}
    (hp : p ∈ (canonicalAmbientLocalChartAt hA θ).source) :
    (canonicalAmbientLocalChartAt hA θ).symm (canonicalAmbientMap p) = p :=
  (canonicalAmbientLocalChartAt hA θ).left_inv hp

theorem canonicalAmbientLocalChartAt_right_inv {d : ℕ} {A : OffDiagonalCoords d}
    (hA : (offdiagDexpT A).det ≠ 0) (θ : Fin d → ℝ) {M : CMatrix d}
    (hM : M ∈ (canonicalAmbientLocalChartAt hA θ).target) :
    canonicalAmbientMap ((canonicalAmbientLocalChartAt hA θ).symm M) = M :=
  (canonicalAmbientLocalChartAt hA θ).right_inv hM

/-- The required canonical section--phase forward map. -/
noncomputable def canonicalSectionPhaseForward {d : ℕ}
    (p : OffDiagonalCoords d × DiagonalPhase d) : MatrixUnitary d :=
  offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2

@[simp] theorem canonicalSectionPhaseForward_eq {d : ℕ}
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    canonicalSectionPhaseForward p = offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2 := rfl

@[simp] theorem canonicalSectionPhaseForward_zero {d : ℕ} :
    canonicalSectionPhaseForward ((0 : OffDiagonalCoords d), (1 : DiagonalPhase d)) = 1 := by
  simp [canonicalSectionPhaseForward]

/-- The ambient extension agrees with the section--phase map on the zero
Hermitian-complement locus. -/
theorem canonicalAmbientMap_sectionPhase {d : ℕ} (A : OffDiagonalCoords d) (θ : Fin d → ℝ) :
    canonicalAmbientMap (A, θ, (0 : HermitianCoords d)) =
      (canonicalSectionPhaseForward (A, canonicalAnglePhase θ) : CMatrix d) := by
  have hK0 : matrixOfHermitianCoords (0 : HermitianCoords d) = 0 :=
    map_zero canonicalHermitianCLM
  simp [canonicalAmbientMap, canonicalHermitianFactor, hK0, canonicalSectionPhaseForward,
    coe_offdiagSpectralUnitary, canonicalAngleMatrix_eq_diagonalPhaseMatrix]

theorem continuous_offdiagSpectralUnitary_canonical {d : ℕ} :
    Continuous (offdiagSpectralUnitary (d := d)) := by
  apply Continuous.subtype_mk
  apply Continuous.congr ((contDiff_matrixExp_dexp (d := d) (k := 0)).continuous.comp
    offdiagInputCLM.continuous)
  intro A
  exact (coe_offdiagSpectralUnitary A).symm

theorem continuous_diagonalPhaseMatrix_canonical {d : ℕ} :
    Continuous (diagonalPhaseMatrix (d := d)) := by
  apply Continuous.subtype_mk
  apply Continuous.matrix_diagonal
  exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem continuous_canonicalSectionPhaseForward {d : ℕ} :
    Continuous (canonicalSectionPhaseForward (d := d)) :=
  (continuous_offdiagSpectralUnitary_canonical.comp continuous_fst).mul
    (continuous_diagonalPhaseMatrix_canonical.comp continuous_snd)

theorem measurable_canonicalSectionPhaseForward {d : ℕ} :
    Measurable (canonicalSectionPhaseForward (d := d)) :=
  continuous_canonicalSectionPhaseForward.measurable

/-- The canonical forward map is injective on the controlled domain times the full
phase torus.  The proof lifts the relative phase by principal arguments and uses
the ordinary zero-IFT left inverse. -/
theorem canonicalSectionPhaseForward_injOn (d : ℕ) :
    Set.InjOn (canonicalSectionPhaseForward (d := d))
      (canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d))) := by
  rintro ⟨A, s⟩ ⟨hA, _⟩ ⟨B, t⟩ ⟨hB, _⟩ hEq
  change offdiagSpectralUnitary A * diagonalPhaseMatrix s =
    offdiagSpectralUnitary B * diagonalPhaseMatrix t at hEq
  let r : DiagonalPhase d := t * s⁻¹
  let θ : Fin d → ℝ := fun i => Complex.arg (r i : ℂ)
  have hgroup : (offdiagSpectralUnitary B)⁻¹ * offdiagSpectralUnitary A =
      diagonalPhaseMatrix r := by
    simp only [r, diagonalPhaseMatrix_mul_canonical, diagonalPhaseMatrix_inv_canonical]
    calc
      (offdiagSpectralUnitary B)⁻¹ * offdiagSpectralUnitary A =
          (offdiagSpectralUnitary B)⁻¹ *
            (offdiagSpectralUnitary A * diagonalPhaseMatrix s) *
              (diagonalPhaseMatrix s)⁻¹ := by group
      _ = (offdiagSpectralUnitary B)⁻¹ *
            (offdiagSpectralUnitary B * diagonalPhaseMatrix t) *
              (diagonalPhaseMatrix s)⁻¹ := by rw [hEq]
      _ = diagonalPhaseMatrix t * (diagonalPhaseMatrix s)⁻¹ := by group
  have hmat : canonicalRelativeMatrix (A, B) = (diagonalPhaseMatrix r : CMatrix d) := by
    have hm := congrArg (fun U : MatrixUnitary d => (U : CMatrix d)) hgroup
    change star (offdiagSpectralUnitary B : CMatrix d) * (offdiagSpectralUnitary A : CMatrix d) =
      (diagonalPhaseMatrix r : CMatrix d) at hm
    rw [coe_offdiagSpectralUnitary, coe_offdiagSpectralUnitary,
      ← spectral_exp_neg_offdiagInput] at hm
    exact hm
  have hentry (i : Fin d) : canonicalRelativeEntry (A, B) i = (r i : ℂ) := by
    have hi := congrFun (congrFun hmat i) i
    simpa [canonicalRelativeEntry, diagonalPhaseMatrix_coe] using hi
  have hθ (i : Fin d) : |θ i| < canonicalAngleRadius d := by
    change |Complex.arg (r i : ℂ)| < canonicalAngleRadius d
    rw [← hentry i]
    exact canonicalRelativeEntry_arg_lt_angleRadius hA hB i
  have hθnorm : ‖θ‖ < canonicalAngleRadius d := by
    apply (pi_norm_lt_iff (canonicalAngleRadius_pos d)).2
    intro i
    simpa only [Real.norm_eq_abs] using hθ i
  have hpA : (A, (0 : Fin d → ℝ), (0 : HermitianCoords d)) ∈
      (canonicalAmbientLocalChart d).source := by
    apply canonicalAmbient_mem_source_of_norm_lt (norm_lt_canonicalIFTRadius_of_mem_chartDomain hA)
    simpa using canonicalIFTRadius_pos d
  have hpB : (B, θ, (0 : HermitianCoords d)) ∈ (canonicalAmbientLocalChart d).source := by
    apply canonicalAmbient_mem_source_of_norm_lt (norm_lt_canonicalIFTRadius_of_mem_chartDomain hB)
    exact hθnorm.trans_le (canonicalAngleRadius_le_IFT d)
  have hθmat : canonicalAngleMatrix θ = (diagonalPhaseMatrix r : CMatrix d) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [canonicalAngleMatrix, diagonalPhaseMatrix_coe, Matrix.diagonal_apply_eq]
      change Complex.exp ((Complex.arg (r i : ℂ) : ℂ) * Complex.I) = (r i : ℂ)
      exact congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_arg (r i))
    · simp [canonicalAngleMatrix, diagonalPhaseMatrix_coe, Matrix.diagonal_apply_ne _ hij]
  have hright : NormedSpace.exp (offdiagInputCLM B) * NormedSpace.exp (-offdiagInputCLM B) =
      (1 : CMatrix d) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (offdiagInputCLM B)).neg_right]
    simp
  have hK0 : matrixOfHermitianCoords (0 : HermitianCoords d) = 0 := map_zero canonicalHermitianCLM
  have hAmb : canonicalAmbientMap (A, (0 : Fin d → ℝ), (0 : HermitianCoords d)) =
      canonicalAmbientMap (B, θ, (0 : HermitianCoords d)) := by
    calc
      canonicalAmbientMap (A, (0 : Fin d → ℝ), (0 : HermitianCoords d)) =
          NormedSpace.exp (offdiagInputCLM A) := by
            simp [canonicalAmbientMap, canonicalHermitianFactor, hK0]
      _ = NormedSpace.exp (offdiagInputCLM B) * canonicalRelativeMatrix (A, B) := by
            rw [canonicalRelativeMatrix, ← Matrix.mul_assoc, hright, Matrix.one_mul]
      _ = NormedSpace.exp (offdiagInputCLM B) * (diagonalPhaseMatrix r : CMatrix d) := by rw [hmat]
      _ = NormedSpace.exp (offdiagInputCLM B) * canonicalAngleMatrix θ := by rw [hθmat]
      _ = canonicalAmbientMap (B, θ, (0 : HermitianCoords d)) := by
            simp [canonicalAmbientMap, canonicalHermitianFactor, hK0]
  have hp : (A, (0 : Fin d → ℝ), (0 : HermitianCoords d)) =
      (B, θ, (0 : HermitianCoords d)) := by
    calc
      (A, (0 : Fin d → ℝ), (0 : HermitianCoords d)) =
          (canonicalAmbientLocalChart d).symm
            (canonicalAmbientLocalChart d (A, (0 : Fin d → ℝ), (0 : HermitianCoords d))) :=
        (canonicalAmbientLocalChart_symm_apply_apply hpA).symm
      _ = (canonicalAmbientLocalChart d).symm
            (canonicalAmbientLocalChart d (B, θ, (0 : HermitianCoords d))) := by
        exact congrArg (canonicalAmbientLocalChart d).symm hAmb
      _ = (B, θ, (0 : HermitianCoords d)) := canonicalAmbientLocalChart_symm_apply_apply hpB
  have hAB : A = B := congrArg Prod.fst hp
  have hθ0 : θ = 0 := (congrArg (fun q : CanonicalAmbientCoords d => q.2.1) hp).symm
  have hr : r = 1 := by
    funext i
    apply Circle.arg_eq_zero.mp
    have hi := congrFun hθ0 i
    simpa [θ] using hi
  have hts : t = s := by
    apply mul_inv_eq_one.mp
    simpa only [r] using hr
  exact Prod.ext hAB hts.symm

/-- The proved topological-free part of the canonical chart.  This is deliberately
not called an `OpenPartialHomeomorph`: openness of its target is a separate
arbitrary-point regularity obligation. -/
noncomputable def canonicalSectionPhasePartialEquiv (d : ℕ) :
    PartialEquiv (OffDiagonalCoords d × DiagonalPhase d) (MatrixUnitary d) :=
  (canonicalSectionPhaseForward_injOn d).toPartialEquiv
    (canonicalSectionPhaseForward (d := d))
    (canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d)))

@[simp] theorem canonicalSectionPhasePartialEquiv_source (d : ℕ) :
    (canonicalSectionPhasePartialEquiv d).source =
      canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d)) := rfl

@[simp] theorem canonicalSectionPhasePartialEquiv_target (d : ℕ) :
    (canonicalSectionPhasePartialEquiv d).target = canonicalSectionPhaseForward ''
      (canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d))) := rfl

@[simp] theorem canonicalSectionPhasePartialEquiv_forward {d : ℕ}
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    canonicalSectionPhasePartialEquiv d p = canonicalSectionPhaseForward p := rfl

theorem canonicalSectionPhasePartialEquiv_symm_apply_apply {d : ℕ}
    {p : OffDiagonalCoords d × DiagonalPhase d}
    (hp : p ∈ (canonicalSectionPhasePartialEquiv d).source) :
    (canonicalSectionPhasePartialEquiv d).symm (canonicalSectionPhasePartialEquiv d p) = p :=
  (canonicalSectionPhasePartialEquiv d).left_inv hp

theorem canonicalSectionPhasePartialEquiv_apply_symm_apply {d : ℕ} {U : MatrixUnitary d}
    (hU : U ∈ (canonicalSectionPhasePartialEquiv d).target) :
    canonicalSectionPhasePartialEquiv d ((canonicalSectionPhasePartialEquiv d).symm U) = U :=
  (canonicalSectionPhasePartialEquiv d).right_inv hU

theorem one_mem_canonicalSectionPhasePartialEquiv_target (d : ℕ) :
    (1 : MatrixUnitary d) ∈ (canonicalSectionPhasePartialEquiv d).target := by
  refine ⟨((0 : OffDiagonalCoords d), (1 : DiagonalPhase d)), ⟨zero_mem_canonicalChartDomain d,
    Set.mem_univ _⟩, canonicalSectionPhaseForward_zero⟩

/-- The target is invariant under the full right diagonal-phase torus. -/
theorem canonicalSectionPhasePartialEquiv_target_phase_invariant {d : ℕ}
    {U : MatrixUnitary d} (hU : U ∈ (canonicalSectionPhasePartialEquiv d).target)
    (r : DiagonalPhase d) : U * diagonalPhaseMatrix r ∈ (canonicalSectionPhasePartialEquiv d).target := by
  rcases hU with ⟨⟨A, s⟩, ⟨hA, _⟩, rfl⟩
  refine ⟨(A, s * r), ⟨hA, Set.mem_univ _⟩, ?_⟩
  change offdiagSpectralUnitary A * diagonalPhaseMatrix (s * r) =
    (offdiagSpectralUnitary A * diagonalPhaseMatrix s) * diagonalPhaseMatrix r
  rw [diagonalPhaseMatrix_mul_canonical, mul_assoc]

/-- Left translation of the canonical forward map. -/
noncomputable def canonicalSectionPhaseLeftForward {d : ℕ} (V : MatrixUnitary d)
    (p : OffDiagonalCoords d × DiagonalPhase d) : MatrixUnitary d :=
  V * canonicalSectionPhaseForward p

theorem canonicalSectionPhaseLeftForward_injOn {d : ℕ} (V : MatrixUnitary d) :
    Set.InjOn (canonicalSectionPhaseLeftForward V)
      (canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d))) := by
  intro p hp q hq h
  apply canonicalSectionPhaseForward_injOn d hp hq
  exact mul_left_cancel h

noncomputable def canonicalSectionPhaseLeftPartialEquiv {d : ℕ} (V : MatrixUnitary d) :
    PartialEquiv (OffDiagonalCoords d × DiagonalPhase d) (MatrixUnitary d) :=
  (canonicalSectionPhaseLeftForward_injOn V).toPartialEquiv
    (canonicalSectionPhaseLeftForward V)
    (canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d)))

@[simp] theorem canonicalSectionPhaseLeftPartialEquiv_source {d : ℕ} (V : MatrixUnitary d) :
    (canonicalSectionPhaseLeftPartialEquiv V).source =
      canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d)) := rfl

@[simp] theorem canonicalSectionPhaseLeftPartialEquiv_forward {d : ℕ} (V : MatrixUnitary d)
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    canonicalSectionPhaseLeftPartialEquiv V p = V * canonicalSectionPhaseForward p := rfl

@[simp] theorem canonicalSectionPhaseLeftPartialEquiv_target {d : ℕ} (V : MatrixUnitary d) :
    (canonicalSectionPhaseLeftPartialEquiv V).target =
      (fun U : MatrixUnitary d => V * U) '' (canonicalSectionPhasePartialEquiv d).target := by
  change (canonicalSectionPhaseLeftForward V) ''
      (canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d))) = _
  rw [canonicalSectionPhasePartialEquiv_target]
  simp only [Set.image_image]
  rfl

theorem canonicalSectionPhaseLeftPartialEquiv_symm_apply_apply {d : ℕ} (V : MatrixUnitary d)
    {p : OffDiagonalCoords d × DiagonalPhase d}
    (hp : p ∈ (canonicalSectionPhaseLeftPartialEquiv V).source) :
    (canonicalSectionPhaseLeftPartialEquiv V).symm (canonicalSectionPhaseLeftPartialEquiv V p) = p :=
  (canonicalSectionPhaseLeftPartialEquiv V).left_inv hp

theorem canonicalSectionPhaseLeftPartialEquiv_apply_symm_apply {d : ℕ} (V : MatrixUnitary d)
    {U : MatrixUnitary d} (hU : U ∈ (canonicalSectionPhaseLeftPartialEquiv V).target) :
    canonicalSectionPhaseLeftPartialEquiv V ((canonicalSectionPhaseLeftPartialEquiv V).symm U) = U :=
  (canonicalSectionPhaseLeftPartialEquiv V).right_inv hU

theorem mem_canonicalSectionPhaseLeftPartialEquiv_target {d : ℕ} (V : MatrixUnitary d) :
    V ∈ (canonicalSectionPhaseLeftPartialEquiv V).target := by
  refine ⟨((0 : OffDiagonalCoords d), (1 : DiagonalPhase d)), ⟨zero_mem_canonicalChartDomain d,
    Set.mem_univ _⟩, ?_⟩
  simp [canonicalSectionPhaseLeftForward]

theorem canonicalSectionPhaseLeftPartialEquiv_target_phase_invariant {d : ℕ} (V : MatrixUnitary d)
    {U : MatrixUnitary d} (hU : U ∈ (canonicalSectionPhaseLeftPartialEquiv V).target)
    (r : DiagonalPhase d) : U * diagonalPhaseMatrix r ∈ (canonicalSectionPhaseLeftPartialEquiv V).target := by
  rcases hU with ⟨⟨A, s⟩, ⟨hA, _⟩, rfl⟩
  refine ⟨(A, s * r), ⟨hA, Set.mem_univ _⟩, ?_⟩
  change V * (offdiagSpectralUnitary A * diagonalPhaseMatrix (s * r)) =
    (V * (offdiagSpectralUnitary A * diagonalPhaseMatrix s)) * diagonalPhaseMatrix r
  rw [diagonalPhaseMatrix_mul_canonical]
  simp only [mul_assoc]

theorem isOpen_canonicalSectionPhasePartialEquiv_source (d : ℕ) :
    IsOpen (canonicalSectionPhasePartialEquiv d).source := by
  rw [canonicalSectionPhasePartialEquiv_source]
  exact (isOpen_canonicalChartDomain d).prod isOpen_univ

theorem continuousOn_canonicalSectionPhasePartialEquiv (d : ℕ) :
    ContinuousOn (canonicalSectionPhasePartialEquiv d) (canonicalSectionPhasePartialEquiv d).source :=
  continuous_canonicalSectionPhaseForward.continuousOn

theorem continuous_canonicalSectionPhaseLeftForward {d : ℕ} (V : MatrixUnitary d) :
    Continuous (canonicalSectionPhaseLeftForward V) :=
  continuous_const.mul continuous_canonicalSectionPhaseForward

theorem measurable_canonicalSectionPhaseLeftForward {d : ℕ} (V : MatrixUnitary d) :
    Measurable (canonicalSectionPhaseLeftForward V) :=
  (continuous_canonicalSectionPhaseLeftForward V).measurable

/-- The section--phase image of every open subset of the controlled source is
open in the unitary group.  The arbitrary-point ambient IFT supplies an ambient
neighborhood; on a sufficiently small such neighborhood, unitarity forces the
Hermitian complement to vanish. -/
theorem isOpen_canonicalSectionPhaseForward_image {d : ℕ}
    {W : Set (OffDiagonalCoords d × DiagonalPhase d)}
    (hW : IsOpen W)
    (hWO : W ⊆ canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d))) :
    IsOpen (canonicalSectionPhaseForward '' W) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨A, s⟩, hAs, rfl⟩
  let θ : Fin d → ℝ := fun i => Complex.arg (s i : ℂ)
  have hθ : canonicalAnglePhase θ = s := by
    funext i
    exact Circle.exp_arg (s i)
  have hA : A ∈ canonicalChartDomain d := (hWO hAs).1
  let e := canonicalAmbientLocalChartAt (det_offdiagDexpT_ne_zero_of_mem_chartDomain hA) θ
  let q : CanonicalAmbientCoords d := (A, θ, (0 : HermitianCoords d))
  let lift : CanonicalAmbientCoords d → OffDiagonalCoords d × DiagonalPhase d :=
    fun r => (r.1, canonicalAnglePhase r.2.1)
  have hlift : Continuous lift :=
    continuous_fst.prodMk (continuous_canonicalAnglePhase.comp continuous_snd.fst)
  let N : Set (CanonicalAmbientCoords d) :=
    lift ⁻¹' W ∩ {r | ‖canonicalHermitianCLM r.2.2‖ < 2}
  have hNopen : IsOpen N := by
    apply IsOpen.inter (hW.preimage hlift)
    exact isOpen_lt (continuous_norm.comp
      (canonicalHermitianCLM.continuous.comp continuous_snd.snd)) continuous_const
  have hliftq : lift q = (A, s) := by
    change (A, canonicalAnglePhase θ) = (A, s)
    rw [hθ]
  have hqN : q ∈ N := by
    constructor
    · change lift q ∈ W
      rw [hliftq]
      exact hAs
    · change ‖canonicalHermitianCLM (0 : HermitianCoords d)‖ < 2
      rw [show canonicalHermitianCLM (0 : HermitianCoords d) = 0 from map_zero _, norm_zero]
      norm_num
  have hqsource : q ∈ e.source := canonicalAmbientLocalChartAt_mem_source
    (det_offdiagDexpT_ne_zero_of_mem_chartDomain hA) θ
  let R : Set (CanonicalAmbientCoords d) := e.source ∩ N
  have hRopen : IsOpen R := e.open_source.inter hNopen
  have hRsub : R ⊆ e.source := Set.inter_subset_left
  have hEq : q ∈ R := ⟨hqsource, hqN⟩
  have himage : IsOpen (e '' R) := e.isOpen_image_of_subset_source hRopen hRsub
  let T : Set (MatrixUnitary d) := Subtype.val ⁻¹' (e '' R)
  have hTopen : IsOpen T := himage.preimage continuous_subtype_val
  have hcenter : (canonicalSectionPhaseForward (A, s) : CMatrix d) = canonicalAmbientMap q := by
    rw [← hθ]
    exact (canonicalAmbientMap_sectionPhase A θ).symm
  have hmem : canonicalSectionPhaseForward (A, s) ∈ T := by
    change (canonicalSectionPhaseForward (A, s) : CMatrix d) ∈ e '' R
    refine ⟨q, hEq, ?_⟩
    change canonicalAmbientMap q = (canonicalSectionPhaseForward (A, s) : CMatrix d)
    exact hcenter.symm
  refine ⟨T, ?_, hTopen, hmem⟩
  intro U hU
  rcases hU with ⟨r, hr, hrU⟩
  have hrN : r ∈ N := hr.2
  have hAmb : canonicalAmbientMap r = (U : CMatrix d) := hrU
  have hH : canonicalHermitianFactor r.2.2 ∈ unitary (CMatrix d) :=
    canonicalHermitianFactor_mem_unitary_of_ambient hAmb U.property
  have hnorm : ‖matrixOfHermitianCoords r.2.2‖ < 2 := hrN.2
  have hK : r.2.2 = 0 := canonicalHermitianCoords_eq_zero_of_mem_unitary hH hnorm
  have hr_eq : r = (r.1, r.2.1, (0 : HermitianCoords d)) := by
    exact Prod.ext rfl (Prod.ext rfl hK)
  have hout : canonicalSectionPhaseForward (lift r) = U := by
    apply Subtype.ext
    calc
      (canonicalSectionPhaseForward (lift r) : CMatrix d) =
          canonicalAmbientMap (r.1, r.2.1, (0 : HermitianCoords d)) :=
        (canonicalAmbientMap_sectionPhase r.1 r.2.1).symm
      _ = canonicalAmbientMap r := by rw [← hr_eq]
      _ = (U : CMatrix d) := hAmb
  exact ⟨lift r, hrN.1, hout⟩

/-- The global forward map is open on its controlled source. -/
theorem isOpenMap_canonicalSectionPhasePartialEquiv_restrict (d : ℕ) :
    IsOpenMap ((canonicalSectionPhasePartialEquiv d).source.domRestrict
      (canonicalSectionPhasePartialEquiv d)) := by
  intro V hV
  let W : Set (OffDiagonalCoords d × DiagonalPhase d) := Subtype.val '' V
  have hWopen : IsOpen W :=
    (isOpen_canonicalSectionPhasePartialEquiv_source d).isOpenMap_subtype_val _ hV
  have hWsub : W ⊆ (canonicalSectionPhasePartialEquiv d).source := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  rw [← Set.image_image_val_eq_domRestrict_image]
  apply isOpen_canonicalSectionPhaseForward_image hWopen
  simpa only [canonicalSectionPhasePartialEquiv_source] using hWsub

/-- The genuine canonical section--phase open partial homeomorphism. -/
noncomputable def canonicalSectionPhaseChart (d : ℕ) :
    OpenPartialHomeomorph (OffDiagonalCoords d × DiagonalPhase d) (MatrixUnitary d) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (canonicalSectionPhasePartialEquiv d)
    (continuousOn_canonicalSectionPhasePartialEquiv d)
    (isOpenMap_canonicalSectionPhasePartialEquiv_restrict d)
    (isOpen_canonicalSectionPhasePartialEquiv_source d)

@[simp] theorem canonicalSectionPhaseChart_source (d : ℕ) :
    (canonicalSectionPhaseChart d).source =
      canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d)) := rfl

@[simp] theorem canonicalSectionPhaseChart_target (d : ℕ) :
    (canonicalSectionPhaseChart d).target = canonicalSectionPhaseForward ''
      (canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d))) := rfl

@[simp] theorem canonicalSectionPhaseChart_forward {d : ℕ}
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    canonicalSectionPhaseChart d p = canonicalSectionPhaseForward p := rfl

@[simp] theorem canonicalSectionPhaseChart_forward_eq {d : ℕ}
    (A : OffDiagonalCoords d) (s : DiagonalPhase d) :
    canonicalSectionPhaseChart d (A, s) = offdiagSpectralUnitary A * diagonalPhaseMatrix s := rfl

theorem canonicalSectionPhaseChart_open_target (d : ℕ) :
    IsOpen (canonicalSectionPhaseChart d).target :=
  (canonicalSectionPhaseChart d).open_target

theorem canonicalSectionPhaseChart_continuousOn (d : ℕ) :
    ContinuousOn (canonicalSectionPhaseChart d) (canonicalSectionPhaseChart d).source :=
  (canonicalSectionPhaseChart d).continuousOn

theorem canonicalSectionPhaseChart_continuousOn_symm (d : ℕ) :
    ContinuousOn (canonicalSectionPhaseChart d).symm (canonicalSectionPhaseChart d).target :=
  (canonicalSectionPhaseChart d).continuousOn_symm

theorem canonicalSectionPhaseChart_symm_apply_apply {d : ℕ}
    {p : OffDiagonalCoords d × DiagonalPhase d}
    (hp : p ∈ (canonicalSectionPhaseChart d).source) :
    (canonicalSectionPhaseChart d).symm (canonicalSectionPhaseChart d p) = p :=
  (canonicalSectionPhaseChart d).left_inv hp

theorem canonicalSectionPhaseChart_apply_symm_apply {d : ℕ} {U : MatrixUnitary d}
    (hU : U ∈ (canonicalSectionPhaseChart d).target) :
    canonicalSectionPhaseChart d ((canonicalSectionPhaseChart d).symm U) = U :=
  (canonicalSectionPhaseChart d).right_inv hU

theorem one_mem_canonicalSectionPhaseChart_target (d : ℕ) :
    (1 : MatrixUnitary d) ∈ (canonicalSectionPhaseChart d).target :=
  one_mem_canonicalSectionPhasePartialEquiv_target d

theorem canonicalSectionPhaseChart_target_phase_invariant {d : ℕ}
    {U : MatrixUnitary d} (hU : U ∈ (canonicalSectionPhaseChart d).target)
    (r : DiagonalPhase d) : U * diagonalPhaseMatrix r ∈ (canonicalSectionPhaseChart d).target :=
  canonicalSectionPhasePartialEquiv_target_phase_invariant hU r

theorem aemeasurable_canonicalSectionPhaseChart {d : ℕ}
    (μ : Measure (OffDiagonalCoords d × DiagonalPhase d)) :
    AEMeasurable (canonicalSectionPhaseChart d)
      (μ.restrict (canonicalSectionPhaseChart d).source) :=
  (canonicalSectionPhaseChart_continuousOn d).aemeasurable
    (canonicalSectionPhaseChart d).open_source.measurableSet

theorem aemeasurable_canonicalSectionPhaseChart_symm {d : ℕ} (μ : Measure (MatrixUnitary d)) :
    AEMeasurable (canonicalSectionPhaseChart d).symm
      (μ.restrict (canonicalSectionPhaseChart d).target) :=
  (canonicalSectionPhaseChart_continuousOn_symm d).aemeasurable
    (canonicalSectionPhaseChart d).open_target.measurableSet

/-- The left-translated genuine section--phase open partial homeomorphism. -/
noncomputable def canonicalSectionPhaseLeftChart {d : ℕ} (V : MatrixUnitary d) :
    OpenPartialHomeomorph (OffDiagonalCoords d × DiagonalPhase d) (MatrixUnitary d) :=
  (canonicalSectionPhaseChart d).transHomeomorph (Homeomorph.mulLeft V)

@[simp] theorem canonicalSectionPhaseLeftChart_source {d : ℕ} (V : MatrixUnitary d) :
    (canonicalSectionPhaseLeftChart V).source =
      canonicalChartDomain d ×ˢ (Set.univ : Set (DiagonalPhase d)) := rfl

@[simp] theorem canonicalSectionPhaseLeftChart_target {d : ℕ} (V : MatrixUnitary d) :
    (canonicalSectionPhaseLeftChart V).target =
      (fun U : MatrixUnitary d => V * U) '' (canonicalSectionPhaseChart d).target := by
  change (Homeomorph.mulLeft V).symm ⁻¹' (canonicalSectionPhaseChart d).target = _
  ext U
  constructor
  · intro hU
    exact ⟨(Homeomorph.mulLeft V).symm U, hU, by
      simpa only [Homeomorph.coe_mulLeft] using (Homeomorph.mulLeft V).apply_symm_apply U⟩
  · rintro ⟨W, hW, rfl⟩
    change (Homeomorph.mulLeft V).symm (V * W) ∈ (canonicalSectionPhaseChart d).target
    rw [Homeomorph.mulLeft_symm]
    change V⁻¹ * (V * W) ∈ (canonicalSectionPhaseChart d).target
    simpa only [inv_mul_cancel_left] using hW

@[simp] theorem canonicalSectionPhaseLeftChart_forward {d : ℕ} (V : MatrixUnitary d)
    (p : OffDiagonalCoords d × DiagonalPhase d) :
    canonicalSectionPhaseLeftChart V p = V * canonicalSectionPhaseForward p := rfl

@[simp] theorem canonicalSectionPhaseLeftChart_forward_eq {d : ℕ} (V : MatrixUnitary d)
    (A : OffDiagonalCoords d) (s : DiagonalPhase d) :
    canonicalSectionPhaseLeftChart V (A, s) =
      V * (offdiagSpectralUnitary A * diagonalPhaseMatrix s) := rfl

theorem canonicalSectionPhaseLeftChart_open_target {d : ℕ} (V : MatrixUnitary d) :
    IsOpen (canonicalSectionPhaseLeftChart V).target :=
  (canonicalSectionPhaseLeftChart V).open_target

theorem canonicalSectionPhaseLeftChart_continuousOn {d : ℕ} (V : MatrixUnitary d) :
    ContinuousOn (canonicalSectionPhaseLeftChart V) (canonicalSectionPhaseLeftChart V).source :=
  (canonicalSectionPhaseLeftChart V).continuousOn

theorem canonicalSectionPhaseLeftChart_continuousOn_symm {d : ℕ} (V : MatrixUnitary d) :
    ContinuousOn (canonicalSectionPhaseLeftChart V).symm
      (canonicalSectionPhaseLeftChart V).target :=
  (canonicalSectionPhaseLeftChart V).continuousOn_symm

theorem canonicalSectionPhaseLeftChart_symm_apply_apply {d : ℕ} (V : MatrixUnitary d)
    {p : OffDiagonalCoords d × DiagonalPhase d}
    (hp : p ∈ (canonicalSectionPhaseLeftChart V).source) :
    (canonicalSectionPhaseLeftChart V).symm (canonicalSectionPhaseLeftChart V p) = p :=
  (canonicalSectionPhaseLeftChart V).left_inv hp

theorem canonicalSectionPhaseLeftChart_apply_symm_apply {d : ℕ} (V : MatrixUnitary d)
    {U : MatrixUnitary d} (hU : U ∈ (canonicalSectionPhaseLeftChart V).target) :
    canonicalSectionPhaseLeftChart V ((canonicalSectionPhaseLeftChart V).symm U) = U :=
  (canonicalSectionPhaseLeftChart V).right_inv hU

theorem mem_canonicalSectionPhaseLeftChart_target {d : ℕ} (V : MatrixUnitary d) :
    V ∈ (canonicalSectionPhaseLeftChart V).target := by
  rw [canonicalSectionPhaseLeftChart_target]
  refine ⟨1, one_mem_canonicalSectionPhaseChart_target d, ?_⟩
  simp

theorem canonicalSectionPhaseLeftChart_target_phase_invariant {d : ℕ} (V : MatrixUnitary d)
    {U : MatrixUnitary d} (hU : U ∈ (canonicalSectionPhaseLeftChart V).target)
    (r : DiagonalPhase d) : U * diagonalPhaseMatrix r ∈
      (canonicalSectionPhaseLeftChart V).target := by
  rw [canonicalSectionPhaseLeftChart_target] at hU ⊢
  rcases hU with ⟨W, hW, rfl⟩
  refine ⟨W * diagonalPhaseMatrix r, canonicalSectionPhaseChart_target_phase_invariant hW r, ?_⟩
  simp only [mul_assoc]

theorem aemeasurable_canonicalSectionPhaseLeftChart {d : ℕ} (V : MatrixUnitary d)
    (μ : Measure (OffDiagonalCoords d × DiagonalPhase d)) :
    AEMeasurable (canonicalSectionPhaseLeftChart V)
      (μ.restrict (canonicalSectionPhaseLeftChart V).source) :=
  (canonicalSectionPhaseLeftChart_continuousOn V).aemeasurable
    (canonicalSectionPhaseLeftChart V).open_source.measurableSet

theorem aemeasurable_canonicalSectionPhaseLeftChart_symm {d : ℕ} (V : MatrixUnitary d)
    (μ : Measure (MatrixUnitary d)) :
    AEMeasurable (canonicalSectionPhaseLeftChart V).symm
      (μ.restrict (canonicalSectionPhaseLeftChart V).target) :=
  (canonicalSectionPhaseLeftChart_continuousOn_symm V).aemeasurable
    (canonicalSectionPhaseLeftChart V).open_target.measurableSet

theorem contDiffOn_canonicalSection {d : ℕ} (O : Set (OffDiagonalCoords d)) :
    ContDiffOn ℝ 1 (fun A : OffDiagonalCoords d => NormedSpace.exp (offdiagInputCLM A)) O :=
  ((contDiff_matrixExp_dexp (d := d) (k := 1)).comp offdiagInputCLM.contDiff).contDiffOn

/-- Positivity on every nonempty relatively open subset of the canonical domain. -/
theorem canonicalWeightedVolume_chartDomain_inter_pos {d : ℕ} {V : Set (OffDiagonalCoords d)}
    (hV : IsOpen V) (hne : (canonicalChartDomain d ∩ V).Nonempty) :
    0 < canonicalWeightedVolume (canonicalChartDomain d) (canonicalChartDomain d ∩ V) :=
  canonicalWeightedVolume_chartDomain_pos_of_isOpen Set.inter_subset_left
    ((isOpen_canonicalChartDomain d).inter hV) hne

theorem canonicalWeightedVolume_chartDomain_univ_pos (d : ℕ) :
    0 < canonicalWeightedVolume (canonicalChartDomain d) Set.univ := by
  have h : 0 < canonicalWeightedVolume (canonicalChartDomain d) (canonicalChartDomain d) :=
    canonicalWeightedVolume_chartDomain_pos_of_isOpen (Set.Subset.refl _)
      (isOpen_canonicalChartDomain d) (nonempty_canonicalChartDomain d)
  exact h.trans_le (measure_mono (Set.subset_univ _))

end

end Tensorization.WishartLaw
