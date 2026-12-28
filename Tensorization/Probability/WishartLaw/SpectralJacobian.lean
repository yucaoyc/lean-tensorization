module

public import Tensorization.Probability.WishartLaw.GlobalDensity
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Topology.Algebra.MvPolynomial

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius Polynomial
open Tensorization Tensorization.HaarGaussian

noncomputable section

def vandermondeSquared {d : ℕ} (w : Fin d → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (w j - w i) ^ 2

theorem vandermondeSquared_eq_det_sq {d : ℕ} (w : Fin d → ℝ) :
    vandermondeSquared w = (Matrix.vandermonde w).det ^ 2 := by
  rw [vandermondeSquared, Matrix.det_vandermonde, ← Finset.prod_pow]
  simp_rw [← Finset.prod_pow]

theorem vandermondeSquared_nonneg {d : ℕ} (w : Fin d → ℝ) :
    0 ≤ vandermondeSquared w := by
  rw [vandermondeSquared_eq_det_sq]
  positivity

theorem vandermondeSquared_eq_zero_iff_not_injective {d : ℕ} (w : Fin d → ℝ) :
    vandermondeSquared w = 0 ↔ ¬ Function.Injective w := by
  rw [vandermondeSquared_eq_det_sq, sq_eq_zero_iff]
  simpa only [not_not] using not_congr (Matrix.det_vandermonde_ne_zero_iff (v := w))

theorem vandermondeSquared_pos_iff {d : ℕ} (w : Fin d → ℝ) :
    0 < vandermondeSquared w ↔ Function.Injective w := by
  rw [lt_iff_le_and_ne]
  simp only [vandermondeSquared_nonneg w, ne_eq, true_and]
  simpa only [ne_eq, eq_comm, not_not] using
    not_congr (vandermondeSquared_eq_zero_iff_not_injective w)

@[simp] theorem vandermondeSquared_fin_two (w : Fin 2 → ℝ) :
    vandermondeSquared w = (w 1 - w 0) ^ 2 := by
  simp only [vandermondeSquared, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [h0, h1]

def wishartKernelReal (n D : ℕ) (p : ProbabilitySimplex (D + 1)) : ℝ :=
  vandermondeSquared p.1 * ∏ i, p.1 i ^ (n - (D + 1))

noncomputable def wishartKernel (n D : ℕ) (p : ProbabilitySimplex (D + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (wishartKernelReal n D p)

theorem wishartKernelReal_nonneg (n D : ℕ) (p : ProbabilitySimplex (D + 1)) :
    0 ≤ wishartKernelReal n D p := by
  apply mul_nonneg (vandermondeSquared_nonneg _)
  exact Finset.prod_nonneg fun i _ => pow_nonneg (p.2.1 i) _

theorem measurable_wishartKernelReal (n D : ℕ) : Measurable (wishartKernelReal n D) := by
  have hv : Measurable (fun p : ProbabilitySimplex (D + 1) => vandermondeSquared p.1) := by
    apply Finset.measurable_prod
    intro i _
    apply Finset.measurable_prod
    intro j _
    exact (((measurable_pi_apply j).comp measurable_subtype_coe).sub
      ((measurable_pi_apply i).comp measurable_subtype_coe)).pow_const 2
  have hp : Measurable (fun p : ProbabilitySimplex (D + 1) =>
      ∏ i, p.1 i ^ (n - (D + 1))) := by
    apply Finset.measurable_prod
    intro i _
    exact ((measurable_pi_apply i).comp measurable_subtype_coe).pow_const _
  exact hv.mul hp

noncomputable def spectralRayUnitary {D : ℕ} (q : SpectralRayDomain D) :
    MatrixUnitary (D + 1) :=
  ⟨NormedSpace.exp (skewOffDiagonal q), by
    change NormedSpace.exp (skewOffDiagonal q) ∈ unitary (CMatrix (D + 1))
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, skewOffDiagonal_conjTranspose]⟩

@[simp] theorem spectralRayUnitary_coe {D : ℕ} (q : SpectralRayDomain D) :
    (spectralRayUnitary q : CMatrix (D + 1)) = NormedSpace.exp (skewOffDiagonal q) := rfl

theorem exp_neg_skewOffDiagonal {D : ℕ} (q : SpectralRayDomain D) :
    NormedSpace.exp (-skewOffDiagonal q) = star (spectralRayUnitary q : CMatrix (D + 1)) := by
  change NormedSpace.exp (-skewOffDiagonal q) = (NormedSpace.exp (skewOffDiagonal q))ᴴ
  rw [← Matrix.exp_conjTranspose, skewOffDiagonal_conjTranspose]

noncomputable def spectralRayMatrix {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) : CMatrix (D + 1) :=
  (rayT q : ℂ) • ((V : CMatrix (D + 1)) * NormedSpace.exp (skewOffDiagonal q) *
    Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
      NormedSpace.exp (-skewOffDiagonal q) * star (V : CMatrix (D + 1)))

noncomputable def spectralRayMap {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) : HermitianCoords (D + 1) :=
  hermitianCoordsOfMatrix (spectralRayMatrix V q)

private theorem spectralRayMatrix_eq_unitary {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    spectralRayMatrix V q = (rayT q : ℂ) •
      ((V : CMatrix (D + 1)) * ((spectralRayUnitary q : CMatrix (D + 1)) *
        Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
          star (spectralRayUnitary q : CMatrix (D + 1))) * star (V : CMatrix (D + 1))) := by
  rw [spectralRayMatrix, exp_neg_skewOffDiagonal]
  simp only [← spectralRayUnitary_coe, Matrix.mul_assoc]

private theorem diagonal_simplexComplete_isHermitian {D : ℕ} (y : Fin D → ℝ) :
    (Matrix.diagonal (fun i => (simplexComplete y i : ℂ))).IsHermitian := by
  rw [Matrix.isHermitian_diagonal_iff]
  intro i
  rw [isSelfAdjoint_iff, RCLike.star_def, Complex.conj_ofReal]

theorem spectralRayMatrix_isHermitian {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) : (spectralRayMatrix V q).IsHermitian := by
  rw [spectralRayMatrix_eq_unitary]
  apply Matrix.IsHermitian.smul _
  rw [isSelfAdjoint_iff, RCLike.star_def, Complex.conj_ofReal]
  apply Matrix.isHermitian_mul_mul_conjTranspose
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (diagonal_simplexComplete_isHermitian _)

private theorem trace_unitary_conj {d : ℕ} (U : MatrixUnitary d) (A : CMatrix d) :
    ((U : CMatrix d) * A * star (U : CMatrix d)).trace = A.trace := by
  rw [Matrix.trace_mul_comm ((U : CMatrix d) * A) (star (U : CMatrix d)),
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem det_unitary_conj {d : ℕ} (U : MatrixUnitary d) (A : CMatrix d) :
    ((U : CMatrix d) * A * star (U : CMatrix d)).det = A.det := by
  rw [Matrix.det_mul_comm ((U : CMatrix d) * A) (star (U : CMatrix d)),
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

theorem spectralRayMatrix_trace {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    (spectralRayMatrix V q).trace = (rayT q : ℂ) := by
  rw [spectralRayMatrix_eq_unitary, Matrix.trace_smul, trace_unitary_conj, trace_unitary_conj,
    Matrix.trace_diagonal]
  simp only [← Complex.ofReal_sum, sum_simplexComplete, Complex.ofReal_one, smul_eq_mul, mul_one]

theorem spectralRayMatrix_det {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    (spectralRayMatrix V q).det = (rayT q : ℂ) ^ (D + 1) *
      ∏ i, (simplexComplete (rayY q) i : ℂ) := by
  rw [spectralRayMatrix_eq_unitary, Matrix.det_smul, det_unitary_conj, det_unitary_conj,
    Matrix.det_diagonal]
  simp only [Fintype.card_fin]

theorem spectralRayMap_posDef {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) (hw : ∀ i, 0 < simplexComplete (rayY q) i) (ht : 0 < rayT q) :
    (spectralRayMatrix V q).PosDef := by
  rw [spectralRayMatrix_eq_unitary]
  have hD : (Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr (hw i)
  have hU : ((spectralRayUnitary q : CMatrix (D + 1)) *
      Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
      star (spectralRayUnitary q : CMatrix (D + 1))).PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := spectralRayUnitary q))).mpr hD
  have hV : ((V : CMatrix (D + 1)) * ((spectralRayUnitary q : CMatrix (D + 1)) *
      Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
      star (spectralRayUnitary q : CMatrix (D + 1))) * star (V : CMatrix (D + 1))).PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := V))).mpr hU
  change (rayT q • ((V : CMatrix (D + 1)) * ((spectralRayUnitary q : CMatrix (D + 1)) *
    Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
    star (spectralRayUnitary q : CMatrix (D + 1))) * star (V : CMatrix (D + 1)))).PosDef
  exact hV.smul ht

private def skewOffDiagonalLinearMap {D : ℕ} :
    SpectralRayDomain D →ₗ[ℝ] CMatrix (D + 1) where
  toFun := skewOffDiagonal
  map_add' q r := by
    apply Matrix.ext
    intro i j
    by_cases h : i < j
    · simp [skewOffDiagonal, rayOffRe, rayOffIm, h]
      ring
    · by_cases h' : j < i
      · simp [skewOffDiagonal, rayOffRe, rayOffIm, h, h']
        ring
      · simp [skewOffDiagonal, h, h']
  map_smul' c q := by
    apply Matrix.ext
    intro i j
    by_cases h : i < j
    · simp [skewOffDiagonal, rayOffRe, rayOffIm, h, Complex.real_smul]
      ring
    · by_cases h' : j < i
      · simp [skewOffDiagonal, rayOffRe, rayOffIm, h, h', Complex.real_smul]
        ring
      · simp [skewOffDiagonal, h, h']

@[simp] private theorem skewOffDiagonalLinearMap_apply {D : ℕ} (q : SpectralRayDomain D) :
    (LinearMap.toContinuousLinearMap skewOffDiagonalLinearMap) q = skewOffDiagonal q := rfl

private def simplexCompleteLinear {D : ℕ} (y : Fin D → ℝ) (i : Fin (D + 1)) : ℝ :=
  simplexComplete y i - simplexComplete 0 i

private def rayDiagonalDerivLinearMap {D : ℕ} :
    SpectralRayDomain D →ₗ[ℝ] CMatrix (D + 1) where
  toFun q := Matrix.diagonal (fun i => (simplexCompleteLinear (rayY q) i : ℂ))
  map_add' q r := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [simplexCompleteLinear, simplexComplete_last, rayY]
        rw [Finset.sum_add_distrib]
        ring
      · simp [simplexCompleteLinear, simplexComplete_castSucc, rayY]
    · simp [Matrix.diagonal_apply_ne _ h]
  map_smul' c q := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [simplexCompleteLinear, simplexComplete_last, rayY, Complex.real_smul]
        rw [Finset.mul_sum]
      · simp [simplexCompleteLinear, simplexComplete_castSucc, rayY, Complex.real_smul]
    · simp [Matrix.diagonal_apply_ne _ h]

@[simp] private theorem rayDiagonalDerivLinearMap_apply {D : ℕ} (q : SpectralRayDomain D) :
    (LinearMap.toContinuousLinearMap rayDiagonalDerivLinearMap) q =
      Matrix.diagonal (fun i => (simplexCompleteLinear (rayY q) i : ℂ)) := rfl

private def rayDiagonalAffineMap {D : ℕ} :
    SpectralRayDomain D →ᵃ[ℝ] CMatrix (D + 1) where
  toFun q := Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ))
  linear := rayDiagonalDerivLinearMap
  map_vadd' q r := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, rayDiagonalDerivLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [simplexCompleteLinear, simplexComplete_last, rayY]
        rw [Finset.sum_add_distrib]
        ring
      · simp [simplexCompleteLinear, simplexComplete_castSucc, rayY]
    · simp [Matrix.diagonal_apply_ne _ h, rayDiagonalDerivLinearMap]

private noncomputable def rayDiagonalContinuousAffineMap {D : ℕ} :
    SpectralRayDomain D →ᴬ[ℝ] CMatrix (D + 1) :=
  { rayDiagonalAffineMap with cont := rayDiagonalAffineMap.continuous_of_finiteDimensional }

private def rayTLinearMap {D : ℕ} : SpectralRayDomain D →ₗ[ℝ] ℝ where
  toFun := rayT
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem rayTLinearMap_apply {D : ℕ} (q : SpectralRayDomain D) :
    rayTLinearMap q = rayT q := rfl

private def hermitianCoordsOfMatrixLinearMap {d : ℕ} :
    CMatrix d →ₗ[ℝ] HermitianCoords d where
  toFun := hermitianCoordsOfMatrix
  map_add' A B := by
    apply WithLp.ofLp_injective 2
    funext q
    rcases q with i | ⟨ij, b⟩
    · simp [hermitianCoordsOfMatrix]
    · by_cases hb : b = 0 <;> simp [hermitianCoordsOfMatrix, hb]
  map_smul' c A := by
    apply WithLp.ofLp_injective 2
    funext q
    rcases q with i | ⟨ij, b⟩
    · simp [hermitianCoordsOfMatrix, Complex.real_smul]
    · by_cases hb : b = 0 <;>
        simp [hermitianCoordsOfMatrix, Complex.real_smul, hb]

private theorem contDiff_matrixExp {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun A : CMatrix d => NormedSpace.exp A) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt

private theorem contDiff_skewOffDiagonal {D : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (skewOffDiagonal (D := D)) :=
  (LinearMap.toContinuousLinearMap skewOffDiagonalLinearMap).contDiff

private theorem contDiff_rayDiagonal {D : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun q : SpectralRayDomain D =>
      Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ))) :=
  rayDiagonalContinuousAffineMap.contDiff

private theorem contDiff_spectralRayMatrix {D : ℕ} {k : WithTop ℕ∞}
    (V : MatrixUnitary (D + 1)) : ContDiff ℝ k (spectralRayMatrix V) := by
  have hexp : ContDiff ℝ k (fun q : SpectralRayDomain D => NormedSpace.exp (skewOffDiagonal q)) :=
    contDiff_matrixExp.comp contDiff_skewOffDiagonal
  have hexpNeg : ContDiff ℝ k (fun q : SpectralRayDomain D =>
      NormedSpace.exp (-skewOffDiagonal q)) :=
    contDiff_matrixExp.comp contDiff_skewOffDiagonal.neg
  have hprod : ContDiff ℝ k (fun q : SpectralRayDomain D =>
      (V : CMatrix (D + 1)) * NormedSpace.exp (skewOffDiagonal q) *
        Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
          NormedSpace.exp (-skewOffDiagonal q) * star (V : CMatrix (D + 1))) :=
    (((contDiff_const.mul hexp).mul contDiff_rayDiagonal).mul hexpNeg).mul contDiff_const
  have ht : ContDiff ℝ k (fun q : SpectralRayDomain D => rayT q) :=
    (LinearMap.toContinuousLinearMap rayTLinearMap).contDiff
  exact ht.smul hprod

theorem contDiff_spectralRayMap {D : ℕ} {k : WithTop ℕ∞}
    (V : MatrixUnitary (D + 1)) : ContDiff ℝ k (spectralRayMap V) :=
  (LinearMap.toContinuousLinearMap hermitianCoordsOfMatrixLinearMap).contDiff.comp
    (contDiff_spectralRayMatrix V)

theorem measurable_spectralRayMap {D : ℕ} (V : MatrixUnitary (D + 1)) :
    Measurable (spectralRayMap V) :=
  (contDiff_spectralRayMap (k := 0) V).continuous.measurable

def spectralIndexEquiv (D : ℕ) : SpectralRayIndex D ≃ HermitianIndex (D + 1) where
  toFun q := match q with
    | Sum.inl p => Sum.inr p
    | Sum.inr j => Sum.inl ((finSuccEquiv D).symm j)
  invFun q := match q with
    | Sum.inl i => Sum.inr ((finSuccEquiv D) i)
    | Sum.inr p => Sum.inl p
  left_inv q := by
    rcases q with p | j
    · rfl
    · simp
  right_inv q := by
    rcases q with i | p
    · simp
    · rfl

noncomputable def spectralDomainLinearIsometry (D : ℕ) :
    SpectralRayDomain D ≃ₗᵢ[ℝ] HermitianCoords (D + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (spectralIndexEquiv D)

noncomputable def spectralSelfMap {D : ℕ}
    (V : MatrixUnitary (D + 1)) : SpectralRayDomain D → SpectralRayDomain D :=
  (spectralDomainLinearIsometry D).symm ∘ spectralRayMap V

@[simp] theorem spectralSelfMap_apply {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    spectralSelfMap V q = (spectralDomainLinearIsometry D).symm (spectralRayMap V q) := rfl

theorem measurePreserving_spectralDomainLinearIsometry (D : ℕ) :
    MeasurePreserving (spectralDomainLinearIsometry D) :=
  LinearIsometryEquiv.measurePreserving _

theorem contDiff_spectralSelfMap {D : ℕ} {k : WithTop ℕ∞}
    (V : MatrixUnitary (D + 1)) : ContDiff ℝ k (spectralSelfMap V) :=
  (spectralDomainLinearIsometry D).symm.contDiff.comp (contDiff_spectralRayMap V)

noncomputable def spectralRayDeriv {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) : SpectralRayDomain D →L[ℝ] SpectralRayDomain D :=
  fderiv ℝ (spectralSelfMap V) q

theorem hasFDerivAt_spectralSelfMap {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    HasFDerivAt (spectralSelfMap V) (spectralRayDeriv V q) q :=
  ((contDiff_spectralSelfMap (k := 1) V).differentiable (by norm_num) q).hasFDerivAt

def rayPointZero {D : ℕ} (y : Fin D → ℝ) (t : ℝ) : SpectralRayDomain D :=
  WithLp.toLp 2 fun q => match q with
    | Sum.inl _ => 0
    | Sum.inr none => t
    | Sum.inr (some j) => y j

@[simp] theorem rayPointZero_offRe {D : ℕ} (y : Fin D → ℝ) (t : ℝ)
    (ij : UpperPair (D + 1)) : rayOffRe (rayPointZero y t) ij = 0 := rfl

@[simp] theorem rayPointZero_offIm {D : ℕ} (y : Fin D → ℝ) (t : ℝ)
    (ij : UpperPair (D + 1)) : rayOffIm (rayPointZero y t) ij = 0 := rfl

@[simp] theorem rayPointZero_y {D : ℕ} (y : Fin D → ℝ) (t : ℝ) (j : Fin D) :
    rayY (rayPointZero y t) j = y j := rfl

@[simp] theorem rayPointZero_t {D : ℕ} (y : Fin D → ℝ) (t : ℝ) :
    rayT (rayPointZero y t) = t := rfl

@[simp] theorem skewOffDiagonal_rayPointZero {D : ℕ} (y : Fin D → ℝ) (t : ℝ) :
    skewOffDiagonal (rayPointZero y t) = 0 := by
  apply Matrix.ext
  intro i j
  by_cases h : i < j <;> by_cases h' : j < i <;>
    simp [skewOffDiagonal, h, h']

def spectralZeroJacobian {D : ℕ} (y : Fin D → ℝ) (t : ℝ) :
    Matrix (HermitianIndex (D + 1)) (HermitianIndex (D + 1)) ℝ :=
  Matrix.fromBlocks (coneJacobian (Fin.snoc y t)) 0 0
    (Matrix.diagonal fun p : OffDiagRealIndex (D + 1) =>
      t * (simplexComplete y p.1.1.2 - simplexComplete y p.1.1.1))

private def spectralUpperPairEquiv (d : ℕ) : UpperPair d ≃ Σ i : Fin d, ↥(Finset.Ioi i) where
  toFun p := ⟨p.1.1, p.1.2, Finset.mem_Ioi.mpr p.2⟩
  invFun p := ⟨(p.1, p.2.1), Finset.mem_Ioi.mp p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_spectralUpperPair (d : ℕ) :
    Fintype.card (UpperPair d) = d * (d - 1) / 2 := by
  rw [Fintype.card_congr (spectralUpperPairEquiv d), Fintype.card_sigma]
  simp_rw [Fintype.card_coe, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range]
  simpa using (Finset.sum_range_reflect (fun i => i) d).trans (Finset.sum_range_id d)

private theorem vandermondeSquared_eq_upperPair_prod {d : ℕ} (w : Fin d → ℝ) :
    vandermondeSquared w = ∏ p : UpperPair d, (w p.1.2 - w p.1.1) ^ 2 := by
  classical
  calc
    vandermondeSquared w = ∏ i, ∏ j : ↥(Finset.Ioi i), (w j.1 - w i) ^ 2 := by
      rw [vandermondeSquared]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_coe_sort]
    _ = ∏ p : (Σ i : Fin d, ↥(Finset.Ioi i)), (w p.2.1 - w p.1) ^ 2 := by
      rw [Fintype.prod_sigma]
    _ = ∏ p : UpperPair d, (w p.1.2 - w p.1.1) ^ 2 := by
      apply Fintype.prod_equiv (spectralUpperPairEquiv d).symm
      intro p
      rfl

private theorem det_spectralZeroJacobian {D : ℕ} (y : Fin D → ℝ) (t : ℝ) :
    (spectralZeroJacobian y t).det =
      t ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete y) := by
  rw [spectralZeroJacobian, Matrix.det_fromBlocks_zero₂₁, det_coneJacobian,
    Fin.snoc_last, Matrix.det_diagonal, Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_two, ← pow_two]
  have hprod : (∏ p : UpperPair (D + 1),
      (t * (simplexComplete y p.1.2 - simplexComplete y p.1.1)) ^ 2) =
        t ^ ((D + 1) * D) * vandermondeSquared (simplexComplete y) := by
    calc
      (∏ p : UpperPair (D + 1),
          (t * (simplexComplete y p.1.2 - simplexComplete y p.1.1)) ^ 2) =
          ∏ p : UpperPair (D + 1), t ^ 2 *
            (simplexComplete y p.1.2 - simplexComplete y p.1.1) ^ 2 := by
        simp_rw [mul_pow]
      _ = (∏ _p : UpperPair (D + 1), t ^ 2) * vandermondeSquared (simplexComplete y) := by
        rw [Finset.prod_mul_distrib, vandermondeSquared_eq_upperPair_prod]
      _ = t ^ ((D + 1) * D) * vandermondeSquared (simplexComplete y) := by
        rw [Finset.prod_const, ← pow_mul, Finset.card_univ, card_spectralUpperPair,
          Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (D + 1))]
        simp only [Nat.succ_sub_one]
  rw [hprod, ← mul_assoc, ← pow_add]

def spectralZeroBaseLinearMap {D : ℕ} (y : Fin D → ℝ) (t : ℝ) :
    HermitianCoords (D + 1) →ₗ[ℝ] HermitianCoords (D + 1) :=
  let E := WithLp.linearEquiv 2 ℝ (HermitianIndex (D + 1) → ℝ)
  E.symm.toLinearMap.comp ((Matrix.toLin' (spectralZeroJacobian y t)).comp E.toLinearMap)

private theorem det_spectralZeroBaseLinearMap {D : ℕ} (y : Fin D → ℝ) (t : ℝ) :
    LinearMap.det (spectralZeroBaseLinearMap y t) =
      t ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete y) := by
  have hconj := LinearMap.det_conj (Matrix.toLin' (spectralZeroJacobian y t))
    (WithLp.linearEquiv 2 ℝ (HermitianIndex (D + 1) → ℝ)).symm
  simp only [LinearEquiv.symm_symm] at hconj
  rw [spectralZeroBaseLinearMap, hconj, ← Matrix.toLin_eq_toLin',
    LinearMap.det_toLin, det_spectralZeroJacobian]

private theorem hermitianCongrMatrixLinearMap_apply {d : ℕ} (A : CMatrix d)
    (q : HermitianCoords d) :
    hermitianCongrMatrixLinearMap A q =
      hermitianCoordsOfMatrix (Aᴴ * matrixOfHermitianCoords q * A) := rfl

def spectralInputIndexEquiv (D : ℕ) : HermitianIndex (D + 1) ≃ HermitianIndex (D + 1) where
  toFun q := match q with
    | Sum.inl i => Sum.inl ((finSuccEquivLast (n := D)).symm (finSuccEquiv D i))
    | Sum.inr p => Sum.inr p
  invFun q := match q with
    | Sum.inl i => Sum.inl ((finSuccEquiv D).symm (finSuccEquivLast (n := D) i))
    | Sum.inr p => Sum.inr p
  left_inv q := by
    rcases q with i | p
    · simp
    · rfl
  right_inv q := by
    rcases q with i | p
    · simp
    · rfl

noncomputable def spectralInputLinearIsometry (D : ℕ) :
    HermitianCoords (D + 1) ≃ₗᵢ[ℝ] HermitianCoords (D + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (spectralInputIndexEquiv D)

def spectralRayDerivAtZeroLinearMap {D : ℕ} (V : MatrixUnitary (D + 1))
    (y : Fin D → ℝ) (t : ℝ) : SpectralRayDomain D →ₗ[ℝ] SpectralRayDomain D :=
  let E := spectralDomainLinearIsometry D
  E.symm.toLinearEquiv.toLinearMap.comp
    ((hermitianCongrMatrixLinearMap (star (V : CMatrix (D + 1)))).comp
      ((spectralZeroBaseLinearMap y t).comp
        ((spectralInputLinearIsometry D).toLinearEquiv.toLinearMap.comp
          E.toLinearEquiv.toLinearMap)))

noncomputable def spectralRayDerivAtZero {D : ℕ} (V : MatrixUnitary (D + 1))
    (y : Fin D → ℝ) (t : ℝ) : SpectralRayDomain D →L[ℝ] SpectralRayDomain D :=
  LinearMap.toContinuousLinearMap (spectralRayDerivAtZeroLinearMap V y t)

theorem det_spectralRayDerivAtZero {D : ℕ}
    (V : MatrixUnitary (D + 1)) (y : Fin D → ℝ) {t : ℝ} (ht : 0 < t) :
    |(spectralRayDerivAtZero V y t).det| =
      t ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete y) := by
  have hconj := LinearMap.det_conj
    ((hermitianCongrMatrixLinearMap (star (V : CMatrix (D + 1)))).comp
      ((spectralZeroBaseLinearMap y t).comp
        (spectralInputLinearIsometry D).toLinearEquiv.toLinearMap))
      (spectralDomainLinearIsometry D).symm.toLinearEquiv
  have hdet : LinearMap.det (spectralRayDerivAtZeroLinearMap V y t) =
      LinearMap.det ((hermitianCongrMatrixLinearMap (star (V : CMatrix (D + 1)))).comp
        ((spectralZeroBaseLinearMap y t).comp
          (spectralInputLinearIsometry D).toLinearEquiv.toLinearMap)) := by
    simpa only [spectralRayDerivAtZeroLinearMap, LinearMap.comp_assoc,
      LinearIsometryEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm] using hconj
  have hisom : |(spectralInputLinearIsometry D).toLinearEquiv.toLinearMap.det| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact (spectralInputLinearIsometry D).toLinearIsometry.normDet_eq_one
  change |LinearMap.det (spectralRayDerivAtZeroLinearMap V y t)| = _
  rw [hdet, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul,
    abs_det_hermitianCongrMatrixLinearMap, det_spectralZeroBaseLinearMap, hisom, mul_one]
  have hnorm : ‖(V : CMatrix (D + 1)).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary V.prop)
  rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, norm_star, hnorm,
    one_pow, one_mul, abs_of_nonneg]
  exact mul_nonneg (pow_nonneg ht.le _) (vandermondeSquared_nonneg _)

private theorem rayDiagonal_eq_deriv_add_zero {D : ℕ} (q : SpectralRayDomain D) :
    Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) =
      rayDiagonalDerivLinearMap q +
        Matrix.diagonal (fun i => (simplexComplete (0 : Fin D → ℝ) i : ℂ)) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, rayDiagonalDerivLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [simplexCompleteLinear, simplexComplete_last, rayY]
      ring
    · simp [simplexCompleteLinear, simplexComplete_castSucc, rayY]
  · simp [Matrix.diagonal_apply_ne _ h, rayDiagonalDerivLinearMap]

private theorem hasFDerivAt_rayDiagonal {D : ℕ} (q : SpectralRayDomain D) :
    HasFDerivAt (fun q : SpectralRayDomain D =>
      Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)))
      (LinearMap.toContinuousLinearMap rayDiagonalDerivLinearMap) q := by
  have h := ((LinearMap.toContinuousLinearMap rayDiagonalDerivLinearMap).hasFDerivAt
    (x := q)).add_const (Matrix.diagonal (fun i => (simplexComplete (0 : Fin D → ℝ) i : ℂ)))
  have heq : (fun q : SpectralRayDomain D =>
      Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ))) =
      (fun q => rayDiagonalDerivLinearMap q +
        Matrix.diagonal (fun i => (simplexComplete (0 : Fin D → ℝ) i : ℂ))) := by
    funext q
    exact rayDiagonal_eq_deriv_add_zero q
  rw [heq]
  exact h

@[simp] private theorem spectralDomain_apply_off {D : ℕ} (q : SpectralRayDomain D)
    (p : OffDiagRealIndex (D + 1)) :
    spectralDomainLinearIsometry D q (Sum.inr p) = q (Sum.inl p) := rfl

@[simp] private theorem spectralDomain_apply_diag {D : ℕ} (q : SpectralRayDomain D)
    (i : Fin (D + 1)) :
    spectralDomainLinearIsometry D q (Sum.inl i) = q (Sum.inr (finSuccEquiv D i)) := rfl

@[simp] private theorem spectralInput_apply_off {D : ℕ} (q : HermitianCoords (D + 1))
    (p : OffDiagRealIndex (D + 1)) :
    spectralInputLinearIsometry D q (Sum.inr p) = q (Sum.inr p) := rfl

@[simp] private theorem spectralInput_apply_diag {D : ℕ} (q : HermitianCoords (D + 1))
    (i : Fin (D + 1)) :
    spectralInputLinearIsometry D q (Sum.inl i) =
      q (Sum.inl ((finSuccEquiv D).symm (finSuccEquivLast (n := D) i))) := rfl

private theorem spectralZeroBase_apply_off {D : ℕ} (y : Fin D → ℝ) (t : ℝ)
    (q : HermitianCoords (D + 1)) (p : OffDiagRealIndex (D + 1)) :
    spectralZeroBaseLinearMap y t q (Sum.inr p) =
      t * (simplexComplete y p.1.1.2 - simplexComplete y p.1.1.1) * q (Sum.inr p) := by
  simp [spectralZeroBaseLinearMap, spectralZeroJacobian, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]
  exact Matrix.mulVec_diagonal _ _ _

private theorem spectralZeroBase_apply_diag {D : ℕ} (y : Fin D → ℝ) (t : ℝ)
    (q : HermitianCoords (D + 1)) (i : Fin (D + 1)) :
    spectralZeroBaseLinearMap y t q (Sum.inl i) =
      coneDeriv (Fin.snoc y t) (fun j => q (Sum.inl j)) i := by
  simp [spectralZeroBaseLinearMap, spectralZeroJacobian, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, coneDeriv]

theorem spectralRayDerivAtZero_apply_off {D : ℕ} (y : Fin D → ℝ) (t : ℝ)
    (q : HermitianCoords (D + 1)) (p : OffDiagRealIndex (D + 1)) :
    spectralZeroBaseLinearMap y t q (Sum.inr p) =
      t * (simplexComplete y p.1.1.2 - simplexComplete y p.1.1.1) * q (Sum.inr p) :=
  spectralZeroBase_apply_off y t q p

theorem spectralRayDerivAtZero_apply_diag {D : ℕ} (y : Fin D → ℝ) (t : ℝ)
    (q : HermitianCoords (D + 1)) (i : Fin (D + 1)) :
    spectralZeroBaseLinearMap y t q (Sum.inl i) =
      coneDeriv (Fin.snoc y t) (fun j => q (Sum.inl j)) i :=
  spectralZeroBase_apply_diag y t q i

@[simp] private theorem spectralInput_domain_castSucc {D : ℕ} (δ : SpectralRayDomain D)
    (j : Fin D) :
    spectralInputLinearIsometry D (spectralDomainLinearIsometry D δ)
      (Sum.inl j.castSucc) = rayY δ j := by
  simp only [spectralInput_apply_diag, spectralDomain_apply_diag,
    finSuccEquivLast_castSucc, finSuccEquiv_symm_some, finSuccEquiv_succ]
  rfl

@[simp] private theorem spectralInput_domain_last {D : ℕ} (δ : SpectralRayDomain D) :
    spectralInputLinearIsometry D (spectralDomainLinearIsometry D δ)
      (Sum.inl (Fin.last D)) = rayT δ := by
  simp only [spectralInput_apply_diag, spectralDomain_apply_diag,
    finSuccEquivLast_last]
  rfl

private noncomputable def spectralZeroBaseMatrix {D : ℕ} (y : Fin D → ℝ) (t : ℝ)
    (δ : SpectralRayDomain D) : CMatrix (D + 1) :=
  let Dmat : CMatrix (D + 1) := Matrix.diagonal (fun i => (simplexComplete y i : ℂ))
  (t : ℂ) • (skewOffDiagonalLinearMap δ * Dmat + rayDiagonalDerivLinearMap δ -
    Dmat * skewOffDiagonalLinearMap δ) + (rayTLinearMap δ : ℂ) • Dmat

private theorem matrixOfHermitianCoords_spectralZeroBase {D : ℕ} (y : Fin D → ℝ) (t : ℝ)
    (δ : SpectralRayDomain D) :
    matrixOfHermitianCoords (spectralZeroBaseLinearMap y t
      (spectralInputLinearIsometry D (spectralDomainLinearIsometry D δ))) =
        spectralZeroBaseMatrix y t δ := by
  apply Matrix.ext
  intro i j
  by_cases h : i < j
  · have h' : ¬ j < i := by omega
    simp only [matrixOfHermitianCoords, h, h',
      hermitianOffRe, hermitianOffIm, skewOffDiagonalLinearMap,
      spectralZeroBase_apply_off, spectralInput_apply_off, spectralDomain_apply_off,
      spectralZeroBaseMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, skewOffDiagonal, rayOffRe, rayOffIm,
      rayDiagonalDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.diagonal_apply_ne _ (by omega : i ≠ j), rayTLinearMap_apply]
    push_cast
    ring
  · by_cases h' : j < i
    · have h'' : ¬ i < j := h
      simp only [matrixOfHermitianCoords, h, h',
        hermitianOffRe, hermitianOffIm, skewOffDiagonalLinearMap,
      spectralZeroBase_apply_off, spectralInput_apply_off, spectralDomain_apply_off,
        spectralZeroBaseMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, skewOffDiagonal, rayOffRe, rayOffIm,
        rayDiagonalDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.diagonal_apply_ne _ (by omega : i ≠ j), rayTLinearMap_apply]
      push_cast
      ring
    · have hij : i = j := by omega
      subst j
      simp only [matrixOfHermitianCoords, lt_irrefl, ↓reduceDIte,
        hermitianDiag, skewOffDiagonalLinearMap,
        spectralZeroBase_apply_diag, spectralZeroBaseMatrix, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        skewOffDiagonal, rayDiagonalDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.diagonal_apply_eq, rayTLinearMap_apply]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp only [coneDeriv_apply_last, Fin.snoc_last, spectralInput_domain_last,
          simplexComplete_last, simplexCompleteLinear, Fin.snoc_castSucc,
          spectralInput_domain_castSucc, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
        push_cast
        ring
      · simp only [coneDeriv_apply_castSucc, Fin.snoc_last, spectralInput_domain_last,
          simplexComplete_castSucc, simplexCompleteLinear, Fin.snoc_castSucc,
          spectralInput_domain_castSucc, Pi.zero_apply]
        push_cast
        ring

private theorem spectralRayDerivAtZeroLinearMap_apply {D : ℕ}
    (V : MatrixUnitary (D + 1)) (y : Fin D → ℝ) (t : ℝ) (δ : SpectralRayDomain D) :
    (spectralDomainLinearIsometry D).toLinearEquiv
      (spectralRayDerivAtZeroLinearMap V y t δ) =
      hermitianCoordsOfMatrix ((V : CMatrix (D + 1)) * spectralZeroBaseMatrix y t δ *
        star (V : CMatrix (D + 1))) := by
  simp only [spectralRayDerivAtZeroLinearMap, LinearMap.comp_apply,
    LinearIsometryEquiv.toLinearEquiv_symm]
  change (spectralDomainLinearIsometry D).toLinearEquiv
    ((spectralDomainLinearIsometry D).toLinearEquiv.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  change hermitianCongrMatrixLinearMap (star (V : CMatrix (D + 1)))
    (spectralZeroBaseLinearMap y t
      (spectralInputLinearIsometry D (spectralDomainLinearIsometry D δ))) = _
  rw [hermitianCongrMatrixLinearMap_apply, matrixOfHermitianCoords_spectralZeroBase]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

theorem hasFDerivAt_spectralSelfMap_zero {D : ℕ} (V : MatrixUnitary (D + 1))
    (y : Fin D → ℝ) (t : ℝ) :
    HasFDerivAt (spectralSelfMap V) (spectralRayDerivAtZero V y t)
      (rayPointZero y t) := by
  let q₀ := rayPointZero y t
  have hskew : HasFDerivAt (skewOffDiagonal (D := D))
      (LinearMap.toContinuousLinearMap skewOffDiagonalLinearMap) q₀ :=
    (LinearMap.toContinuousLinearMap skewOffDiagonalLinearMap).hasFDerivAt
  have hexp : HasFDerivAt (fun q : SpectralRayDomain D => NormedSpace.exp (skewOffDiagonal q))
      (LinearMap.toContinuousLinearMap skewOffDiagonalLinearMap) q₀ := by
    have hexp0 : HasFDerivAt (fun A : CMatrix (D + 1) => NormedSpace.exp A)
        (1 : CMatrix (D + 1) →L[ℝ] CMatrix (D + 1)) (skewOffDiagonal q₀) := by
      simp only [q₀, skewOffDiagonal_rayPointZero]
      exact hasFDerivAt_exp_zero
    have h := hexp0.comp q₀ hskew
    convert! h using 1
  have hexpNeg : HasFDerivAt (fun q : SpectralRayDomain D =>
      NormedSpace.exp (-skewOffDiagonal q))
      (-LinearMap.toContinuousLinearMap skewOffDiagonalLinearMap) q₀ := by
    have hexp0 : HasFDerivAt (fun A : CMatrix (D + 1) => NormedSpace.exp A)
        (1 : CMatrix (D + 1) →L[ℝ] CMatrix (D + 1)) (-skewOffDiagonal q₀) := by
      simp only [q₀, skewOffDiagonal_rayPointZero, neg_zero]
      exact hasFDerivAt_exp_zero
    have h := hexp0.comp q₀ hskew.neg
    convert! h using 1
  have hleft := HasFDerivAt.mul' (𝕜 := ℝ)
    (hasFDerivAt_const (x := q₀) (c := (V : CMatrix (D + 1)))) hexp
  have hmiddle := HasFDerivAt.mul' (𝕜 := ℝ) hleft (hasFDerivAt_rayDiagonal q₀)
  have hH := HasFDerivAt.mul' (𝕜 := ℝ) hmiddle hexpNeg
  have hH' := hH.mul_const' (star (V : CMatrix (D + 1)))
  have hT : HasFDerivAt (fun q : SpectralRayDomain D => rayT q)
      (LinearMap.toContinuousLinearMap rayTLinearMap) q₀ :=
    (LinearMap.toContinuousLinearMap rayTLinearMap).hasFDerivAt
  have hComputed := hT.smul hH'
  have hmap := (LinearMap.toContinuousLinearMap hermitianCoordsOfMatrixLinearMap).hasFDerivAt.comp
    q₀ hComputed
  have hself := (spectralDomainLinearIsometry D).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt.comp q₀ hmap
  convert! hself using 1
  apply ContinuousLinearMap.ext
  intro δ
  apply (spectralDomainLinearIsometry D).toLinearEquiv.injective
  change (spectralDomainLinearIsometry D).toLinearEquiv
    (spectralRayDerivAtZeroLinearMap V y t δ) = _
  rw [spectralRayDerivAtZeroLinearMap_apply]
  change _ = (spectralDomainLinearIsometry D).toLinearEquiv
    ((spectralDomainLinearIsometry D).toLinearEquiv.symm _)
  rw [LinearEquiv.apply_symm_apply]
  erw [ContinuousLinearMap.comp_apply]
  change _ = hermitianCoordsOfMatrix _
  simp! [spectralZeroBaseMatrix, q₀, rayPointZero_y,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_symm_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, add_apply, zero_apply, neg_apply]
  erw [smul_apply]
  erw [smul_apply]
  erw [smul_apply]
  erw [smul_apply]
  congr 1
  simp only [smul_eq_mul, one_smul]
  have hneg : ((-LinearMap.toContinuousLinearMap skewOffDiagonalLinearMap) δ) =
      -skewOffDiagonalLinearMap δ := rfl
  have hzero : (0 : SpectralRayDomain D →L[ℝ] CMatrix (D + 1)) δ = 0 := rfl
  erw [hneg, hzero]
  have hy : rayY (rayPointZero y t) = y := by
    funext j
    exact rayPointZero_y y t j
  rw [hy]
  noncomm_ring
  simp only [smul_add, smul_zero, add_zero, smul_neg, neg_smul]
  erw [skewOffDiagonalLinearMap_apply, rayDiagonalDerivLinearMap_apply]
  abel_nf

theorem spectralRayDeriv_eq_atZero {D : ℕ} (V : MatrixUnitary (D + 1))
    (y : Fin D → ℝ) (t : ℝ) :
    spectralRayDeriv V (rayPointZero y t) = spectralRayDerivAtZero V y t :=
  (hasFDerivAt_spectralSelfMap_zero V y t).fderiv

noncomputable def spectralRayDerivEquivAtZero {D : ℕ} (V : MatrixUnitary (D + 1))
    (y : Fin D → ℝ) (hy : Function.Injective (simplexComplete y)) {t : ℝ} (ht : 0 < t) :
    SpectralRayDomain D ≃L[ℝ] SpectralRayDomain D := by
  have hpos : 0 < |(spectralRayDerivAtZero V y t).det| := by
    rw [det_spectralRayDerivAtZero V y ht]
    exact mul_pos (pow_pos ht _) ((vandermondeSquared_pos_iff _).mpr hy)
  have hdet : LinearMap.det (spectralRayDerivAtZeroLinearMap V y t) ≠ 0 := by
    change (spectralRayDerivAtZero V y t).det ≠ 0
    exact abs_pos.mp hpos
  have hker : LinearMap.ker (spectralRayDerivAtZeroLinearMap V y t) = ⊥ := by
    by_contra hne
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  exact (LinearMap.linearEquivOfInjective (spectralRayDerivAtZeroLinearMap V y t)
    (LinearMap.ker_eq_bot.mp hker) rfl).toContinuousLinearEquiv

theorem hasStrictFDerivAt_spectralSelfMap_zero {D : ℕ} (V : MatrixUnitary (D + 1))
    (y : Fin D → ℝ) (hy : Function.Injective (simplexComplete y)) {t : ℝ} (ht : 0 < t) :
    HasStrictFDerivAt (spectralSelfMap V)
      (spectralRayDerivEquivAtZero V y hy ht : SpectralRayDomain D →L[ℝ] SpectralRayDomain D)
      (rayPointZero y t) := by
  have h := (contDiff_spectralSelfMap (k := 1) V).contDiffAt.hasStrictFDerivAt
    (hasFDerivAt_spectralSelfMap_zero V y t) one_ne_zero
  convert h using 1
  ext x
  rfl

noncomputable def spectralRayChartAt {D : ℕ} (V : MatrixUnitary (D + 1))
    (y : Fin D → ℝ) (hy : Function.Injective (simplexComplete y)) {t : ℝ} (ht : 0 < t) :
    OpenPartialHomeomorph (SpectralRayDomain D) (SpectralRayDomain D) :=
  (hasStrictFDerivAt_spectralSelfMap_zero V y hy ht).toOpenPartialHomeomorph
    (spectralSelfMap V)

theorem lintegral_spectralRayChartAt {D : ℕ} (V : MatrixUnitary (D + 1))
    (y : Fin D → ℝ) (hy : Function.Injective (simplexComplete y)) {t : ℝ} (ht : 0 < t)
    (g : SpectralRayDomain D → ℝ≥0∞) :
    ∫⁻ q in (spectralRayChartAt V y hy ht).target, g q ∂volume =
      ∫⁻ x in (spectralRayChartAt V y hy ht).source,
        ENNReal.ofReal |(spectralRayDeriv V x).det| * g (spectralSelfMap V x) ∂volume := by
  rw [← (spectralRayChartAt V y hy ht).image_source_eq_target]
  have hinj : Set.InjOn (spectralSelfMap V) (spectralRayChartAt V y hy ht).source := by
    simpa only [spectralRayChartAt, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using
      (spectralRayChartAt V y hy ht).injOn
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (spectralRayChartAt V y hy ht).open_source.measurableSet
    (fun x _ => (hasFDerivAt_spectralSelfMap V x).hasFDerivWithinAt) hinj g

theorem wishartRay_exponent_algebra {n D : ℕ} (hn : D + 1 ≤ n) :
    D + (D + 1) * D + (D + 1) * (n - (D + 1)) = (D + 1) * n - 1 := by
  cases D with
  | zero => simp
  | succ D =>
      have hpos : 1 ≤ (D + 1 + 1) * n := by
        have hnpos : 0 < n := by omega
        have : 0 < (D + 1 + 1) * n := by positivity
        omega
      have hInt : ((D + 1 : ℕ) : ℤ) + (D + 1 + 1) * (D + 1) +
          (D + 1 + 1) * ((n - (D + 1 + 1) : ℕ) : ℤ) =
            (((D + 1 + 1) * n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hn, Nat.cast_sub hpos]
        push_cast
        ring
      exact_mod_cast hInt

noncomputable def wishartRayJacobianDensity (n D : ℕ)
    (p : ProbabilitySimplex (D + 1)) (t : ℝ) : ℝ :=
  t ^ ((D + 1) * n - 1) * Real.exp (-t / 2) * wishartKernelReal n D p

theorem wishartRayJacobianDensity_eq {n D : ℕ} (hn : D + 1 ≤ n)
    (p : ProbabilitySimplex (D + 1)) (t : ℝ) :
    wishartRayJacobianDensity n D p t =
      t ^ (D + (D + 1) * D) * vandermondeSquared p.1 *
        (t ^ ((D + 1) * (n - (D + 1))) *
          (∏ i, p.1 i ^ (n - (D + 1))) * Real.exp (-t / 2)) := by
  rw [wishartRayJacobianDensity, wishartKernelReal, ← wishartRay_exponent_algebra hn]
  ring

def simplexOpenPoint {D : ℕ} {y : Fin D → ℝ} (hy : y ∈ simplexOpenChart D) :
    ProbabilitySimplex (D + 1) :=
  ⟨simplexComplete y, by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [simplexComplete_last]
      exact sub_nonneg.mpr hy.2.le
    · simp only [simplexComplete_castSucc]
      exact (hy.1 j).le, sum_simplexComplete y⟩

@[simp] theorem simplexOpenPoint_apply {D : ℕ} {y : Fin D → ℝ}
    (hy : y ∈ simplexOpenChart D) : (simplexOpenPoint hy).1 = simplexComplete y := rfl

theorem wishartMatrixKernelReal_spectralRay {n D : ℕ} (V : MatrixUnitary (D + 1))
    {y : Fin D → ℝ} (hy : y ∈ simplexOpenChart D) {t : ℝ} (ht : 0 < t) :
    wishartMatrixKernelReal n (D + 1)
      ⟨hermitianCoordsOfMatrix (spectralRayMatrix V (rayPointZero y t)), by
        rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _
          (spectralRayMatrix_isHermitian V _)]
        exact spectralRayMap_posDef V _ (by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [rayPointZero_y, simplexComplete_last]
            exact sub_pos.mpr hy.2
          · simp only [rayPointZero_y, simplexComplete_castSucc]
            exact hy.1 j) ht⟩ =
      t ^ ((D + 1) * (n - (D + 1))) *
        (∏ i, simplexComplete y i ^ (n - (D + 1))) * Real.exp (-t / 2) := by
  rw [wishartMatrixKernelReal, matrixOfHermitianCoords_hermitianCoordsOfMatrix _
    (spectralRayMatrix_isHermitian V _)]
  have hdet : (spectralRayMatrix V (rayPointZero y t)).det.re =
      t ^ (D + 1) * ∏ i, simplexComplete y i := by
    rw [spectralRayMatrix_det]
    simp only [rayPointZero_t]
    norm_cast
  rw [hdet, spectralRayMatrix_trace]
  simp only [rayPointZero_t, Complex.ofReal_re, mul_pow, Finset.prod_pow]
  ring

theorem wishartRayJacobianDensity_eq_spectral {n D : ℕ} (hn : D + 1 ≤ n)
    (V : MatrixUnitary (D + 1)) {y : Fin D → ℝ} (hy : y ∈ simplexOpenChart D)
    {t : ℝ} (ht : 0 < t) :
    wishartRayJacobianDensity n D (simplexOpenPoint hy) t =
      t ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete y) *
        wishartMatrixKernelReal n (D + 1)
          ⟨hermitianCoordsOfMatrix (spectralRayMatrix V (rayPointZero y t)), by
            rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _
              (spectralRayMatrix_isHermitian V _)]
            exact spectralRayMap_posDef V _ (by
              intro i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp only [rayPointZero_y, simplexComplete_last]
                exact sub_pos.mpr hy.2
              · simp only [rayPointZero_y, simplexComplete_castSucc]
                exact hy.1 j) ht⟩ := by
  rw [wishartMatrixKernelReal_spectralRay V hy ht, wishartRayJacobianDensity_eq hn]
  simp only [simplexOpenPoint_apply]

theorem lintegral_wishartRayRadial {n D : ℕ} (hn : D + 1 ≤ n)
    (p : ProbabilitySimplex (D + 1)) :
    ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (wishartRayJacobianDensity n D p t) =
      ENNReal.ofReal ((2 : ℝ) ^ (((D + 1) * n : ℕ) : ℝ) *
        Real.Gamma (((D + 1) * n : ℕ) : ℝ) * wishartKernelReal n D p) := by
  have haNat : 0 < (D + 1) * n := Nat.mul_pos (Nat.succ_pos D) (by omega)
  have ha : 0 < (((D + 1) * n : ℕ) : ℝ) := by exact_mod_cast haNat
  have hcast : (((D + 1) * n : ℕ) : ℝ) - 1 = (((D + 1) * n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (wishartRayJacobianDensity n D p t) =
        ENNReal.ofReal (wishartKernelReal n D p) *
          ENNReal.ofReal (t ^ ((((D + 1) * n : ℕ) : ℝ) - 1) *
            Real.exp (-((1 / 2 : ℝ) * t))) := by
    intro t ht
    have hexp : -t / 2 = -((1 / 2 : ℝ) * t) := by ring
    rw [wishartRayJacobianDensity, hexp, hcast, Real.rpow_natCast]
    have hp : 0 ≤ t ^ ((D + 1) * n - 1) * Real.exp (-((1 / 2 : ℝ) * t)) :=
      mul_nonneg (pow_nonneg (Set.mem_Ioi.1 ht).le _) (Real.exp_pos _).le
    rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_mul (pow_nonneg (Set.mem_Ioi.1 ht).le _)]
    ring
  calc
    ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (wishartRayJacobianDensity n D p t) =
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (wishartKernelReal n D p) *
          ENNReal.ofReal (t ^ ((((D + 1) * n : ℕ) : ℝ) - 1) *
            Real.exp (-((1 / 2 : ℝ) * t))) := by
      exact setLIntegral_congr_fun measurableSet_Ioi hpoint
    _ = ENNReal.ofReal (wishartKernelReal n D p) *
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ ((((D + 1) * n : ℕ) : ℝ) - 1) *
          Real.exp (-((1 / 2 : ℝ) * t))) := by
      rw [lintegral_const_mul _ (by fun_prop)]
    _ = ENNReal.ofReal (wishartKernelReal n D p) *
        ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (((D + 1) * n : ℕ) : ℝ) *
          Real.Gamma (((D + 1) * n : ℕ) : ℝ)) := by
      rw [lintegral_gammaRadial ha (by norm_num : (0 : ℝ) < 1 / 2)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (((D + 1) * n : ℕ) : ℝ) *
        Real.Gamma (((D + 1) * n : ℕ) : ℝ) * wishartKernelReal n D p) := by
      rw [← ENNReal.ofReal_mul (wishartKernelReal_nonneg n D p)]
      congr 1
      push_cast
      ring_nf

/-- Canonical decreasing real eigenvalues of a Hermitian coordinate matrix. -/
def spectrumOfCoords {d : ℕ} (q : HermitianCoords d) : Fin d → ℝ :=
  spectrumOfHermitian (matrixOfHermitianCoords_isHermitian q)

/-- Coefficientwise real part of a multivariate complex polynomial. -/
noncomputable def realPartMvPolynomial {σ : Type*} (p : MvPolynomial σ ℂ) :
    MvPolynomial σ ℝ :=
  .ofCoeff <| Finsupp.mapRange Complex.re (by simp) <| AddMonoidAlgebra.coeff p

private theorem map_ofReal_realPartMvPolynomial {σ : Type*} (p : MvPolynomial σ ℂ)
    (hp : MvPolynomial.map (starRingEnd ℂ) p = p) :
    MvPolynomial.map Complex.ofRealHom (realPartMvPolynomial p) = p := by
  rw [realPartMvPolynomial, MvPolynomial.map_mapRange_eq_iff]
  intro m
  apply Complex.conj_eq_iff_re.mp
  have h := congrArg (fun q : MvPolynomial σ ℂ => q.coeff m) hp
  rw [MvPolynomial.coeff_map] at h
  exact h

/-- Coefficientwise real part of a polynomial with multivariate complex coefficients. -/
noncomputable def realPartPolynomial {σ : Type*} (p : Polynomial (MvPolynomial σ ℂ)) :
    Polynomial (MvPolynomial σ ℝ) :=
  .ofCoeff <| Finsupp.mapRange realPartMvPolynomial (by simp [realPartMvPolynomial]) <|
    AddMonoidAlgebra.coeff p

private theorem map_ofReal_realPartPolynomial {σ : Type*} (p : Polynomial (MvPolynomial σ ℂ))
    (hp : p.map (MvPolynomial.map (starRingEnd ℂ)) = p) :
    (realPartPolynomial p).map (MvPolynomial.map Complex.ofRealHom) = p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  have h := congrArg (fun q : Polynomial (MvPolynomial σ ℂ) => q.coeff n) hp
  simp only [realPartPolynomial, Polynomial.coeff_map, Finsupp.mapRange_apply]
  exact map_ofReal_realPartMvPolynomial _ (by simpa using h)

private theorem discr_map_of_monic {R S : Type*} [CommRing R] [CommRing S]
    (p : Polynomial R) (hp : p.Monic) (φ : R →+* S) :
    (p.map φ).discr = φ p.discr := by
  nontriviality S
  have hpmap : (p.map φ).Monic := hp.map φ
  have hnat : (p.map φ).natDegree = p.natDegree := hp.natDegree_map φ
  by_cases hn : p.natDegree = 0
  · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hn
    subst p
    have hdR : (1 : R[X]).discr = 1 := by simpa using Polynomial.discr_C (1 : R)
    have hdS : (1 : S[X]).discr = 1 := by simpa using Polynomial.discr_C (1 : S)
    rw [Polynomial.map_one, hdR, hdS, map_one]
  · have hdeg : 0 < p.degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos]
      exact Nat.pos_of_ne_zero hn
    have hdegmap : 0 < (p.map φ).degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos, hnat]
      exact Nat.pos_of_ne_zero hn
    have h₁ := Polynomial.resultant_deriv hdeg
    have h₂ := Polynomial.resultant_deriv hdegmap
    have hmap : (p.map φ).resultant (p.map φ).derivative (p.map φ).natDegree
        ((p.map φ).natDegree - 1) = φ (p.resultant p.derivative p.natDegree (p.natDegree - 1)) := by
      rw [Polynomial.derivative_map, hnat]
      exact Polynomial.resultant_map_map p p.derivative p.natDegree (p.natDegree - 1) φ
    rw [h₁] at hmap
    rw [h₂] at hmap
    simp only [hp.leadingCoeff, hpmap.leadingCoeff, map_mul, map_pow, map_neg, map_one,
      hnat] at hmap
    have hsign : IsUnit ((-1 : S) ^ (p.natDegree * (p.natDegree - 1) / 2)) :=
      isUnit_neg_one.pow _
    exact hsign.mul_left_cancel (by simpa only [mul_one] using hmap)

/-- The universal Hermitian matrix with independent real and imaginary coordinate variables. -/
noncomputable def symbolicHermitianMatrix (d : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (HermitianIndex d) ℂ) :=
  fun i j =>
    if h : i < j then
      let p : UpperPair d := ⟨(i, j), h⟩
      MvPolynomial.X (Sum.inr (p, 0)) + MvPolynomial.X (Sum.inr (p, 1)) *
        MvPolynomial.C Complex.I
    else if h' : j < i then
      let p : UpperPair d := ⟨(j, i), h'⟩
      MvPolynomial.X (Sum.inr (p, 0)) - MvPolynomial.X (Sum.inr (p, 1)) *
        MvPolynomial.C Complex.I
    else
      MvPolynomial.X (Sum.inl i)

private theorem map_star_symbolicHermitianMatrix (d : ℕ) :
    (symbolicHermitianMatrix d).map (MvPolynomial.map (starRingEnd ℂ)) =
      (symbolicHermitianMatrix d).transpose := by
  ext i j
  by_cases h : i < j
  · have h' : ¬ j < i := by omega
    simp [symbolicHermitianMatrix, h, h', Matrix.transpose_apply]
    ring
  · by_cases h' : j < i
    · have h'' : ¬ i < j := h
      simp [symbolicHermitianMatrix, h, h', Matrix.transpose_apply]
    · have hij : i = j := by omega
      subst j
      simp [symbolicHermitianMatrix]

private theorem map_star_symbolicCharpoly (d : ℕ) :
    (symbolicHermitianMatrix d).charpoly.map (MvPolynomial.map (starRingEnd ℂ)) =
      (symbolicHermitianMatrix d).charpoly := by
  calc
    _ = ((symbolicHermitianMatrix d).map (MvPolynomial.map (starRingEnd ℂ))).charpoly :=
      (Matrix.charpoly_map _ _).symm
    _ = (symbolicHermitianMatrix d).transpose.charpoly := by
      rw [map_star_symbolicHermitianMatrix]
    _ = _ := Matrix.charpoly_transpose _

/-- The real coefficientwise characteristic polynomial of the symbolic Hermitian matrix. -/
noncomputable def symbolicRealCharpoly (d : ℕ) :
    Polynomial (MvPolynomial (HermitianIndex d) ℝ) :=
  realPartPolynomial (symbolicHermitianMatrix d).charpoly

private theorem map_ofReal_symbolicRealCharpoly (d : ℕ) :
    (symbolicRealCharpoly d).map (MvPolynomial.map Complex.ofRealHom) =
      (symbolicHermitianMatrix d).charpoly := by
  exact map_ofReal_realPartPolynomial _ (map_star_symbolicCharpoly d)

private noncomputable def evalSymbolic {d : ℕ} (q : HermitianCoords d) :
    MvPolynomial (HermitianIndex d) ℂ →+* ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i => (WithLp.ofLp q i : ℂ))

private theorem evalSymbolic_symbolicHermitianMatrix {d : ℕ} (q : HermitianCoords d) :
    (symbolicHermitianMatrix d).map (evalSymbolic q) = matrixOfHermitianCoords q := by
  ext i j
  by_cases h : i < j
  · simp [symbolicHermitianMatrix, matrixOfHermitianCoords, evalSymbolic, h,
      hermitianOffRe, hermitianOffIm]
  · by_cases h' : j < i
    · simp [symbolicHermitianMatrix, matrixOfHermitianCoords, evalSymbolic, h, h',
        hermitianOffRe, hermitianOffIm]
    · have hij : i = j := by omega
      subst j
      simp [symbolicHermitianMatrix, matrixOfHermitianCoords, evalSymbolic, hermitianDiag]

private theorem evalSymbolic_comp_map_ofReal {d : ℕ} (q : HermitianCoords d) :
    (evalSymbolic q).comp (MvPolynomial.map Complex.ofRealHom) =
      Complex.ofRealHom.comp (MvPolynomial.aeval (WithLp.ofLp q)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evalSymbolic]
  · intro i
    simp [evalSymbolic]

private theorem map_ofReal_eval_symbolicRealCharpoly {d : ℕ} (q : HermitianCoords d) :
    ((symbolicRealCharpoly d).map (MvPolynomial.aeval (WithLp.ofLp q)).toRingHom).map
        Complex.ofRealHom = (matrixOfHermitianCoords q).charpoly := by
  rw [Polynomial.map_map, ← evalSymbolic_comp_map_ofReal q, ← Polynomial.map_map,
    map_ofReal_symbolicRealCharpoly, ← Matrix.charpoly_map,
    evalSymbolic_symbolicHermitianMatrix]

private theorem monic_symbolicRealCharpoly (d : ℕ) : (symbolicRealCharpoly d).Monic := by
  apply (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective).monic_map_iff.mpr
  rw [map_ofReal_symbolicRealCharpoly]
  exact Matrix.charpoly_monic _

/-- The characteristic-polynomial discriminant as a real polynomial in Hermitian coordinates. -/
noncomputable def hermitianDiscriminant (d : ℕ) : MvPolynomial (HermitianIndex d) ℝ :=
  (symbolicRealCharpoly d).discr

/-- Evaluation of the real Hermitian discriminant, with the real-to-complex map explicit. -/
theorem aeval_hermitianDiscriminant {d : ℕ} (q : HermitianCoords d) :
    Complex.ofReal (MvPolynomial.aeval (WithLp.ofLp q) (hermitianDiscriminant d)) =
      Polynomial.discr (matrixOfHermitianCoords q).charpoly := by
  change Complex.ofRealHom ((MvPolynomial.aeval (WithLp.ofLp q)).toRingHom
    (hermitianDiscriminant d)) = _
  rw [hermitianDiscriminant,
    ← discr_map_of_monic (symbolicRealCharpoly d) (monic_symbolicRealCharpoly d)
      (MvPolynomial.aeval (WithLp.ofLp q)).toRingHom]
  rw [← map_ofReal_eval_symbolicRealCharpoly q]
  exact (discr_map_of_monic _ ((monic_symbolicRealCharpoly d).map _) Complex.ofRealHom).symm

private theorem charpoly_eq_prod_spectrum {d : ℕ} {A : CMatrix d} (hA : A.IsHermitian) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (spectrumOfHermitian hA i : ℂ)) := by
  rw [hA.charpoly_eq]
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let e' : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv
  change (∏ i, (Polynomial.X - Polynomial.C (hA.eigenvalues₀ (e.symm i) : ℂ))) =
    ∏ i, (Polynomial.X - Polynomial.C (hA.eigenvalues₀ (e' i) : ℂ))
  calc
    _ = ∏ j : Fin (Fintype.card (Fin d)),
        (Polynomial.X - Polynomial.C (hA.eigenvalues₀ j : ℂ)) :=
      Equiv.prod_comp e.symm _
    _ = _ := (Equiv.prod_comp e' _).symm

private theorem eval_prod_X_sub_C_derivative {d : ℕ} (w : Fin d → ℂ) (k : Fin d) :
    Polynomial.eval (w k) (Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (w i)))) =
      ∏ j ∈ Finset.univ.erase k, (w k - w j) := by
  rw [Polynomial.derivative_prod_finset]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  change (∑ a, Polynomial.eval (w k)
    ((∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (w b))) *
      Polynomial.derivative (Polynomial.X - Polynomial.C (w a)))) = _
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.derivative_X_sub_C, mul_one]
  apply Finset.sum_eq_single k
  · intro b _ hbk
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hbk, Finset.mem_univ k⟩)
    simp
  · intro hk
    simp at hk

private theorem sum_card_Ioi (d : ℕ) :
    ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range]
  simpa using (Finset.sum_range_reflect (fun i => i) d).trans (Finset.sum_range_id d)

private theorem ordered_pair_prod {d : ℕ} (w : Fin d → ℂ) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j)) =
      (-1) ^ (d * (d - 1) / 2) * (Matrix.vandermonde w).det ^ 2 := by
  have h := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (M := ℂ) (fun i j => w j - w i)
  rw [Matrix.det_vandermonde, ← Finset.prod_pow]
  simp_rw [← Finset.prod_pow]
  calc
    _ = ∏ i, ∏ j ∈ Finset.Ioi i, (w i - w j) * (w j - w i) := by
      simpa only [Finset.compl_singleton] using h.symm
    _ = ∏ i, ∏ j ∈ Finset.Ioi i, (-1) * (w j - w i) ^ 2 := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow_eq_pow_sum, sum_card_Ioi]

private theorem discr_charpoly_eq_vandermondeSquared {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) :
    Polynomial.discr A.charpoly = (vandermondeSquared (spectrumOfHermitian hA) : ℂ) := by
  have hchar := charpoly_eq_prod_spectrum hA
  by_cases hd : d = 0
  · subst d
    have hp : A.charpoly = 1 := Matrix.charpoly_monic A |>.natDegree_eq_zero.mp (by simp)
    rw [hp]
    have hdR : (1 : ℂ[X]).discr = 1 := by simpa using Polynomial.discr_C (1 : ℂ)
    rw [hdR]
    simp [vandermondeSquared]
  · have hdeg : 0 < A.charpoly.degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin]
      exact Nat.pos_of_ne_zero hd
    have hderiv : A.charpoly.derivative.natDegree ≤ d - 1 := by
      simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
        Polynomial.natDegree_derivative_le A.charpoly
    have hres := Polynomial.resultant_deriv hdeg
    have hresprod := Polynomial.resultant_eq_prod_eval A.charpoly A.charpoly.derivative
      (d - 1) hderiv hA.splits_charpoly
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hresprod
    have hroots : A.charpoly.roots = Multiset.map
        (fun i => (spectrumOfHermitian hA i : ℂ)) Finset.univ.val := by
      rw [hchar, Polynomial.roots_prod]
      · simp [Polynomial.roots_X_sub_C]
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have heval : (A.charpoly.roots.map A.charpoly.derivative.eval).prod =
        ∏ i, ∏ j ∈ Finset.univ.erase i,
          ((spectrumOfHermitian hA i : ℂ) - (spectrumOfHermitian hA j : ℂ)) := by
      rw [hroots]
      simp only [Function.comp_def, Fin.univ_val_map, Multiset.map_coe,
        List.map_ofFn, Multiset.prod_coe, List.prod_ofFn]
      rw [hchar]
      apply Finset.prod_congr rfl
      intro i _
      exact eval_prod_X_sub_C_derivative (fun i => (spectrumOfHermitian hA i : ℂ)) i
    have hdiscr : A.charpoly.discr =
        (-1) ^ (A.charpoly.natDegree * (A.charpoly.natDegree - 1) / 2) *
          A.charpoly.resultant A.charpoly.derivative A.charpoly.natDegree
            (A.charpoly.natDegree - 1) := by
      rw [hres, (Matrix.charpoly_monic A).leadingCoeff]
      simp only [mul_one]
      rw [← mul_assoc, ← mul_pow]
      simp
    rw [hdiscr, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hresprod]
    simp only [(Matrix.charpoly_monic A).leadingCoeff, one_pow, one_mul, heval,
      ordered_pair_prod]
    rw [← mul_assoc, ← mul_pow]
    simp only [neg_mul, one_mul, neg_neg, one_pow]
    have hdet : ((Matrix.vandermonde (fun i => spectrumOfHermitian hA i)).det : ℂ) =
        (Matrix.vandermonde (fun i => (spectrumOfHermitian hA i : ℂ))).det := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
      push_cast
      rfl
    rw [← hdet]
    exact_mod_cast (vandermondeSquared_eq_det_sq (fun i => spectrumOfHermitian hA i)).symm

/-- The complex absolute value of a Hermitian characteristic discriminant is Vandermonde squared. -/
theorem abs_discr_eq_vandermondeSquared {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) :
    ‖Polynomial.discr A.charpoly‖ = vandermondeSquared (spectrumOfHermitian hA) := by
  rw [discr_charpoly_eq_vandermondeSquared hA, Complex.norm_real,
    Real.norm_of_nonneg (vandermondeSquared_nonneg (spectrumOfHermitian hA))]

/-- The discriminant vanishes exactly on the non-injective Hermitian spectrum locus. -/
theorem discr_charpoly_eq_zero_iff_not_injective {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) :
    Polynomial.discr A.charpoly = 0 ↔ ¬ Function.Injective (spectrumOfHermitian hA) := by
  rw [discr_charpoly_eq_vandermondeSquared hA, Complex.ofReal_eq_zero,
    vandermondeSquared_eq_zero_iff_not_injective]

private theorem injective_spectrum_of_roots_nodup {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) (hroots : A.charpoly.roots.Nodup) :
    Function.Injective (spectrumOfHermitian hA) := by
  have heq : A.charpoly.roots =
      Multiset.map (Complex.ofReal ∘ hA.eigenvalues₀) Finset.univ.val := by
    exact hA.roots_charpoly_eq_eigenvalues₀
  have hn : (Multiset.map (Complex.ofReal ∘ hA.eigenvalues₀) Finset.univ.val).Nodup := by
    rw [← heq]
    exact hroots
  have hn0 : (Finset.univ.val.map hA.eigenvalues₀).Nodup := by
    apply Multiset.Nodup.of_map (Complex.ofReal ∘ id)
    simpa only [Multiset.map_map, Function.comp_id] using hn
  have hlist : (List.ofFn hA.eigenvalues₀).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [← Fin.univ_val_map]
    exact hn0
  have hi : Function.Injective hA.eigenvalues₀ := List.nodup_ofFn.mp hlist
  exact hi.comp (Fin.castOrderIso (Fintype.card_fin d).symm).injective

private theorem diagonal_roots_nodup (d : ℕ) :
    (Matrix.diagonal (fun i : Fin d => ((i : ℕ) : ℂ))).charpoly.roots.Nodup := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    simp only [Fin.univ_val_map]
    rw [Multiset.coe_nodup]
    exact List.nodup_ofFn_ofInjective (fun i j hij =>
      Fin.ext (Nat.cast_injective (Complex.ofReal_injective hij)))
  · simp only [Finset.prod_ne_zero_iff]
    intro a _
    exact Polynomial.X_sub_C_ne_zero _

/-- The Hermitian discriminant is nonzero as a real multivariate polynomial. -/
theorem hermitianDiscriminant_ne_zero (d : ℕ) : hermitianDiscriminant d ≠ 0 := by
  let A : CMatrix d := Matrix.diagonal (fun i : Fin d => ((i : ℕ) : ℂ))
  have hA : A.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp
  let q : HermitianCoords d := hermitianCoordsOfMatrix A
  have hq : matrixOfHermitianCoords q = A :=
    matrixOfHermitianCoords_hermitianCoordsOfMatrix A hA
  have hspec : Function.Injective (spectrumOfHermitian hA) :=
    injective_spectrum_of_roots_nodup hA (diagonal_roots_nodup d)
  intro hp
  have heval := aeval_hermitianDiscriminant q
  rw [hp, map_zero, hq] at heval
  have hzero : Polynomial.discr A.charpoly = 0 := heval.symm
  exact (discr_charpoly_eq_zero_iff_not_injective hA).mp hzero hspec

private theorem measure_zero_polynomial_eval (p : Polynomial ℝ) (hp : p ≠ 0) :
    volume {x : ℝ | Polynomial.eval x p = 0} = 0 := by
  have hset : {x : ℝ | Polynomial.eval x p = 0} = {x | x ∈ p.roots.toFinset} := by
    ext x
    simp [Polynomial.mem_roots hp]
  rw [hset]
  exact Set.Finite.measure_zero p.roots.toFinset.finite_toSet (volume : Measure ℝ)

private theorem measure_zero_mvPolynomial_option {ι : Type*} [Fintype ι]
    (ih : ∀ q : MvPolynomial ι ℝ, q ≠ 0 →
      volume {x : ι → ℝ | MvPolynomial.aeval x q = 0} = 0)
    (p : MvPolynomial (Option ι) ℝ) (hp : p ≠ 0) :
    volume {x : Option ι → ℝ | MvPolynomial.aeval x p = 0} = 0 := by
  let P := MvPolynomial.optionEquivLeft ℝ ι p
  obtain ⟨n, hn⟩ := MvPolynomial.nonempty_support_optionEquivLeft ℝ hp
  have hcoeff : P.coeff n ≠ 0 := by
    change ((MvPolynomial.optionEquivLeft ℝ ι p).coeff n) ≠ 0
    exact Polynomial.mem_support_iff.mp hn
  let bad : Set (ι → ℝ) := {x | Polynomial.map (MvPolynomial.eval x) P = 0}
  have hbad : volume bad = 0 := by
    have hsub : bad ⊆ {x : ι → ℝ | MvPolynomial.aeval x (P.coeff n) = 0} := by
      intro x hx
      have hmap : Polynomial.map (MvPolynomial.eval x) P = 0 := hx
      have hzero := congrArg (fun q : Polynomial ℝ => q.coeff n) hmap
      simpa using hzero
    exact measure_mono_null hsub (ih _ hcoeff)
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)
  let Z : Set (Option ι → ℝ) := {x | MvPolynomial.aeval x p = 0}
  let S : Set ((ι → ℝ) × ℝ) := e '' Z
  have hZmeas : MeasurableSet Z := by
    change MeasurableSet {x : Option ι → ℝ | MvPolynomial.eval x p = 0}
    exact (MvPolynomial.continuous_eval p).measurable (measurableSet_singleton 0)
  have hSmeas : MeasurableSet S := e.measurableEmbedding.measurableSet_image.2 hZmeas
  have hmpSymm : MeasurePreserving e.symm
      ((volume : Measure (ι → ℝ)).prod (volume : Measure ℝ)) volume := by
    refine ⟨e.symm.measurable, ?_⟩
    exact Measure.pi_map_piOptionEquivProd (fun _ : Option ι => (volume : Measure ℝ))
  have hmp : MeasurePreserving e volume
      ((volume : Measure (ι → ℝ)).prod (volume : Measure ℝ)) := hmpSymm.symm
  have hvol : volume Z = ((volume : Measure (ι → ℝ)).prod (volume : Measure ℝ)) S := by
    rw [← hmp.map_eq, Measure.map_apply e.measurable hSmeas]
    simp only [S, Set.preimage_image_eq _ e.injective]
  rw [hvol]
  rw [Measure.prod_apply hSmeas]
  have hsections : ∀ᵐ x : ι → ℝ,
      volume ((fun y => (x, y)) ⁻¹' S) = 0 := by
    filter_upwards [show ∀ᵐ x : ι → ℝ, x ∉ bad by
      simpa only [ae_iff, Classical.not_not, bad, Set.mem_ofPred_eq] using hbad] with x hx
    have hsection : (fun y => (x, y)) ⁻¹' S =
        {y' : ℝ | Polynomial.eval y' (Polynomial.map (MvPolynomial.eval x) P) = 0} := by
      ext y'
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have heSymm : e.symm (x, y') = fun i => i.elim y' x := by
        funext i
        cases i <;> rfl
      constructor
      · intro hy'
        obtain ⟨z, hz, hez⟩ := hy'
        have hz' : z = fun i => i.elim y' x := by
          have heq := congrArg e.symm hez
          have heq' : z = e.symm (x, y') := by simpa using heq
          exact heq'.trans heSymm
        subst z
        have heval : MvPolynomial.eval (fun i => i.elim y' x) p = 0 := hz
        rw [MvPolynomial.optionEquivLeft_elim_eval] at heval
        exact heval
      · intro hy'
        refine ⟨fun i => i.elim y' x, ?_, ?_⟩
        · change MvPolynomial.eval (fun i => i.elim y' x) p = 0
          rw [MvPolynomial.optionEquivLeft_elim_eval]
          exact hy'
        · rw [← heSymm, e.apply_symm_apply]
    rw [hsection]
    apply measure_zero_polynomial_eval
    exact hx
  simpa only [lintegral_zero] using lintegral_congr_ae hsections

/-- Every nonzero real multivariate polynomial has a Lebesgue-null zero set. -/
theorem measure_zero_of_nonzero_mvPolynomial {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    volume {x : ι → ℝ | MvPolynomial.aeval x p = 0} = 0 := by
  revert p hp
  refine Fintype.induction_empty_option
    (P := fun t => ∀ p : MvPolynomial t ℝ, p ≠ 0 →
      volume {x : t → ℝ | MvPolynomial.aeval x p = 0} = 0)
    (fun α β _ e ih => ?_) (fun p hp => ?_) (fun α _ ih => ?_) ι <;> clear! ι
  · let _ := Fintype.ofEquiv β e.symm
    intro p hp
    let q : MvPolynomial α ℝ := MvPolynomial.rename e.symm p
    have hq : q ≠ 0 := by
      exact (MvPolynomial.rename_injective e.symm e.symm.injective).ne hp
    let E := MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)
    have hE : MeasurePreserving E volume volume :=
      volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
    have hZmeas : MeasurableSet {x : β → ℝ | MvPolynomial.aeval x p = 0} := by
      change MeasurableSet {x : β → ℝ | MvPolynomial.eval x p = 0}
      exact (MvPolynomial.continuous_eval p).measurable (measurableSet_singleton 0)
    have hpre : E ⁻¹' {x : β → ℝ | MvPolynomial.aeval x p = 0} =
        {x : α → ℝ | MvPolynomial.aeval x q = 0} := by
      ext x
      change MvPolynomial.aeval (fun i => x (e.symm i)) p = 0 ↔ MvPolynomial.aeval x q = 0
      simp only [q, MvPolynomial.aeval_rename, Function.comp_def]
    calc
      volume {x : β → ℝ | MvPolynomial.aeval x p = 0} =
          volume (E ⁻¹' {x : β → ℝ | MvPolynomial.aeval x p = 0}) :=
        (hE.measure_preimage hZmeas.nullMeasurableSet).symm
      _ = 0 := by
        rw [hpre]
        exact ih q hq
  · have hset : {x : PEmpty → ℝ | MvPolynomial.aeval x p = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [MvPolynomial.eq_C_of_isEmpty p] at hx
      have hc : p.coeff 0 = 0 := by simpa using hx
      apply hp
      rw [MvPolynomial.eq_C_of_isEmpty p, hc]
      simp
    rw [hset]
    exact measure_empty
  · intro p hp
    exact measure_zero_mvPolynomial_option (fun q hq => ih q hq) p hp

private theorem repeatedSpectrum_eq_discriminant_zero (d : ℕ) :
    {q : HermitianCoords d | ¬ Function.Injective (spectrumOfCoords q)} =
      {q : HermitianCoords d | MvPolynomial.aeval (WithLp.ofLp q) (hermitianDiscriminant d) = 0} := by
  ext q
  change (¬ Function.Injective (spectrumOfHermitian (matrixOfHermitianCoords_isHermitian q))) ↔ _
  rw [← discr_charpoly_eq_zero_iff_not_injective (matrixOfHermitianCoords_isHermitian q),
    ← aeval_hermitianDiscriminant q, Complex.ofReal_eq_zero, Set.mem_ofPred_eq]

/-- The repeated-spectrum locus has Lebesgue measure zero in Hermitian coordinates. -/
theorem volume_repeatedSpectrum (d : ℕ) :
    volume {q : HermitianCoords d | ¬ Function.Injective (spectrumOfCoords q)} = 0 := by
  let R : Set (HermitianCoords d) := {q | ¬ Function.Injective (spectrumOfCoords q)}
  have hR : R = {q : HermitianCoords d |
      MvPolynomial.aeval (WithLp.ofLp q) (hermitianDiscriminant d) = 0} :=
    repeatedSpectrum_eq_discriminant_zero d
  have hcont : Continuous (fun q : HermitianCoords d =>
      MvPolynomial.eval (WithLp.ofLp q) (hermitianDiscriminant d)) :=
    (MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)
  have hRmeas : MeasurableSet R := by
    rw [hR]
    exact hcont.measurable (measurableSet_singleton 0)
  have hmp : MeasurePreserving (WithLp.toLp 2 :
      (HermitianIndex d → ℝ) → HermitianCoords d) := PiLp.volume_preserving_toLp _
  calc
    volume R = volume ((WithLp.toLp 2 : (HermitianIndex d → ℝ) → HermitianCoords d) ⁻¹' R) :=
      (hmp.measure_preimage hRmeas.nullMeasurableSet).symm
    _ = volume {x : HermitianIndex d → ℝ |
        MvPolynomial.aeval x (hermitianDiscriminant d) = 0} := by
      congr 1
      ext x
      rw [hR]
      change MvPolynomial.aeval (WithLp.ofLp (WithLp.toLp 2 x)) (hermitianDiscriminant d) = 0 ↔ _
      simp
    _ = 0 := measure_zero_of_nonzero_mvPolynomial _ (hermitianDiscriminant_ne_zero d)

theorem positiveHermitianVolume_repeatedSpectrum (d : ℕ) :
    positiveHermitianVolume d {q : PositiveHermitian d |
      ¬ Function.Injective (spectrumOfCoords q.1)} = 0 := by
  let R : Set (PositiveHermitian d) := {q | ¬ Function.Injective (spectrumOfCoords q.1)}
  have hvol : volume (Subtype.val '' R) = 0 := by
    have hsub : Subtype.val '' R ⊆ {q : HermitianCoords d |
        ¬ Function.Injective (spectrumOfCoords q)} := by
      rintro q ⟨q', hq', rfl⟩
      exact hq'
    exact measure_mono_null hsub (volume_repeatedSpectrum d)
  have hfrob : hermitianFrobeniusMeasure d (Subtype.val '' R) = 0 := by
    rw [hermitianFrobeniusMeasure, smul_apply, hvol, smul_zero]
  have hmem : MeasurableEmbedding (Subtype.val : PositiveHermitian d → HermitianCoords d) :=
    MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian d).measurableSet
  rw [positiveHermitianVolume, hmem.comap_apply]
  exact hfrob

private theorem wishartMatrixReferenceMeasure_repeatedSpectrum (n d : ℕ) :
    wishartMatrixReferenceMeasure n d {q : PositiveHermitian d |
      ¬ Function.Injective (spectrumOfCoords q.1)} = 0 := by
  rw [wishartMatrixReferenceMeasure]
  exact (withDensity_absolutelyContinuous _ _) (positiveHermitianVolume_repeatedSpectrum d)

/-- The Wishart matrix law gives zero mass to its non-injective spectrum locus. -/
theorem wishartMatrixMeasure_repeatedSpectrum {n d : ℕ} (hd : d ≤ n) :
    wishartMatrixMeasure n d {q : PositiveHermitian d |
      ¬ Function.Injective (spectrumOfCoords q.1)} = 0 := by
  cases d with
  | zero =>
      have hset : {q : PositiveHermitian 0 | ¬ Function.Injective (spectrumOfCoords q.1)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact hq (fun i j _ => Subsingleton.elim i j)
      rw [hset]
      exact measure_empty
  | succ D =>
      rw [wishartMatrixMeasure_eq_normalized (n := n) (D := D) hd]
      simp only [smul_apply, wishartMatrixReferenceMeasure_repeatedSpectrum, smul_eq_mul, mul_zero]

/-- A zero-ray base point with positive distinct simplex coordinates and positive trace. -/
def SpectralChartPoint {D : ℕ} (q : SpectralRayDomain D) : Prop :=
  rayY q ∈ simplexOpenChart D ∧ Function.Injective (simplexComplete (rayY q)) ∧ 0 < rayT q

/-- The spectral self-map derivative at the integration variable. -/
abbrev spectralRaySelfDeriv {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) := spectralRayDeriv V q

/-- The translated local spectral chart at a proof-carrying base point. -/
noncomputable def spectralRaySelfChartAt {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ : SpectralRayDomain D} (hq₀ : SpectralChartPoint q₀) :
    OpenPartialHomeomorph (SpectralRayDomain D) (SpectralRayDomain D) :=
  spectralRayChartAt V (rayY q₀) hq₀.2.1 hq₀.2.2

theorem det_spectralRaySelfDerivAtZero {D : ℕ}
    (V : MatrixUnitary (D + 1)) (y : Fin D → ℝ) {t : ℝ} (ht : 0 < t) :
    |(spectralRaySelfDeriv V (rayPointZero y t)).det| =
      t ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete y) := by
  rw [spectralRaySelfDeriv, spectralRayDeriv_eq_atZero, det_spectralRayDerivAtZero V y ht]

theorem lintegral_spectralRaySelfChartAt {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D}
    (hq₀ : SpectralChartPoint q₀) (g : SpectralRayDomain D → ℝ≥0∞) :
    ∫⁻ q in (spectralRaySelfChartAt V hq₀).target, g q ∂volume =
      ∫⁻ q in (spectralRaySelfChartAt V hq₀).source,
        ENNReal.ofReal |(spectralRaySelfDeriv V q).det| * g (spectralSelfMap V q) ∂volume := by
  exact lintegral_spectralRayChartAt V (rayY q₀) hq₀.2.1 hq₀.2.2 g

/-- Positive-definite Hermitian coordinates with an injective spectrum. -/
def simplePositiveSpectrum (d : ℕ) : Set (HermitianCoords d) :=
  {q | (matrixOfHermitianCoords q).PosDef ∧ Function.Injective (spectrumOfCoords q)}

/-- The successor-dimension identification of spectral-ray and Hermitian coordinates. -/
noncomputable def spectralDomainLinearIsometrySucc {d : ℕ} (hd : 0 < d) :
    SpectralRayDomain (d - 1) ≃ₗᵢ[ℝ] HermitianCoords d :=
  Nat.sub_add_cancel hd ▸ spectralDomainLinearIsometry (d - 1)

private theorem injective_eigenvalues_of_spectrum {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) (hinj : Function.Injective (spectrumOfHermitian hA)) :
    Function.Injective hA.eigenvalues := by
  have h0 : Function.Injective hA.eigenvalues₀ := by
    intro a b hab
    let e := (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv
    have heq : spectrumOfHermitian hA (e.symm a) = spectrumOfHermitian hA (e.symm b) := hab
    exact e.symm.injective (hinj heq)
  exact h0.comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.injective

private theorem spectralRayMatrix_rayPointZero_eq {D : ℕ} {A : CMatrix (D + 1)}
    (hA : A.IsHermitian) (y : Fin D → ℝ) {t : ℝ}
    (hsimplex : simplexComplete y = fun i => hA.eigenvalues i / t) :
    spectralRayMatrix hA.eigenvectorUnitary (rayPointZero y t) =
      (t : ℂ) • ((hA.eigenvectorUnitary : CMatrix (D + 1)) *
        Matrix.diagonal (fun i => (hA.eigenvalues i / t : ℂ)) *
          star (hA.eigenvectorUnitary : CMatrix (D + 1))) := by
  rw [spectralRayMatrix]
  have hy : rayY (rayPointZero y t) = y := by
    funext j
    exact rayPointZero_y y t j
  rw [hy, hsimplex]
  simp

private theorem spectralRayMatrix_eq_spectral_theorem {D : ℕ} {A : CMatrix (D + 1)}
    (hA : A.IsHermitian) (y : Fin D → ℝ) {t : ℝ} (ht : t ≠ 0)
    (hsimplex : simplexComplete y = fun i => hA.eigenvalues i / t) :
    spectralRayMatrix hA.eigenvectorUnitary (rayPointZero y t) = A := by
  rw [spectralRayMatrix_rayPointZero_eq hA y hsimplex]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  have hdiag : (t : ℂ) • Matrix.diagonal (fun i => (hA.eigenvalues i / t : ℂ)) =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, Function.comp_apply]
      change (t : ℂ) * ((hA.eigenvalues i : ℂ) / (t : ℂ)) = (hA.eigenvalues i : ℂ)
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht)
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiag]
  exact hA.spectral_theorem.symm

private theorem simplePositiveSpectrum_succ_subset {D : ℕ} :
    simplePositiveSpectrum (D + 1) ⊆
      ⋃ V : MatrixUnitary (D + 1),
        ⋃ q₀ : {q₀ : SpectralRayDomain D // SpectralChartPoint q₀},
          (spectralDomainLinearIsometry D) '' (spectralRaySelfChartAt V q₀.2).target := by
  intro q hq
  let A : CMatrix (D + 1) := matrixOfHermitianCoords q
  have hA : A.IsHermitian := matrixOfHermitianCoords_isHermitian q
  have hP : A.PosDef := hq.1
  have hw : Function.Injective hA.eigenvalues :=
    injective_eigenvalues_of_spectrum hA hq.2
  let t : ℝ := A.trace.re
  let y : Fin D → ℝ := fun j => hA.eigenvalues j.castSucc / t
  have hsum : t = ∑ i, hA.eigenvalues i := by
    change A.trace.re = _
    rw [hA.trace_eq_sum_eigenvalues]
    simp
  have ht : 0 < t := by
    rw [hsum]
    exact Finset.sum_pos (fun i _ => hP.eigenvalues_pos i) Finset.univ_nonempty
  have hnorm : ∑ i, hA.eigenvalues i / t = 1 := by
    rw [← Finset.sum_div, ← hsum, div_self ht.ne']
  have hsplit : (∑ j : Fin D, hA.eigenvalues j.castSucc / t) +
      hA.eigenvalues (Fin.last D) / t = 1 := by
    have h := Fin.sum_univ_castSucc (fun i : Fin (D + 1) => hA.eigenvalues i / t)
    rw [hnorm] at h
    exact h.symm
  have hsimplex : simplexComplete y = fun i => hA.eigenvalues i / t := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [simplexComplete_last, y]
      linarith
    · simp only [simplexComplete_castSucc, y]
  have hyOpen : y ∈ simplexOpenChart D := by
    constructor
    · intro j
      exact div_pos (hP.eigenvalues_pos j.castSucc) ht
    · simp only [y]
      have hlast := div_pos (hP.eigenvalues_pos (Fin.last D)) ht
      linarith
  have hyInjective : Function.Injective (simplexComplete y) := by
    rw [hsimplex]
    intro i j hij
    apply hw
    exact (div_left_inj₀ ht.ne').mp hij
  have hchart : SpectralChartPoint (rayPointZero y t) := by
    refine ⟨?_, ?_, ht⟩
    · exact hyOpen
    · exact hyInjective
  have hmatrix : spectralRayMatrix hA.eigenvectorUnitary (rayPointZero y t) = A :=
    spectralRayMatrix_eq_spectral_theorem hA y ht.ne' hsimplex
  have hmap : spectralRayMap hA.eigenvectorUnitary (rayPointZero y t) = q := by
    rw [spectralRayMap, hmatrix]
    exact hermitianCoordsOfMatrix_matrixOfHermitianCoords q
  have hself : spectralSelfMap hA.eigenvectorUnitary (rayPointZero y t) =
      (spectralDomainLinearIsometry D).symm q := by
    rw [spectralSelfMap_apply, hmap]
  have hbase : (spectralDomainLinearIsometry D).symm q ∈
      (spectralRaySelfChartAt hA.eigenvectorUnitary hchart).target := by
    rw [← hself]
    exact (hasStrictFDerivAt_spectralSelfMap_zero hA.eigenvectorUnitary y hyInjective ht).image_mem_toOpenPartialHomeomorph_target
  refine Set.mem_iUnion.mpr ⟨hA.eigenvectorUnitary, ?_⟩
  refine Set.mem_iUnion.mpr ⟨⟨rayPointZero y t, hchart⟩, ?_⟩
  exact ⟨(spectralDomainLinearIsometry D).symm q, hbase,
    (spectralDomainLinearIsometry D).apply_symm_apply q⟩

/-- Unitary-translated local charts cover only the positive-definite simple-spectrum locus. -/
theorem simplePositiveSpectrum_subset_iUnion_targets {d : ℕ} (hd : 0 < d) :
    simplePositiveSpectrum d ⊆
      ⋃ V : MatrixUnitary d, ⋃ q₀ : {q₀ : SpectralRayDomain (d - 1) // SpectralChartPoint q₀},
        (spectralDomainLinearIsometrySucc hd) ''
          (spectralRaySelfChartAt (Nat.sub_add_cancel hd ▸ V) q₀.2).target := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  simpa [spectralDomainLinearIsometrySucc] using
    (simplePositiveSpectrum_succ_subset (D := D))

private theorem charpoly_unitary_conj {d : ℕ} (U : MatrixUnitary d) (A : CMatrix d) :
    ((U : CMatrix d) * A * star (U : CMatrix d)).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem spectralRayMatrix_charpoly {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    (spectralRayMatrix V q).charpoly = ∏ i,
      (Polynomial.X - Polynomial.C ((rayT q * simplexComplete (rayY q) i : ℝ) : ℂ)) := by
  have heq : spectralRayMatrix V q = (rayT q : ℂ) •
      ((V : CMatrix (D + 1)) * ((spectralRayUnitary q : CMatrix (D + 1)) *
        Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
          star (spectralRayUnitary q : CMatrix (D + 1))) * star (V : CMatrix (D + 1))) := by
    rw [spectralRayMatrix, exp_neg_skewOffDiagonal]
    simp only [← spectralRayUnitary_coe, Matrix.mul_assoc]
  rw [heq, ← Matrix.smul_mul, ← Matrix.mul_smul, charpoly_unitary_conj]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, charpoly_unitary_conj]
  rw [← Matrix.diagonal_smul, Matrix.charpoly_diagonal]
  simp

private theorem spectralRayMatrix_roots {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    (spectralRayMatrix V q).charpoly.roots = Multiset.map
      (fun i => ((rayT q * simplexComplete (rayY q) i : ℝ) : ℂ)) Finset.univ.val := by
  rw [spectralRayMatrix_charpoly, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  · simp only [Finset.prod_ne_zero_iff]
    intro a _
    simpa only [← map_mul] using Polynomial.X_sub_C_ne_zero
      (((rayT q * simplexComplete (rayY q) a : ℝ) : ℂ))

private theorem spectrumOfHermitian_eq_comp_cast_of_antitone {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) {w : Fin (Fintype.card (Fin d)) → ℝ}
    (hroots : A.charpoly.roots = Multiset.map (fun i => (w i : ℂ)) Finset.univ.val)
    (hanti : Antitone w) :
    spectrumOfHermitian hA = fun i => w (Fin.cast (Fintype.card_fin d).symm i) := by
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  have heig : hA.eigenvalues₀ = w := by
    apply List.ofFn_injective
    rw [← hsort, hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  funext i
  exact congrFun heig (Fin.cast (Fintype.card_fin d).symm i)

private theorem spectrumOfHermitian_eq_comp_cast_of_perm_antitone {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) {w : Fin (Fintype.card (Fin d)) → ℝ}
    (hroots : A.charpoly.roots = Multiset.map (fun i => (w i : ℂ)) Finset.univ.val)
    (σ : Equiv.Perm (Fin (Fintype.card (Fin d)))) (hanti : Antitone (w ∘ σ)) :
    spectrumOfHermitian hA = fun i => w (σ (Fin.cast (Fintype.card_fin d).symm i)) := by
  apply spectrumOfHermitian_eq_comp_cast_of_antitone hA (w := w ∘ σ) _ hanti
  rw [hroots]
  let e := σ.symm
  have he : Multiset.map e (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).val =
      (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).val :=
    Multiset.map_univ_val_equiv e
  calc
    _ = Multiset.map (fun i => (w (σ i) : ℂ))
        (Multiset.map e (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).val) := by
      rw [Multiset.map_map]
      simp only [Function.comp_def, e, Equiv.apply_symm_apply]
    _ = _ := by
      rw [he]
      simp only [Function.comp_def]

private def rayCanonicalValues {D : ℕ} (q : SpectralRayDomain D) :
    Fin (Fintype.card (Fin (D + 1))) → ℝ :=
  fun j => rayT q * simplexComplete (rayY q) (Fin.cast (Fintype.card_fin (D + 1)) j)

private theorem rayCanonicalValues_roots {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    (spectralRayMatrix V q).charpoly.roots =
      Multiset.map (fun j => (rayCanonicalValues q j : ℂ)) Finset.univ.val := by
  rw [spectralRayMatrix_roots]
  let e := (Fin.castOrderIso (Fintype.card_fin (D + 1))).symm.toEquiv
  have he : Multiset.map e (Finset.univ : Finset (Fin (D + 1))).val =
      (Finset.univ : Finset (Fin (Fintype.card (Fin (D + 1))))).val :=
    Multiset.map_univ_val_equiv e
  have hce : (fun i => rayCanonicalValues q (e i)) =
      (fun i => rayT q * simplexComplete (rayY q) i) := by
    funext i
    exact congrArg (fun j => rayT q * simplexComplete (rayY q) j)
      (e.symm_apply_apply i)
  have hceC : (fun i => ((rayT q * simplexComplete (rayY q) i : ℝ) : ℂ)) =
      (fun i => (rayCanonicalValues q (e i) : ℂ)) := by
    exact congrArg (fun f : Fin (D + 1) → ℝ => fun i => (f i : ℂ)) hce.symm
  calc
    _ = Multiset.map (fun j => (rayCanonicalValues q j : ℂ))
        (Multiset.map e (Finset.univ : Finset (Fin (D + 1))).val) := by
      rw [hceC]
      exact (Multiset.map_map (fun j => (rayCanonicalValues q j : ℂ)) e
        (Finset.univ : Finset (Fin (D + 1))).val).symm
    _ = _ := congrArg (fun s : Multiset (Fin (Fintype.card (Fin (D + 1)))) =>
      Multiset.map (fun j => (rayCanonicalValues q j : ℂ)) s) he

private def rayOrderedSet {D : ℕ} (q₀ : SpectralRayDomain D) : Set (SpectralRayDomain D) :=
  {q | StrictAnti (rayCanonicalValues q ∘ Tuple.sortDesc (rayCanonicalValues q₀))}

private def rayPositiveSet {D : ℕ} : Set (SpectralRayDomain D) :=
  {q | (∀ i, 0 < simplexComplete (rayY q) i) ∧ 0 < rayT q}

private def rayOrderedPositiveSet {D : ℕ} (q₀ : SpectralRayDomain D) : Set (SpectralRayDomain D) :=
  rayOrderedSet q₀ ∩ rayPositiveSet

private theorem rayOrderedSet_self {D : ℕ} {q₀ : SpectralRayDomain D}
    (hq₀ : SpectralChartPoint q₀) : q₀ ∈ rayOrderedSet q₀ := by
  change StrictAnti (rayCanonicalValues q₀ ∘ Tuple.sortDesc (rayCanonicalValues q₀))
  apply Antitone.strictAnti_of_injective (Tuple.antitone_sortDesc _)
  have hraw : Function.Injective (rayCanonicalValues q₀) := by
    intro i j hij
    apply (Fin.castOrderIso (Fintype.card_fin (D + 1))).injective
    apply hq₀.2.1
    exact mul_left_cancel₀ hq₀.2.2.ne' hij
  exact hraw.comp (Tuple.sortDesc (rayCanonicalValues q₀)).injective

private theorem continuous_rayY (D : ℕ) : Continuous (rayY (D := D)) := by
  apply continuous_pi
  intro j
  exact PiLp.continuous_apply 2 _ (Sum.inr (some j))

private theorem continuous_rayT (D : ℕ) : Continuous (rayT (D := D)) :=
  PiLp.continuous_apply 2 _ (Sum.inr none)

private theorem continuous_simplexComplete (D : ℕ) : Continuous (simplexComplete (D := D)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [simplexComplete_last]
    fun_prop
  · simp only [simplexComplete_castSucc]
    fun_prop

private theorem continuous_rayCanonicalValues (D : ℕ) : Continuous (rayCanonicalValues (D := D)) := by
  apply continuous_pi
  intro j
  exact (continuous_rayT D).mul
    ((continuous_apply (Fin.cast (Fintype.card_fin (D + 1)) j)).comp
      ((continuous_simplexComplete D).comp (continuous_rayY D)))

private theorem isOpen_rayOrderedSet {D : ℕ} (q₀ : SpectralRayDomain D) :
    IsOpen (rayOrderedSet q₀) := by
  let σ := Tuple.sortDesc (rayCanonicalValues q₀)
  have hset : rayOrderedSet q₀ = ⋂ i : Fin (Fintype.card (Fin (D + 1))),
      ⋂ j : Fin (Fintype.card (Fin (D + 1))),
        {q | i < j → rayCanonicalValues q (σ j) < rayCanonicalValues q (σ i)} := by
    ext q
    simp only [rayOrderedSet, Set.mem_iInter, Set.mem_ofPred_eq, σ]
    exact Iff.rfl
  rw [hset]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i < j
  · have hopen : IsOpen {q : SpectralRayDomain D |
        rayCanonicalValues q (σ j) < rayCanonicalValues q (σ i)} := isOpen_lt
      ((continuous_apply (σ j)).comp (continuous_rayCanonicalValues D))
      ((continuous_apply (σ i)).comp (continuous_rayCanonicalValues D))
    simpa [hij] using hopen
  · simp [hij]

private theorem continuousOn_spectrum_image_orderedChart {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D} (hq₀ : SpectralChartPoint q₀) :
    ContinuousOn (fun Q : HermitianCoords (D + 1) => spectrumOfCoords Q)
      ((spectralDomainLinearIsometry D) ''
        ((spectralRaySelfChartAt V hq₀) '' ((spectralRaySelfChartAt V hq₀).source ∩ rayOrderedPositiveSet q₀))) := by
  let E := spectralDomainLinearIsometry D
  let C := spectralRaySelfChartAt V hq₀
  let σ := Tuple.sortDesc (rayCanonicalValues q₀)
  let S := C '' (C.source ∩ rayOrderedPositiveSet q₀)
  have hmaps : MapsTo (fun Q => E.symm Q) (E '' S) S := by
    rintro Q ⟨q, hq, rfl⟩
    simpa only [E.symm_apply_apply] using hq
  have hSt : S ⊆ C.target := by
    exact (Set.image_mono Set.inter_subset_left).trans C.image_source_subset
  have hchart : ContinuousOn (fun q => C.symm q) S :=
    C.continuousOn_symm.mono hSt
  have hinverse : ContinuousOn (fun Q => C.symm (E.symm Q)) (E '' S) :=
    hchart.comp (E.symm.continuous.continuousOn) hmaps
  apply continuousOn_pi.mpr
  intro i
  let j := Fin.cast (Fintype.card_fin (D + 1)).symm i
  have hraw : Continuous (fun q => rayCanonicalValues q (σ j)) :=
    (continuous_apply (σ j)).comp (continuous_rayCanonicalValues D)
  apply ContinuousOn.congr (hraw.comp_continuousOn hinverse)
  rintro Q ⟨q, hq, rfl⟩
  have hqmap : spectralSelfMap V (C.symm q) = q := C.right_inv (hSt hq)
  have hqordered : StrictAnti (rayCanonicalValues (C.symm q) ∘ σ) := by
    rcases hq with ⟨x, hx, rfl⟩
    rw [C.left_inv hx.1]
    exact hx.2.1
  have hmap : spectralRayMap V (C.symm q) = E q := by
    calc
      spectralRayMap V (C.symm q) = E (spectralSelfMap V (C.symm q)) :=
        (E.apply_symm_apply _).symm
      _ = E q := by rw [hqmap]
  have hmatrix : matrixOfHermitianCoords (E q) = spectralRayMatrix V (C.symm q) := by
    rw [← hmap, spectralRayMap, matrixOfHermitianCoords_hermitianCoordsOfMatrix _
      (spectralRayMatrix_isHermitian V (C.symm q))]
  change spectrumOfHermitian (matrixOfHermitianCoords_isHermitian (E q)) i = _
  simp only [hmatrix]
  simpa only [Function.comp_apply, E.symm_apply_apply] using
    congrFun (spectrumOfHermitian_eq_comp_cast_of_perm_antitone
      (spectralRayMatrix_isHermitian V (C.symm q))
      (rayCanonicalValues_roots V (C.symm q)) σ hqordered.antitone) i

private theorem isOpen_rayPositiveSet (D : ℕ) : IsOpen (rayPositiveSet (D := D)) := by
  change IsOpen ({q : SpectralRayDomain D | ∀ i, 0 < simplexComplete (rayY q) i} ∩
    {q : SpectralRayDomain D | 0 < rayT q})
  apply IsOpen.inter
  · rw [show {q : SpectralRayDomain D | ∀ i, 0 < simplexComplete (rayY q) i} =
        ⋂ i : Fin (D + 1), {q : SpectralRayDomain D | 0 < simplexComplete (rayY q) i} from by
      ext q
      simp]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const
      ((continuous_apply i).comp ((continuous_simplexComplete D).comp (continuous_rayY D)))
  · exact isOpen_lt continuous_const (continuous_rayT D)

private theorem rayOrderedPositiveSet_self {D : ℕ} {q₀ : SpectralRayDomain D}
    (hq₀ : SpectralChartPoint q₀) : q₀ ∈ rayOrderedPositiveSet q₀ := by
  refine ⟨rayOrderedSet_self hq₀, ?_, hq₀.2.2⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [simplexComplete_last]
    exact sub_pos.mpr hq₀.1.2
  · simp only [simplexComplete_castSucc]
    exact hq₀.1.1 j

private theorem spectrumOfHermitian_eq_of_eq {d : ℕ} {A B : CMatrix d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    spectrumOfHermitian hA = spectrumOfHermitian hB := by
  cases h
  rfl

private theorem isOpen_orderedPositiveChart_image {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D} (hq₀ : SpectralChartPoint q₀) :
    IsOpen ((spectralRaySelfChartAt V hq₀) ''
      ((spectralRaySelfChartAt V hq₀).source ∩ rayOrderedPositiveSet q₀)) := by
  let C := spectralRaySelfChartAt V hq₀
  let T : Set C.source := {x | x.1 ∈ rayOrderedPositiveSet q₀}
  have hTopen : IsOpen T := by
    change IsOpen ({x : C.source | x.1 ∈ rayOrderedSet q₀} ∩
      {x : C.source | x.1 ∈ rayPositiveSet})
    apply IsOpen.inter
    · exact isOpen_rayOrderedSet q₀ |>.preimage continuous_subtype_val
    · exact isOpen_rayPositiveSet D |>.preimage continuous_subtype_val
  have heq : C '' (C.source ∩ rayOrderedPositiveSet q₀) =
      (C.source.domRestrict C) '' T := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · rintro ⟨⟨x, hxS⟩, hxT, rfl⟩
      exact ⟨x, ⟨hxS, hxT⟩, rfl⟩
  rw [heq]
  exact C.isOpenEmbedding_restrict.isOpenMap _ hTopen

private theorem isOpen_orderedPositiveChart {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D} (hq₀ : SpectralChartPoint q₀) :
    IsOpen ((spectralDomainLinearIsometry D) ''
      ((spectralRaySelfChartAt V hq₀) ''
        ((spectralRaySelfChartAt V hq₀).source ∩ rayOrderedPositiveSet q₀))) := by
  exact (spectralDomainLinearIsometry D).toHomeomorph.isOpenMap _
    (isOpen_orderedPositiveChart_image V hq₀)

private theorem orderedPositiveChart_mem_simple {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D} (hq₀ : SpectralChartPoint q₀) :
    (spectralDomainLinearIsometry D) ''
      ((spectralRaySelfChartAt V hq₀) ''
        ((spectralRaySelfChartAt V hq₀).source ∩ rayOrderedPositiveSet q₀)) ⊆
      simplePositiveSpectrum (D + 1) := by
  let E := spectralDomainLinearIsometry D
  let C := spectralRaySelfChartAt V hq₀
  let σ := Tuple.sortDesc (rayCanonicalValues q₀)
  rintro Q ⟨q, hq, rfl⟩
  have hSt : C '' (C.source ∩ rayOrderedPositiveSet q₀) ⊆ C.target := by
    exact (Set.image_mono Set.inter_subset_left).trans C.image_source_subset
  have hmap : spectralRayMap V (C.symm q) = E q := by
    have hqmap : spectralSelfMap V (C.symm q) = q := C.right_inv (hSt hq)
    calc
      spectralRayMap V (C.symm q) = E (spectralSelfMap V (C.symm q)) :=
        (E.apply_symm_apply _).symm
      _ = E q := by rw [hqmap]
  have hmatrix : matrixOfHermitianCoords (E q) = spectralRayMatrix V (C.symm q) := by
    rw [← hmap, spectralRayMap, matrixOfHermitianCoords_hermitianCoordsOfMatrix _
      (spectralRayMatrix_isHermitian V (C.symm q))]
  have hqordered : StrictAnti (rayCanonicalValues (C.symm q) ∘ σ) := by
    rcases hq with ⟨x, hx, rfl⟩
    rw [C.left_inv hx.1]
    exact hx.2.1
  have hpos : C.symm q ∈ rayPositiveSet := by
    rcases hq with ⟨x, hx, rfl⟩
    rw [C.left_inv hx.1]
    exact hx.2.2
  have hspec := spectrumOfHermitian_eq_comp_cast_of_perm_antitone
    (spectralRayMatrix_isHermitian V (C.symm q))
    (rayCanonicalValues_roots V (C.symm q)) σ hqordered.antitone
  have hposdef : (spectralRayMatrix V (C.symm q)).PosDef :=
    spectralRayMap_posDef V (C.symm q) hpos.1 hpos.2
  have hinj : Function.Injective (spectrumOfHermitian (spectralRayMatrix_isHermitian V (C.symm q))) := by
    rw [hspec]
    exact hqordered.injective.comp (Fin.castOrderIso (Fintype.card_fin (D + 1)).symm).injective
  refine ⟨hmatrix.symm ▸ hposdef, ?_⟩
  change Function.Injective (spectrumOfHermitian (matrixOfHermitianCoords_isHermitian (E q)))
  exact (spectrumOfHermitian_eq_of_eq (matrixOfHermitianCoords_isHermitian (E q))
    (spectralRayMatrix_isHermitian V (C.symm q)) hmatrix).symm ▸ hinj

private theorem continuous_hermitianCoordsOfMatrix {d : ℕ} :
    Continuous (hermitianCoordsOfMatrix (d := d)) := by
  unfold hermitianCoordsOfMatrix
  apply (WithLp.linearEquiv 2 ℝ (HermitianIndex d → ℝ)).symm.continuous_of_finiteDimensional.comp
  apply continuous_pi
  intro q
  rcases q with i | ⟨ij, b⟩
  · exact Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))
  · fin_cases b
    · exact Complex.continuous_re.comp
        ((continuous_apply ij.1.2).comp (continuous_apply ij.1.1))
    · exact Complex.continuous_im.comp
        ((continuous_apply ij.1.2).comp (continuous_apply ij.1.1))

private def orderedPositiveTarget {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ : SpectralRayDomain D} (hq₀ : SpectralChartPoint q₀) : Set (HermitianCoords (D + 1)) :=
  (spectralDomainLinearIsometry D) ''
    ((spectralRaySelfChartAt V hq₀) ''
      ((spectralRaySelfChartAt V hq₀).source ∩ rayOrderedPositiveSet q₀))

private theorem simplePositiveSpectrum_subset_iUnion_orderedPositiveTargets {D : ℕ} :
    simplePositiveSpectrum (D + 1) ⊆
      ⋃ idx : Σ _V : MatrixUnitary (D + 1), {q₀ : SpectralRayDomain D // SpectralChartPoint q₀},
        orderedPositiveTarget idx.1 idx.2.2 := by
  intro q hq
  let A : CMatrix (D + 1) := matrixOfHermitianCoords q
  have hA : A.IsHermitian := matrixOfHermitianCoords_isHermitian q
  have hP : A.PosDef := hq.1
  have hw : Function.Injective hA.eigenvalues :=
    injective_eigenvalues_of_spectrum hA hq.2
  let t : ℝ := A.trace.re
  let y : Fin D → ℝ := fun j => hA.eigenvalues j.castSucc / t
  have hsum : t = ∑ i, hA.eigenvalues i := by
    change A.trace.re = _
    rw [hA.trace_eq_sum_eigenvalues]
    simp
  have ht : 0 < t := by
    rw [hsum]
    exact Finset.sum_pos (fun i _ => hP.eigenvalues_pos i) Finset.univ_nonempty
  have hnorm : ∑ i, hA.eigenvalues i / t = 1 := by
    rw [← Finset.sum_div, ← hsum, div_self ht.ne']
  have hsplit : (∑ j : Fin D, hA.eigenvalues j.castSucc / t) +
      hA.eigenvalues (Fin.last D) / t = 1 := by
    have h := Fin.sum_univ_castSucc (fun i : Fin (D + 1) => hA.eigenvalues i / t)
    rw [hnorm] at h
    exact h.symm
  have hsimplex : simplexComplete y = fun i => hA.eigenvalues i / t := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [simplexComplete_last, y]
      linarith
    · simp only [simplexComplete_castSucc, y]
  have hyOpen : y ∈ simplexOpenChart D := by
    constructor
    · intro j
      exact div_pos (hP.eigenvalues_pos j.castSucc) ht
    · simp only [y]
      have hlast := div_pos (hP.eigenvalues_pos (Fin.last D)) ht
      linarith
  have hyInjective : Function.Injective (simplexComplete y) := by
    rw [hsimplex]
    intro i j hij
    apply hw
    exact (div_left_inj₀ ht.ne').mp hij
  have hchart : SpectralChartPoint (rayPointZero y t) := by
    refine ⟨?_, ?_, ht⟩
    · exact hyOpen
    · exact hyInjective
  have hmatrix : spectralRayMatrix hA.eigenvectorUnitary (rayPointZero y t) = A :=
    spectralRayMatrix_eq_spectral_theorem hA y ht.ne' hsimplex
  have hmap : spectralRayMap hA.eigenvectorUnitary (rayPointZero y t) = q := by
    rw [spectralRayMap, hmatrix]
    exact hermitianCoordsOfMatrix_matrixOfHermitianCoords q
  have hself : spectralSelfMap hA.eigenvectorUnitary (rayPointZero y t) =
      (spectralDomainLinearIsometry D).symm q := by
    rw [spectralSelfMap_apply, hmap]
  have hsource : rayPointZero y t ∈
      (spectralRaySelfChartAt hA.eigenvectorUnitary hchart).source := by
    exact (hasStrictFDerivAt_spectralSelfMap_zero hA.eigenvectorUnitary y hyInjective ht).mem_toOpenPartialHomeomorph_source
  refine Set.mem_iUnion.mpr ⟨⟨hA.eigenvectorUnitary, rayPointZero y t, hchart⟩, ?_⟩
  refine ⟨(spectralDomainLinearIsometry D).symm q, ?_, (spectralDomainLinearIsometry D).apply_symm_apply q⟩
  refine ⟨rayPointZero y t, ⟨hsource, rayOrderedPositiveSet_self hchart⟩, hself⟩

private def densitySimpleSet (d : ℕ) : Set (DensityState d) :=
  {ρ | hermitianCoordsOfMatrix ρ.1 ∈ simplePositiveSpectrum d}

private def repeatedDensitySet (d : ℕ) : Set (DensityState d) :=
  {ρ | ¬ Function.Injective (spectrumOfCoords (hermitianCoordsOfMatrix ρ.1))}

private def positiveDensitySet (d : ℕ) : Set (DensityState d) :=
  {ρ | (matrixOfHermitianCoords (hermitianCoordsOfMatrix ρ.1)).PosDef}

private theorem measurableSet_repeatedSpectrum (d : ℕ) :
    MeasurableSet {q : HermitianCoords d | ¬ Function.Injective (spectrumOfCoords q)} := by
  have hset : {q : HermitianCoords d | ¬ Function.Injective (spectrumOfCoords q)} =
      {q : HermitianCoords d | MvPolynomial.aeval (WithLp.ofLp q) (hermitianDiscriminant d) = 0} := by
    ext q
    change (¬ Function.Injective (spectrumOfHermitian (matrixOfHermitianCoords_isHermitian q))) ↔ _
    rw [← discr_charpoly_eq_zero_iff_not_injective (matrixOfHermitianCoords_isHermitian q),
      ← aeval_hermitianDiscriminant q, Complex.ofReal_eq_zero, Set.mem_ofPred_eq]
  rw [hset]
  exact ((MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)).measurable
    (measurableSet_singleton 0)

private theorem measurableSet_repeatedDensitySet (d : ℕ) :
    MeasurableSet (repeatedDensitySet d) :=
  (measurableSet_repeatedSpectrum d).preimage
    (measurable_hermitianCoordsOfMatrix.comp measurable_subtype_coe)

private theorem measurableSet_positiveDensitySet (d : ℕ) :
    MeasurableSet (positiveDensitySet d) :=
  (isOpen_positiveHermitian d).measurableSet.preimage
    (measurable_hermitianCoordsOfMatrix.comp measurable_subtype_coe)

private theorem measurableSet_densitySimpleSet (d : ℕ) :
    MeasurableSet (densitySimpleSet d) := by
  have hset : densitySimpleSet d = positiveDensitySet d ∩ (repeatedDensitySet d)ᶜ := by
    ext ρ
    simp only [densitySimpleSet, positiveDensitySet, repeatedDensitySet,
      simplePositiveSpectrum, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    classical tauto
  rw [hset]
  exact (measurableSet_positiveDensitySet d).inter (measurableSet_repeatedDensitySet d).compl

private theorem exists_countable_orderedPositiveTargets {D : ℕ} :
    ∃ r : Set (Σ _V : MatrixUnitary (D + 1),
      {q₀ : SpectralRayDomain D // SpectralChartPoint q₀}), r.Countable ∧
      simplePositiveSpectrum (D + 1) ⊆
        ⋃ idx ∈ r, orderedPositiveTarget idx.1 idx.2.2 := by
  apply (HereditarilyLindelofSpace.isLindelof (simplePositiveSpectrum (D + 1))).elim_countable_subcover
  · intro idx
    exact isOpen_orderedPositiveChart idx.1 idx.2.2
  · exact simplePositiveSpectrum_subset_iUnion_orderedPositiveTargets

private theorem aemeasurable_densitySpectrum_simple {n D : ℕ} (_hn : D + 1 ≤ n) :
    AEMeasurable (densitySpectrum (d := D + 1))
      ((normalizedGaussianGramMeasure n D).restrict (densitySimpleSet (D + 1))) := by
  let U := fun idx : Σ _V : MatrixUnitary (D + 1),
      {q₀ : SpectralRayDomain D // SpectralChartPoint q₀} =>
    (fun ρ : DensityState (D + 1) => hermitianCoordsOfMatrix ρ.1) ⁻¹'
      orderedPositiveTarget idx.1 idx.2.2
  have hUopen : ∀ idx, IsOpen (U idx) := by
    intro idx
    exact (isOpen_orderedPositiveChart idx.1 idx.2.2).preimage
      (continuous_hermitianCoordsOfMatrix.comp continuous_subtype_val)
  obtain ⟨r, hrcount, hrcoverCoords⟩ := exists_countable_orderedPositiveTargets (D := D)
  let _ : Countable r := hrcount.to_subtype
  have hrcover : densitySimpleSet (D + 1) ⊆ ⋃ idx ∈ r, U idx := by
    intro ρ hρ
    obtain ⟨idx, hmem⟩ := Set.mem_iUnion.mp (hrcoverCoords hρ)
    obtain ⟨hidxr, hmem'⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_biUnion hidxr hmem'
  have hlocal : ∀ idx, AEMeasurable (densitySpectrum (d := D + 1))
      ((normalizedGaussianGramMeasure n D).restrict (U idx)) := by
    intro idx
    refine AEMeasurable.subtype_mk
      (f := fun ρ : DensityState (D + 1) => (densitySpectrum ρ).1)
      (s := {p : Fin (D + 1) → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
      (hfs := fun ρ => (densitySpectrum ρ).2) ?_
    apply ContinuousOn.aemeasurable _ (hUopen idx).measurableSet
    have hmaps : MapsTo (fun ρ : DensityState (D + 1) => hermitianCoordsOfMatrix ρ.1)
        (U idx) (orderedPositiveTarget idx.1 idx.2.2) := by
      intro ρ hρ
      exact hρ
    have hcont := (continuousOn_spectrum_image_orderedChart idx.1 idx.2.2).comp
      (continuous_hermitianCoordsOfMatrix.comp continuous_subtype_val).continuousOn hmaps
    refine ContinuousOn.congr (g := fun ρ => (densitySpectrum ρ).1) hcont ?_
    rintro ⟨A, hA⟩ _
    change spectrumOfHermitian hA.1.isHermitian =
      spectrumOfHermitian (matrixOfHermitianCoords_isHermitian (hermitianCoordsOfMatrix A))
    exact spectrumOfHermitian_eq_of_eq _ _
      (matrixOfHermitianCoords_hermitianCoordsOfMatrix A hA.1.isHermitian).symm
  have hUnion := (aemeasurable_iUnion_iff.mpr fun i : r => hlocal i.1)
  apply hUnion.mono_measure
  rw [Set.iUnion_subtype]
  exact Measure.restrict_mono hrcover le_rfl

private theorem posDef_normalizeTraceMatrix {D : ℕ} (q : PositiveHermitian (D + 1)) :
    (normalizeTraceMatrix q).PosDef := by
  exact q.2.smul (Complex.zero_lt_real.mpr (positiveTraceInv_pos q))

private theorem normalizedGaussianGramMeasure_not_posDef {n D : ℕ} (hn : D + 1 ≤ n) :
    normalizedGaussianGramMeasure n D (positiveDensitySet (D + 1))ᶜ = 0 := by
  rw [← wishartMatrixMeasure_map_normalizeTrace hn,
    Measure.map_apply measurable_normalizeTracePositive (measurableSet_positiveDensitySet (D + 1)).compl]
  have hpre : normalizeTracePositive ⁻¹' (positiveDensitySet (D + 1))ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hmem : normalizeTracePositive q ∈ positiveDensitySet (D + 1) := by
      change (matrixOfHermitianCoords (hermitianCoordsOfMatrix (normalizeTraceMatrix q))).PosDef
      rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (posDef_normalizeTraceMatrix q).1]
      exact posDef_normalizeTraceMatrix q
    exact hq hmem
  rw [hpre]
  exact measure_empty

private theorem spectrumOfCoords_hermitianCoordsOfMatrix {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) :
    spectrumOfCoords (hermitianCoordsOfMatrix A) = spectrumOfHermitian hA := by
  unfold spectrumOfCoords
  exact spectrumOfHermitian_eq_of_eq _ hA
    (matrixOfHermitianCoords_hermitianCoordsOfMatrix A hA)

private theorem normalizeTracePositive_preimage_repeatedDensitySet {D : ℕ} :
    normalizeTracePositive ⁻¹' repeatedDensitySet (D + 1) =
      {q : PositiveHermitian (D + 1) | ¬ Function.Injective (spectrumOfCoords q.1)} := by
  ext q
  let hAc : ((positiveTraceInv q : ℂ) • matrixOfHermitianCoords q.1).IsHermitian :=
    (normalizeTracePositive q).2.1.isHermitian
  have hspec : (fun i => spectrumOfHermitian hAc i) =
      (fun i => positiveTraceInv q * spectrumOfHermitian q.2.1 i) :=
    congrArg Subtype.val (densitySpectrum_normalizeTrace q)
  have hiff : Function.Injective (spectrumOfHermitian hAc) ↔
      Function.Injective (spectrumOfHermitian q.2.1) := by
    constructor
    · intro h i j hij
      apply h
      have hi := congrFun hspec i
      have hj := congrFun hspec j
      rw [hi, hj]
      exact congrArg (fun x => positiveTraceInv q * x) hij
    · intro h i j hij
      apply h
      have hi := congrFun hspec i
      have hj := congrFun hspec j
      apply mul_left_cancel₀ (positiveTraceInv_pos q).ne'
      rw [← hi, ← hj]
      exact hij
  change (¬ Function.Injective (spectrumOfCoords
    (hermitianCoordsOfMatrix (normalizeTraceMatrix q)))) ↔
      (¬ Function.Injective (spectrumOfCoords q.1))
  rw [spectrumOfCoords_hermitianCoordsOfMatrix
    (A := normalizeTraceMatrix q) (normalizeTracePositive q).2.1.isHermitian]
  exact not_congr hiff

private theorem normalizedGaussianGramMeasure_repeatedSpectrum {n D : ℕ} (hn : D + 1 ≤ n) :
    normalizedGaussianGramMeasure n D (repeatedDensitySet (D + 1)) = 0 := by
  rw [← wishartMatrixMeasure_map_normalizeTrace hn,
    Measure.map_apply measurable_normalizeTracePositive (measurableSet_repeatedDensitySet (D + 1))]
  have hpre := normalizeTracePositive_preimage_repeatedDensitySet (D := D)
  simpa only [hpre] using wishartMatrixMeasure_repeatedSpectrum hn

private theorem normalizedGaussianGramMeasure_posDef_ae {n D : ℕ} (hn : D + 1 ≤ n) :
    ∀ᵐ ρ ∂normalizedGaussianGramMeasure n D, ρ ∈ positiveDensitySet (D + 1) := by
  rw [ae_iff]
  have hset : {ρ : DensityState (D + 1) | ρ ∉ positiveDensitySet (D + 1)} =
      (positiveDensitySet (D + 1))ᶜ := by
    ext ρ
    rfl
  rw [hset]
  exact normalizedGaussianGramMeasure_not_posDef hn

private theorem normalizedGaussianGramMeasure_not_repeated_ae {n D : ℕ} (hn : D + 1 ≤ n) :
    ∀ᵐ ρ ∂normalizedGaussianGramMeasure n D, ρ ∉ repeatedDensitySet (D + 1) := by
  rw [ae_iff]
  have hset : {ρ : DensityState (D + 1) | ¬ ρ ∉ repeatedDensitySet (D + 1)} =
      repeatedDensitySet (D + 1) := by
    ext ρ
    simp
  rw [hset]
  exact normalizedGaussianGramMeasure_repeatedSpectrum hn

/-- The canonical spectrum is almost-everywhere measurable for normalized Gaussian Gram matrices. -/
theorem aemeasurable_densitySpectrum {n D : ℕ} (hn : D + 1 ≤ n) :
    AEMeasurable (densitySpectrum (d := D + 1)) (normalizedGaussianGramMeasure n D) := by
  obtain ⟨g, hgmeas, hgeq⟩ := aemeasurable_densitySpectrum_simple hn
  rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_densitySimpleSet (D + 1))] at hgeq
  refine ⟨g, hgmeas, ?_⟩
  filter_upwards [hgeq, normalizedGaussianGramMeasure_posDef_ae hn,
    normalizedGaussianGramMeasure_not_repeated_ae hn] with ρ hsimple hpos hnotrep
  exact hsimple ⟨hpos, Classical.not_not.mp hnotrep⟩

end

end Tensorization.WishartLaw
