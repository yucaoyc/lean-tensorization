module

public import Tensorization.Probability.WishartLaw.Coordinates
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule
open Tensorization Tensorization.HaarGaussian

noncomputable section

def gaussianGramMatrix {n d : ℕ} (M : MatrixComplex n d) : HermitianCoords d :=
  hermitianCoordsOfMatrix ((matrixOfEuclidean M)ᴴ * matrixOfEuclidean M)

def gramDerivLinearMap {n d : ℕ} (N : MatrixComplex n d) :
    MatrixComplex n d →ₗ[ℝ] HermitianCoords d where
  toFun δM := hermitianCoordsOfMatrix
    ((matrixOfEuclidean N)ᴴ * matrixOfEuclidean δM +
      (matrixOfEuclidean δM)ᴴ * matrixOfEuclidean N)
  map_add' δM δN := by
    have hadd : matrixOfEuclidean (δM + δN) =
        matrixOfEuclidean δM + matrixOfEuclidean δN := by
      funext i j
      rfl
    rw [hadd]
    apply WithLp.ofLp_injective 2
    funext q
    rcases q with i | ⟨ij, b⟩
    · simp [hermitianCoordsOfMatrix, Matrix.mul_add, Matrix.add_mul]
      ring
    · by_cases hb : b = 0 <;>
        simp [hermitianCoordsOfMatrix, Matrix.mul_add, Matrix.add_mul, hb] <;> ring
  map_smul' c δM := by
    have hsmul : matrixOfEuclidean (c • δM) = (c : ℂ) • matrixOfEuclidean δM := by
      funext i j
      rfl
    rw [hsmul]
    apply WithLp.ofLp_injective 2
    funext q
    rcases q with i | ⟨ij, b⟩
    · simp [hermitianCoordsOfMatrix, Matrix.mul_smul, Matrix.smul_mul, Complex.real_smul]
      ring
    · by_cases hb : b = 0 <;>
        simp [hermitianCoordsOfMatrix, Matrix.mul_smul, Matrix.smul_mul, Complex.real_smul, hb] <;>
        ring

def gramDerivAt {n d : ℕ} (N : MatrixComplex n d) :
    MatrixComplex n d →L[ℝ] HermitianCoords d :=
  LinearMap.toContinuousLinearMap (gramDerivLinearMap N)

def columnLinearMap {n d : ℕ} (j : Fin d) :
    MatrixComplex n d →ₗ[ℝ] CVector n where
  toFun M := columnsOfMatrix M j
  map_add' M N := by rfl
  map_smul' c M := by rfl

def columnMap {n d : ℕ} (j : Fin d) : MatrixComplex n d →L[ℝ] CVector n :=
  LinearMap.toContinuousLinearMap (columnLinearMap j)

private theorem gaussianGramMatrix_apply {n d : ℕ} (M : MatrixComplex n d) :
    gaussianGramMatrix M = hermitianCoordsOfMatrix (gaussianGram (columnsOfMatrix M)) := by
  rw [gaussianGramMatrix, gaussianGram_eq_conjTranspose_mul, columnsToMatrix_columnsOfMatrix]

private theorem gramDerivAt_apply {n d : ℕ} (N δM : MatrixComplex n d) (i j : Fin d) :
    ((matrixOfEuclidean N)ᴴ * matrixOfEuclidean δM +
        (matrixOfEuclidean δM)ᴴ * matrixOfEuclidean N) i j =
      ⟪columnsOfMatrix N i, columnsOfMatrix δM j⟫_ℂ +
        ⟪columnsOfMatrix δM i, columnsOfMatrix N j⟫_ℂ := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, columnsOfMatrix, matrixOfEuclidean,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, RCLike.star_def, mul_comm]

theorem hasFDerivAt_gaussianGramMatrix {n d : ℕ} (N : MatrixComplex n d) :
    HasFDerivAt (gaussianGramMatrix (n := n) (d := d)) (gramDerivAt N) N := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro q
  rcases q with i | ⟨ij, b⟩
  · have h := (columnMap i).hasFDerivAt.inner ℂ (columnMap i).hasFDerivAt (x := N)
    have hre := Complex.reCLM.hasFDerivAt.comp N h
    convert hre.hasFDerivWithinAt using 1
    · ext M
      simp [gaussianGramMatrix_apply, hermitianCoordsOfMatrix, gaussianGram]
      rfl
    · ext δM
      simp [gramDerivAt, gramDerivLinearMap, hermitianCoordsOfMatrix, columnMap,
        columnLinearMap]
      exact congrArg Complex.re (gramDerivAt_apply N δM i i)
  · by_cases hb : b = 0
    · subst b
      have h := (columnMap ij.1.1).hasFDerivAt.inner ℂ
        (columnMap ij.1.2).hasFDerivAt (x := N)
      have hre := Complex.reCLM.hasFDerivAt.comp N h
      convert hre.hasFDerivWithinAt using 1
      · ext M
        simp [gaussianGramMatrix_apply, hermitianCoordsOfMatrix, gaussianGram]
        rfl
      · ext δM
        simp [gramDerivAt, gramDerivLinearMap, hermitianCoordsOfMatrix, columnMap,
          columnLinearMap]
        exact congrArg Complex.re (gramDerivAt_apply N δM ij.1.1 ij.1.2)
    · have h := (columnMap ij.1.1).hasFDerivAt.inner ℂ
        (columnMap ij.1.2).hasFDerivAt (x := N)
      have him := Complex.imCLM.hasFDerivAt.comp N h
      convert him.hasFDerivWithinAt using 1
      · ext M
        simp [gaussianGramMatrix_apply, hermitianCoordsOfMatrix, gaussianGram, hb]
        rfl
      · ext δM
        simp [gramDerivAt, gramDerivLinearMap, hermitianCoordsOfMatrix, columnMap,
          columnLinearMap, hb]
        exact congrArg Complex.im (gramDerivAt_apply N δM ij.1.1 ij.1.2)

theorem gramDeriv_surjective_of_fullRank {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) :
    Function.Surjective (gramDerivAt M) := by
  intro q
  let A := matrixOfEuclidean M
  let H := matrixOfHermitianCoords q
  have hG : (Aᴴ * A).PosDef := by
    rw [show Aᴴ * A = gaussianGram (columnsOfMatrix M) by
      rw [gaussianGram_eq_conjTranspose_mul, columnsToMatrix_columnsOfMatrix]]
    exact Matrix.posDef_gram_of_linearIndependent hM
  have hdet : (Aᴴ * A).det ≠ 0 := hG.det_pos.ne'
  have hunit : IsUnit (Aᴴ * A).det := isUnit_iff_ne_zero.mpr hdet
  have hGH : (Aᴴ * A)ᴴ = Aᴴ * A := by
    simp [Matrix.conjTranspose_mul]
  have hGinvH : (Aᴴ * A)⁻¹ᴴ = (Aᴴ * A)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hGH]
  have hH : Hᴴ = H := matrixOfHermitianCoords_isHermitian q
  let δM : MatrixComplex n d :=
    (1 / 2 : ℝ) • euclideanOfMatrix (A * (Aᴴ * A)⁻¹ * H)
  refine ⟨δM, ?_⟩
  have hδM : matrixOfEuclidean δM =
      ((1 / 2 : ℝ) : ℂ) • (A * (Aᴴ * A)⁻¹ * H) := by
    funext i j
    rfl
  calc
    gramDerivAt M δM = hermitianCoordsOfMatrix H := by
      change hermitianCoordsOfMatrix
        (Aᴴ * matrixOfEuclidean δM + (matrixOfEuclidean δM)ᴴ * A) = _
      rw [hδM]
      simp only [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hH, hGinvH, RCLike.star_def, Complex.conj_ofReal]
      rw [show Aᴴ * (A * (Aᴴ * A)⁻¹ * H) = H by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]]
      rw [Matrix.smul_mul]
      rw [show H * ((Aᴴ * A)⁻¹ * Aᴴ) * A = H by
        simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]]
      rw [← add_smul]
      norm_num
    _ = q := hermitianCoordsOfMatrix_matrixOfHermitianCoords q

noncomputable def gramRightInverse {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) :
    HermitianCoords d →L[ℝ] MatrixComplex n d :=
  LinearMap.toContinuousLinearMap <| Classical.choose <|
    (gramDerivAt M).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (gramDeriv_surjective_of_fullRank M hM))

theorem gramDerivAt_comp_gramRightInverse {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) :
    (gramDerivAt M).comp (gramRightInverse M hM) = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.coe_inj.1
  exact Classical.choose_spec <|
    (gramDerivAt M).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (gramDeriv_surjective_of_fullRank M hM))

theorem finrank_matrixComplex (n d : ℕ) :
    Module.finrank ℝ (MatrixComplex n d) = 2 * n * d := by
  change Module.finrank ℝ (EuclideanSpace ℂ (Fin n × Fin d)) = _
  rw [← Module.finrank_mul_finrank ℝ ℂ, finrank_euclideanSpace,
    Complex.finrank_real_complex]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

private theorem finrank_ker_gramDerivAt {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    Module.finrank ℝ (LinearMap.ker (gramDerivAt M).toLinearMap) = 2 * n * d - d ^ 2 := by
  have hsurj : LinearMap.range (gramDerivAt M).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (gramDeriv_surjective_of_fullRank M hM)
  have hdim := (gramDerivAt M).toLinearMap.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, finrank_hermitianCoords, finrank_matrixComplex] at hdim
  have hle : d ^ 2 ≤ 2 * n * d := by
    calc
      d ^ 2 = d * d := by ring
      _ ≤ n * d := Nat.mul_le_mul_right d hd
      _ ≤ 2 * n * d := by
        rw [show 2 * n * d = n * d + n * d by ring]
        exact Nat.le_add_right _ _
  omega

noncomputable def gramFiberEquiv {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    LinearMap.ker (gramDerivAt M).toLinearMap ≃L[ℝ]
      EuclideanSpace ℝ (GramFiberIndex n d) :=
  ContinuousLinearEquiv.ofFinrankEq <| by
    rw [finrank_ker_gramDerivAt M hM hd, finrank_euclideanSpace, Fintype.card_fin]

def gramResidualLinearMap {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) :
    MatrixComplex n d →ₗ[ℝ] LinearMap.ker (gramDerivAt M).toLinearMap where
  toFun N := ⟨N - gramRightInverse M hM (gramDerivAt M N), by
    change gramDerivAt M (N - gramRightInverse M hM (gramDerivAt M N)) = 0
    rw [map_sub]
    have hcomp := congrArg (fun L : HermitianCoords d →L[ℝ] HermitianCoords d =>
      L (gramDerivAt M N)) (gramDerivAt_comp_gramRightInverse M hM)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp, sub_self]⟩
  map_add' N P := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' c N := by
    apply Subtype.ext
    simp [map_smul, smul_sub]

noncomputable def gramResidual {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) :
    MatrixComplex n d →L[ℝ] LinearMap.ker (gramDerivAt M).toLinearMap :=
  LinearMap.toContinuousLinearMap (gramResidualLinearMap M hM)

noncomputable def gramFiberMap {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    MatrixComplex n d →L[ℝ] EuclideanSpace ℝ (GramFiberIndex n d) :=
  (gramFiberEquiv M hM hd).toContinuousLinearMap.comp (gramResidual M hM)

def augmentedGramMap {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n)
    (N : MatrixComplex n d) : GramTarget n d :=
  EuclideanSpace.sumEquivProd.symm
    (gaussianGramMatrix N, gramFiberMap M hM hd (N - M))

noncomputable def gramTargetLinearMap {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    MatrixComplex n d →L[ℝ] GramTarget n d :=
  EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.comp
    ((gramDerivAt M).prod (gramFiberMap M hM hd))

theorem gramTargetLinearMap_injective {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    Function.Injective (gramTargetLinearMap M hM hd) := by
  intro N P hNP
  have hprod := congrArg EuclideanSpace.sumEquivProd hNP
  change (gramDerivAt M N, gramFiberMap M hM hd N) =
    (gramDerivAt M P, gramFiberMap M hM hd P) at hprod
  have hderiv : gramDerivAt M N = gramDerivAt M P := congrArg Prod.fst hprod
  have hfiber : gramFiberMap M hM hd N = gramFiberMap M hM hd P := congrArg Prod.snd hprod
  have hres : gramResidual M hM N = gramResidual M hM P :=
    (gramFiberEquiv M hM hd).injective hfiber
  have hres' := congrArg Subtype.val hres
  change N - gramRightInverse M hM (gramDerivAt M N) =
    P - gramRightInverse M hM (gramDerivAt M P) at hres'
  rw [hderiv] at hres'
  apply sub_eq_zero.mp
  calc
    N - P = (N - gramRightInverse M hM (gramDerivAt M P)) -
        (P - gramRightInverse M hM (gramDerivAt M P)) := by abel
    _ = 0 := sub_eq_zero.mpr hres'

noncomputable def gramTargetLinearEquiv {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    MatrixComplex n d ≃L[ℝ] GramTarget n d :=
  (LinearMap.linearEquivOfInjective (gramTargetLinearMap M hM hd).toLinearMap
    (gramTargetLinearMap_injective M hM hd) <| by
      rw [finrank_matrixComplex, finrank_GramTarget n d hd]).toContinuousLinearEquiv

noncomputable def gramTargetMeasure {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    Measure (GramTarget n d) :=
  Measure.map (gramTargetLinearEquiv M hM hd) volume

noncomputable def gramSelfMap {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    MatrixComplex n d → MatrixComplex n d :=
  (gramTargetLinearEquiv M hM hd).symm ∘ augmentedGramMap M hM hd

noncomputable def gramSelfDerivAt {n d : ℕ}
    (M : MatrixComplex n d) (hM : LinearIndependent ℂ (columnsOfMatrix M))
    (hd : d ≤ n) (N : MatrixComplex n d) :
    MatrixComplex n d →L[ℝ] MatrixComplex n d :=
  fderiv ℝ (gramSelfMap M hM hd) N

theorem contDiff_gaussianGramMatrix {n d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (gaussianGramMatrix (n := n) (d := d)) := by
  rw [contDiff_piLp]
  intro q
  rcases q with i | ⟨ij, b⟩
  · have h := Complex.reCLM.contDiff.comp
      ((columnMap (n := n) i).contDiff.inner ℂ
        (columnMap (n := n) i).contDiff (n := k))
    simpa [gaussianGramMatrix_apply, hermitianCoordsOfMatrix, gaussianGram,
      Function.comp_def, columnMap, columnLinearMap] using h
  · by_cases hb : b = 0
    · subst b
      have h := Complex.reCLM.contDiff.comp
        ((columnMap (n := n) ij.1.1).contDiff.inner ℂ
          (columnMap (n := n) ij.1.2).contDiff (n := k))
      simpa [gaussianGramMatrix_apply, hermitianCoordsOfMatrix, gaussianGram,
        Function.comp_def, columnMap, columnLinearMap] using h
    · have h := Complex.imCLM.contDiff.comp
        ((columnMap (n := n) ij.1.1).contDiff.inner ℂ
          (columnMap (n := n) ij.1.2).contDiff (n := k))
      simpa [gaussianGramMatrix_apply, hermitianCoordsOfMatrix, gaussianGram, hb,
        Function.comp_def, columnMap, columnLinearMap] using h

theorem contDiff_augmentedGramMap {n d : ℕ} {k : WithTop ℕ∞} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    ContDiff ℝ k (augmentedGramMap M hM hd) := by
  change ContDiff ℝ k (EuclideanSpace.sumEquivProd.symm ∘ fun N =>
    (gaussianGramMatrix N, gramFiberMap M hM hd (N - M)))
  exact EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.contDiff.comp
    (contDiff_gaussianGramMatrix.prodMk
      ((gramFiberMap M hM hd).contDiff.comp (contDiff_id.sub contDiff_const)))

theorem hasFDerivAt_augmentedGramMap_base {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    HasFDerivAt (augmentedGramMap M hM hd) (gramTargetLinearMap M hM hd) M := by
  change HasFDerivAt (EuclideanSpace.sumEquivProd.symm ∘ fun N =>
    (gaussianGramMatrix N, gramFiberMap M hM hd (N - M)))
    (EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.comp
      ((gramDerivAt M).prod (gramFiberMap M hM hd))) M
  have hfiber := (gramFiberMap M hM hd).hasFDerivAt.comp M ((hasFDerivAt_id M).sub_const M)
  have hcomp := EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.hasFDerivAt.comp M
    ((hasFDerivAt_gaussianGramMatrix M).prodMk hfiber)
  convert hcomp using 1 <;> simp [Function.comp_def]

theorem contDiff_gramSelfMap {n d : ℕ} {k : WithTop ℕ∞} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    ContDiff ℝ k (gramSelfMap M hM hd) :=
  (gramTargetLinearEquiv M hM hd).symm.contDiff.comp (contDiff_augmentedGramMap M hM hd)

theorem hasFDerivAt_gramSelfMap {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n)
    (N : MatrixComplex n d) :
    HasFDerivAt (gramSelfMap M hM hd) (gramSelfDerivAt M hM hd N) N :=
  ((contDiff_gramSelfMap (k := 1) M hM hd).differentiable (by norm_num) N).hasFDerivAt

theorem hasFDerivAt_gramSelfMap_base {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    HasFDerivAt (gramSelfMap M hM hd) (ContinuousLinearMap.id ℝ (MatrixComplex n d)) M := by
  have h := (gramTargetLinearEquiv M hM hd).symm.toContinuousLinearMap.hasFDerivAt.comp M
    (hasFDerivAt_augmentedGramMap_base M hM hd)
  have heq : (gramTargetLinearEquiv M hM hd).symm.toContinuousLinearMap.comp
      (gramTargetLinearMap M hM hd) = ContinuousLinearMap.id ℝ (MatrixComplex n d) := by
    apply ContinuousLinearMap.ext
    intro N
    change (gramTargetLinearEquiv M hM hd).symm ((gramTargetLinearEquiv M hM hd) N) = N
    exact (gramTargetLinearEquiv M hM hd).symm_apply_apply N
  rw [← heq]
  exact h

theorem gramSelfDerivAt_base {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    gramSelfDerivAt M hM hd M = ContinuousLinearMap.id ℝ (MatrixComplex n d) :=
  (hasFDerivAt_gramSelfMap_base M hM hd).fderiv

theorem det_gramSelfDerivAt_base {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    (gramSelfDerivAt M hM hd M).det = 1 := by
  rw [gramSelfDerivAt_base]
  exact LinearMap.det_id

theorem hasStrictFDerivAt_gramSelfMap_base {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    HasStrictFDerivAt (gramSelfMap M hM hd)
      (ContinuousLinearEquiv.refl ℝ (MatrixComplex n d) :
        MatrixComplex n d →L[ℝ] MatrixComplex n d) M :=
  (contDiff_gramSelfMap (k := 1) M hM hd).contDiffAt.hasStrictFDerivAt
    (hasFDerivAt_gramSelfMap_base M hM hd) one_ne_zero

noncomputable def polarChartAt {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    OpenPartialHomeomorph (MatrixComplex n d) (MatrixComplex n d) :=
  (hasStrictFDerivAt_gramSelfMap_base M hM hd).toOpenPartialHomeomorph
    (gramSelfMap M hM hd)

theorem lintegral_polarChartAt {n d : ℕ}
    (M : MatrixComplex n d) (hM : LinearIndependent ℂ (columnsOfMatrix M))
    (hd : d ≤ n) (g : MatrixComplex n d → ℝ≥0∞) :
    ∫⁻ q in (polarChartAt M hM hd).target, g q ∂volume =
      ∫⁻ N in (polarChartAt M hM hd).source,
        ENNReal.ofReal |(gramSelfDerivAt M hM hd N).det| * g (gramSelfMap M hM hd N) := by
  rw [← (polarChartAt M hM hd).image_source_eq_target]
  have hinj : Set.InjOn (gramSelfMap M hM hd) (polarChartAt M hM hd).source := by
    simpa only [polarChartAt, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using
      (polarChartAt M hM hd).injOn
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (polarChartAt M hM hd).open_source.measurableSet
    (fun N _ => (hasFDerivAt_gramSelfMap M hM hd N).hasFDerivWithinAt)
    hinj g

noncomputable def matrixRowLinearEquiv (n d : ℕ) :
    MatrixComplex n d ≃ₗ[ℂ] (Fin n → Fin d → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (Fin n × Fin d → ℂ)).trans
    { toFun := fun M i j => M (i, j)
      invFun := fun M p => M p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def matrixRightMulRows {n d : ℕ} (A : CMatrix d) :
    (Fin n → Fin d → ℂ) →ₗ[ℂ] (Fin n → Fin d → ℂ) :=
  LinearMap.pi fun i => Aᵀ.mulVecLin.comp (LinearMap.proj i)

noncomputable def matrixRightMulLinearMap {n d : ℕ} (A : CMatrix d) :
    MatrixComplex n d →ₗ[ℂ] MatrixComplex n d :=
  (matrixRowLinearEquiv n d).symm.toLinearMap.comp
    ((matrixRightMulRows A).comp (matrixRowLinearEquiv n d).toLinearMap)

theorem matrixRightMulLinearMap_apply {n d : ℕ} (A : CMatrix d) (M : MatrixComplex n d) :
    matrixRightMulLinearMap A M = euclideanOfMatrix (matrixOfEuclidean M * A) := by
  apply WithLp.ofLp_injective 2
  funext p
  simp [matrixRightMulLinearMap, matrixRowLinearEquiv, matrixRightMulRows,
    Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, matrixOfEuclidean,
    euclideanOfMatrix, mul_comm]

theorem det_matrixRightMulRows {n d : ℕ} (A : CMatrix d) :
    LinearMap.det (matrixRightMulRows (n := n) A) = A.det ^ n := by
  rw [matrixRightMulRows, LinearMap.det_pi]
  simp_rw [show LinearMap.det Aᵀ.mulVecLin = Aᵀ.det from LinearMap.det_toLin' _]
  simp [Matrix.det_transpose]

theorem det_matrixRightMulLinearMap_complex {n d : ℕ} (A : CMatrix d) :
    LinearMap.det (matrixRightMulLinearMap (n := n) A) = A.det ^ n := by
  have hconj := LinearMap.det_conj (matrixRightMulRows (n := n) A)
    (matrixRowLinearEquiv n d).symm
  simp only [LinearEquiv.symm_symm] at hconj
  rw [matrixRightMulLinearMap, hconj, det_matrixRightMulRows]

noncomputable def matrixRightMul {n d : ℕ} (A : CMatrix d) :
    MatrixComplex n d →L[ℝ] MatrixComplex n d :=
  LinearMap.toContinuousLinearMap
    ((matrixRightMulLinearMap A).restrictScalars ℝ :
      MatrixComplex n d →ₗ[ℝ] MatrixComplex n d)

theorem det_matrixRightMul {n d : ℕ} (A : CMatrix d) :
    (matrixRightMul (n := n) A).det = ‖A.det‖ ^ (2 * n) := by
  change LinearMap.det ((matrixRightMulLinearMap A).restrictScalars ℝ :
    MatrixComplex n d →ₗ[ℝ] MatrixComplex n d) = _
  rw [LinearMap.det_restrictScalars, det_matrixRightMulLinearMap_complex,
    Algebra.norm_complex_apply]
  rw [map_pow, Complex.normSq_eq_norm_sq, ← pow_mul]

noncomputable def hermitianCongr {d : ℕ} (V : MatrixUnitary d) :
    HermitianCoords d → HermitianCoords d :=
  fun q => hermitianCoordsOfMatrix
    (star (V : CMatrix d) * matrixOfHermitianCoords q * (V : CMatrix d))

noncomputable def positiveHermitianVolume (d : ℕ) : Measure (PositiveHermitian d) :=
  (hermitianFrobeniusMeasure d).comap Subtype.val

noncomputable def wishartMatrixKernelReal (n d : ℕ) (q : PositiveHermitian d) : ℝ :=
  (matrixOfHermitianCoords q.1).det.re ^ (n - d) *
    Real.exp (-(matrixOfHermitianCoords q.1).trace.re / 2)

noncomputable def wishartMatrixKernel (n d : ℕ) (q : PositiveHermitian d) : ℝ≥0∞ :=
  ENNReal.ofReal (wishartMatrixKernelReal n d q)

noncomputable def wishartMatrixReferenceMeasure (n d : ℕ) :
    Measure (PositiveHermitian d) :=
  (positiveHermitianVolume d).withDensity (wishartMatrixKernel n d)

noncomputable def wishartMatrixScale (n d : ℕ) : ℝ≥0∞ :=
  (wishartMatrixReferenceMeasure n d Set.univ)⁻¹

def positiveTraceReal {D : ℕ} (q : PositiveHermitian (D + 1)) : ℝ :=
  (matrixOfHermitianCoords q.1).trace.re

theorem positiveTraceReal_ofReal {D : ℕ} (q : PositiveHermitian (D + 1)) :
    (positiveTraceReal q : ℂ) = (matrixOfHermitianCoords q.1).trace := by
  let H := matrixOfHermitianCoords q.1
  have htrace : star H.trace = H.trace := by
    rw [← Matrix.trace_conjTranspose, q.2.1]
  have him : H.trace.im = 0 := by
    have hi := congrArg Complex.im htrace
    simp only [RCLike.star_def, Complex.conj_im] at hi
    linarith
  apply Complex.ext
  · rfl
  · exact him.symm

theorem positiveTraceReal_pos {D : ℕ} (q : PositiveHermitian (D + 1)) :
    0 < positiveTraceReal q := by
  have ht := q.2.trace_pos
  rw [← positiveTraceReal_ofReal q, Complex.zero_lt_real] at ht
  exact ht

noncomputable def positiveTraceInv {D : ℕ} (q : PositiveHermitian (D + 1)) : ℝ :=
  (positiveTraceReal q)⁻¹

theorem positiveTraceInv_pos {D : ℕ} (q : PositiveHermitian (D + 1)) :
    0 < positiveTraceInv q :=
  inv_pos.mpr (positiveTraceReal_pos q)

noncomputable def normalizeTraceMatrix {D : ℕ} (q : PositiveHermitian (D + 1)) :
    CMatrix (D + 1) :=
  (positiveTraceInv q : ℂ) • matrixOfHermitianCoords q.1

theorem posSemidef_normalizeTraceMatrix {D : ℕ} (q : PositiveHermitian (D + 1)) :
    (normalizeTraceMatrix q).PosSemidef :=
  q.2.posSemidef.smul (Complex.zero_le_real.mpr (positiveTraceInv_pos q).le)

theorem trace_normalizeTraceMatrix {D : ℕ} (q : PositiveHermitian (D + 1)) :
    (normalizeTraceMatrix q).trace = 1 := by
  rw [normalizeTraceMatrix, Matrix.trace_smul, ← positiveTraceReal_ofReal q]
  change (positiveTraceInv q : ℂ) * (positiveTraceReal q : ℂ) = 1
  rw [positiveTraceInv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (positiveTraceReal_pos q).ne', Complex.ofReal_one]

noncomputable def normalizeTracePositive {D : ℕ} (q : PositiveHermitian (D + 1)) :
    DensityState (D + 1) :=
  ⟨normalizeTraceMatrix q, posSemidef_normalizeTraceMatrix q, trace_normalizeTraceMatrix q⟩

noncomputable def normalizedSpectrumOfPositive {D : ℕ} (q : PositiveHermitian (D + 1)) :
    ProbabilitySimplex (D + 1) :=
  ⟨fun i => positiveTraceInv q * spectrumOfHermitian q.2.1 i,
    fun i => mul_nonneg (positiveTraceInv_pos q).le
      (spectrumOfHermitian_nonneg _ q.2.posSemidef i), by
      rw [← Finset.mul_sum, sum_spectrumOfHermitian]
      exact inv_mul_cancel₀ (positiveTraceReal_pos q).ne'⟩

private theorem measurable_positiveHermitian_trace_re {d : ℕ} :
    Measurable (fun q : PositiveHermitian d => (matrixOfHermitianCoords q.1).trace.re) := by
  have hmat : Measurable (fun q : PositiveHermitian d => matrixOfHermitianCoords q.1) :=
    measurable_matrixOfHermitianCoords.comp measurable_subtype_coe
  apply Complex.measurable_re.comp
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat)

theorem measurable_normalizeTracePositive {D : ℕ} :
    Measurable (normalizeTracePositive (D := D)) := by
  unfold normalizeTracePositive
  apply Measurable.subtype_mk
  unfold normalizeTraceMatrix positiveTraceInv positiveTraceReal
  have hmat : Measurable (fun q : PositiveHermitian (D + 1) => matrixOfHermitianCoords q.1) :=
    measurable_matrixOfHermitianCoords.comp measurable_subtype_coe
  have htrace : Measurable (fun q : PositiveHermitian (D + 1) =>
      (matrixOfHermitianCoords q.1).trace.re) := measurable_positiveHermitian_trace_re
  have hscalar : Measurable (fun q : PositiveHermitian (D + 1) =>
      (((matrixOfHermitianCoords q.1).trace.re⁻¹ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp htrace.inv
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hscalar.smul hmat))

private def fullRankToNonzero {n D : ℕ} (z : GaussianColumnsFullRank n (D + 1)) :
    GaussianColumnsNonzero n (D + 1) :=
  ⟨z.1, fun j => z.2.ne_zero j⟩

private theorem measurable_fullRankToNonzero {n D : ℕ} :
    Measurable (fullRankToNonzero (n := n) (D := D)) :=
  measurable_subtype_coe.subtype_mk

private theorem map_fullRankToNonzero {n D : ℕ} (hn : D + 1 ≤ n) :
    Measure.map (fullRankToNonzero (n := n) (D := D))
      (gaussianColumnsFullRankMeasure n (D + 1)) =
        gaussianColumnsNonzeroMeasure n (D + 1) := by
  have hnpos : 0 < n := by omega
  have hset : MeasurableSet {z : Fin (D + 1) → CVector n | ∀ j, z j ≠ 0} := by
    rw [show {z : Fin (D + 1) → CVector n | ∀ j, z j ≠ 0} =
      Set.univ.pi (fun _ : Fin (D + 1) => ({0}ᶜ : Set (CVector n))) by ext z; simp]
    exact MeasurableSet.pi Set.countable_univ (fun _ _ => (measurableSet_singleton 0).compl)
  apply (MeasurableEmbedding.subtype_coe hset).map_injective
  rw [Measure.map_map measurable_subtype_coe measurable_fullRankToNonzero]
  change Measure.map (Subtype.val : GaussianColumnsFullRank n (D + 1) → Fin (D + 1) → CVector n)
    (gaussianColumnsFullRankMeasure n (D + 1)) = _
  rw [gaussianColumnsFullRankMeasure_map_subtype_coe_eq hn,
    gaussianColumnsNonzeroMeasure_map_subtype_coe_eq hnpos]

private theorem normalizeTracePositive_positiveGram {n D : ℕ}
    (z : GaussianColumnsFullRank n (D + 1)) :
    normalizeTracePositive (positiveGramOfFullRank z) =
      normalizedGaussianGram (fullRankToNonzero z) := by
  apply Subtype.ext
  change normalizeTraceMatrix (positiveGramOfFullRank z) = normalizedGramMatrix z.1
  rw [normalizeTraceMatrix, positiveGramOfFullRank_apply, positiveTraceInv, positiveTraceReal,
    positiveGramOfFullRank_apply, trace_gaussianGram]
  simp [normalizedGramMatrix, Complex.ofReal_inv]

theorem wishartMatrixMeasure_map_normalizeTrace {n D : ℕ} (hn : D + 1 ≤ n) :
    Measure.map (normalizeTracePositive (D := D)) (wishartMatrixMeasure n (D + 1)) =
      normalizedGaussianGramMeasure n D := by
  calc
    Measure.map (normalizeTracePositive (D := D)) (wishartMatrixMeasure n (D + 1)) =
        Measure.map (normalizeTracePositive ∘ positiveGramOfFullRank)
          (gaussianColumnsFullRankMeasure n (D + 1)) := by
      rw [wishartMatrixMeasure, Measure.map_map measurable_normalizeTracePositive
        measurable_positiveGramOfFullRank]
    _ = Measure.map (normalizedGaussianGram ∘ fullRankToNonzero)
          (gaussianColumnsFullRankMeasure n (D + 1)) := by
      congr 1
      funext z
      exact normalizeTracePositive_positiveGram z
    _ = Measure.map normalizedGaussianGram
          (Measure.map fullRankToNonzero (gaussianColumnsFullRankMeasure n (D + 1))) := by
      rw [Measure.map_map measurable_normalizedGaussianGram measurable_fullRankToNonzero]
    _ = normalizedGaussianGramMeasure n D := by
      rw [map_fullRankToNonzero hn, normalizedGaussianGramMeasure]

theorem densitySpectrum_normalizeTrace {D : ℕ} (q : PositiveHermitian (D + 1)) :
    densitySpectrum (normalizeTracePositive q) = normalizedSpectrumOfPositive q := by
  apply Subtype.ext
  let hAc : ((positiveTraceInv q : ℂ) • matrixOfHermitianCoords q.1).IsHermitian :=
    (normalizeTracePositive q).2.1.isHermitian
  funext i
  change spectrumOfHermitian hAc i = positiveTraceInv q * spectrumOfHermitian q.2.1 i
  exact congrFun (spectrumOfHermitian_smul_of_pos q.2.1 (positiveTraceInv_pos q) hAc) i

noncomputable def matrixTransposeLinearEquiv (n d : ℕ) :
    MatrixComplex n d ≃ₗ[ℂ] MatrixComplex d n :=
  (matrixRowLinearEquiv n d).trans
    ((Matrix.transposeLinearEquiv (Fin n) (Fin d) ℂ ℂ).trans
      (matrixRowLinearEquiv d n).symm)

theorem matrixTransposeLinearEquiv_apply {n d : ℕ} (M : MatrixComplex n d) :
    matrixTransposeLinearEquiv n d M = euclideanOfMatrix (matrixOfEuclidean M)ᵀ := rfl

theorem matrixTransposeLinearEquiv_symm_apply {n d : ℕ} (M : MatrixComplex d n) :
    (matrixTransposeLinearEquiv n d).symm M = euclideanOfMatrix (matrixOfEuclidean M)ᵀ := rfl

noncomputable def matrixLeftMulLinearMap {d : ℕ} (B : CMatrix d) :
    MatrixComplex d d →ₗ[ℂ] MatrixComplex d d :=
  (matrixTransposeLinearEquiv d d).symm.toLinearMap.comp
    ((matrixRightMulLinearMap Bᵀ).comp (matrixTransposeLinearEquiv d d).toLinearMap)

theorem matrixLeftMulLinearMap_apply {d : ℕ} (B : CMatrix d) (M : MatrixComplex d d) :
    matrixLeftMulLinearMap B M = euclideanOfMatrix (B * matrixOfEuclidean M) := by
  change (matrixTransposeLinearEquiv d d).symm
    (matrixRightMulLinearMap Bᵀ (matrixTransposeLinearEquiv d d M)) = _
  rw [matrixTransposeLinearEquiv_apply, matrixRightMulLinearMap_apply,
    matrixTransposeLinearEquiv_symm_apply]
  simp only [matrixOfEuclidean_euclideanOfMatrix, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem det_matrixLeftMulLinearMap_complex {d : ℕ} (B : CMatrix d) :
    LinearMap.det (matrixLeftMulLinearMap B) = B.det ^ d := by
  have hconj := LinearMap.det_conj (matrixRightMulLinearMap (n := d) Bᵀ)
    (matrixTransposeLinearEquiv d d).symm
  simp only [LinearEquiv.symm_symm] at hconj
  rw [matrixLeftMulLinearMap, hconj, det_matrixRightMulLinearMap_complex,
    Matrix.det_transpose]

noncomputable def matrixCongrLinearMap {d : ℕ} (A : CMatrix d) :
    MatrixComplex d d →ₗ[ℂ] MatrixComplex d d :=
  (matrixLeftMulLinearMap Aᴴ).comp (matrixRightMulLinearMap A)

theorem matrixCongrLinearMap_apply {d : ℕ} (A : CMatrix d) (M : MatrixComplex d d) :
    matrixCongrLinearMap A M =
      euclideanOfMatrix (Aᴴ * matrixOfEuclidean M * A) := by
  rw [matrixCongrLinearMap, LinearMap.comp_apply, matrixLeftMulLinearMap_apply,
    matrixRightMulLinearMap_apply, matrixOfEuclidean_euclideanOfMatrix, Matrix.mul_assoc]

theorem det_matrixCongrLinearMap_real {d : ℕ} (A : CMatrix d) :
    LinearMap.det ((matrixCongrLinearMap A).restrictScalars ℝ :
      MatrixComplex d d →ₗ[ℝ] MatrixComplex d d) = ‖A.det‖ ^ (4 * d) := by
  rw [LinearMap.det_restrictScalars, matrixCongrLinearMap, LinearMap.det_comp,
    det_matrixLeftMulLinearMap_complex, det_matrixRightMulLinearMap_complex,
    Algebra.norm_complex_apply]
  simp only [map_mul, map_pow, Complex.normSq_eq_norm_sq]
  rw [Matrix.det_conjTranspose, norm_star, ← pow_add, ← pow_mul]
  exact congrArg (fun k : ℕ => ‖A.det‖ ^ k) (by ring)

noncomputable def hermitianSelfAdjointEquiv (d : ℕ) :
    HermitianCoords d ≃ₗ[ℝ] selfAdjoint (CMatrix d) where
  toFun q := ⟨matrixOfHermitianCoords q, matrixOfHermitianCoords_isHermitian q⟩
  invFun H := hermitianCoordsOfMatrix H.1
  left_inv q := hermitianCoordsOfMatrix_matrixOfHermitianCoords q
  right_inv H := Subtype.ext (matrixOfHermitianCoords_hermitianCoordsOfMatrix H.1 H.2)
  map_add' q r := by
    apply Subtype.ext
    funext i j
    by_cases h : i < j <;> by_cases h' : j < i <;>
      simp [matrixOfHermitianCoords, hermitianDiag, hermitianOffRe, hermitianOffIm, h, h'] <;>
      ring
  map_smul' c q := by
    apply Subtype.ext
    funext i j
    by_cases h : i < j <;> by_cases h' : j < i <;>
      simp [matrixOfHermitianCoords, hermitianDiag, hermitianOffRe, hermitianOffIm,
        Complex.real_smul, h, h'] <;> ring

noncomputable def realImaginaryAdjointEquiv (d : ℕ) :
    CMatrix d ≃ₗ[ℝ] selfAdjoint (CMatrix d) × selfAdjoint (CMatrix d) where
  toLinearMap := (ℜ).prod (ℑ)
  invFun p := p.1.1 + Complex.I • p.2.1
  left_inv H := realPart_add_I_smul_imaginaryPart H
  right_inv p := by
    apply Prod.ext <;> simp

noncomputable def matrixHermitianDecomposition (d : ℕ) :
    MatrixComplex d d ≃ₗ[ℝ] HermitianCoords d × HermitianCoords d :=
  ((matrixRowLinearEquiv d d).restrictScalars ℝ).trans
    ((realImaginaryAdjointEquiv d).trans
      ((hermitianSelfAdjointEquiv d).symm.prodCongr (hermitianSelfAdjointEquiv d).symm))

def selfAdjointCongrLinearMap {d : ℕ} (A : CMatrix d) :
    selfAdjoint (CMatrix d) →ₗ[ℝ] selfAdjoint (CMatrix d) where
  toFun H := ⟨Aᴴ * H.1 * A, by
    have hH : (H.1)ᴴ = H.1 := H.2
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    simp [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]⟩
  map_add' H K := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c H := by
    apply Subtype.ext
    change Aᴴ * ((c : ℂ) • H.1) * A = (c : ℂ) • (Aᴴ * H.1 * A)
    simp

noncomputable def hermitianCongrMatrixLinearMap {d : ℕ} (A : CMatrix d) :
    HermitianCoords d →ₗ[ℝ] HermitianCoords d :=
  (hermitianSelfAdjointEquiv d).symm.toLinearMap.comp
    ((selfAdjointCongrLinearMap A).comp (hermitianSelfAdjointEquiv d).toLinearMap)

noncomputable def hermitianCongrMatrix {d : ℕ} (A : CMatrix d) :
    HermitianCoords d →L[ℝ] HermitianCoords d :=
  LinearMap.toContinuousLinearMap (hermitianCongrMatrixLinearMap A)

theorem realPart_matrixCongrLinearMap {d : ℕ} (A : CMatrix d) (H : CMatrix d) :
    ℜ (Aᴴ * H * A) = selfAdjointCongrLinearMap A (ℜ H) := by
  apply Subtype.ext
  simp [realPart_apply_coe, selfAdjointCongrLinearMap, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem imaginaryPart_matrixCongrLinearMap {d : ℕ} (A : CMatrix d) (H : CMatrix d) :
    ℑ (Aᴴ * H * A) = selfAdjointCongrLinearMap A (ℑ H) := by
  apply Subtype.ext
  simp [imaginaryPart_apply_coe, selfAdjointCongrLinearMap, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem matrixHermitianDecomposition_apply_fst {d : ℕ} (H : MatrixComplex d d) :
    ((matrixHermitianDecomposition d) H).1 = hermitianCoordsOfMatrix (ℜ (matrixOfEuclidean H)) :=
  rfl

theorem matrixHermitianDecomposition_apply_snd {d : ℕ} (H : MatrixComplex d d) :
    ((matrixHermitianDecomposition d) H).2 = hermitianCoordsOfMatrix (ℑ (matrixOfEuclidean H)) :=
  rfl

theorem matrixCongrLinearMap_decomposition {d : ℕ} (A : CMatrix d) :
    (matrixHermitianDecomposition d).toLinearMap.comp
        ((matrixCongrLinearMap A).restrictScalars ℝ) =
      (LinearMap.prodMap (hermitianCongrMatrixLinearMap A)
        (hermitianCongrMatrixLinearMap A)).comp (matrixHermitianDecomposition d).toLinearMap := by
  apply LinearMap.ext
  intro H
  simp only [LinearMap.comp_apply, LinearMap.prodMap_apply]
  change (matrixHermitianDecomposition d) (matrixCongrLinearMap A H) = _
  rw [matrixCongrLinearMap_apply]
  apply Prod.ext
  · dsimp only
    change hermitianCoordsOfMatrix
      (ℜ (matrixOfEuclidean (euclideanOfMatrix (Aᴴ * matrixOfEuclidean H * A)))) =
        hermitianCongrMatrixLinearMap A (hermitianCoordsOfMatrix (ℜ (matrixOfEuclidean H)))
    rw [matrixOfEuclidean_euclideanOfMatrix, realPart_matrixCongrLinearMap]
    simp [hermitianCongrMatrixLinearMap, hermitianSelfAdjointEquiv]
    apply congrArg (fun X : selfAdjoint (CMatrix d) =>
      hermitianCoordsOfMatrix (selfAdjointCongrLinearMap A X).1)
    apply Subtype.ext
    exact (matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (ℜ (matrixOfEuclidean H)).2).symm
  · dsimp only
    change hermitianCoordsOfMatrix
      (ℑ (matrixOfEuclidean (euclideanOfMatrix (Aᴴ * matrixOfEuclidean H * A)))) =
        hermitianCongrMatrixLinearMap A (hermitianCoordsOfMatrix (ℑ (matrixOfEuclidean H)))
    rw [matrixOfEuclidean_euclideanOfMatrix, imaginaryPart_matrixCongrLinearMap]
    simp [hermitianCongrMatrixLinearMap, hermitianSelfAdjointEquiv]
    apply congrArg (fun X : selfAdjoint (CMatrix d) =>
      hermitianCoordsOfMatrix (selfAdjointCongrLinearMap A X).1)
    apply Subtype.ext
    exact (matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (ℑ (matrixOfEuclidean H)).2).symm

theorem abs_det_hermitianCongrMatrixLinearMap {d : ℕ} (A : CMatrix d) :
    |LinearMap.det (hermitianCongrMatrixLinearMap A)| = ‖A.det‖ ^ (2 * d) := by
  have hdecomp := LinearMap.det_conj
    ((matrixCongrLinearMap A).restrictScalars ℝ) (matrixHermitianDecomposition d)
  rw [← LinearMap.comp_assoc, matrixCongrLinearMap_decomposition] at hdecomp
  have hE : (matrixHermitianDecomposition d).toLinearMap.comp
      (matrixHermitianDecomposition d).symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro q
    exact (matrixHermitianDecomposition d).apply_symm_apply q
  simp only [LinearMap.comp_assoc, hE, LinearMap.comp_id, LinearMap.det_prodMap] at hdecomp
  rw [det_matrixCongrLinearMap_real] at hdecomp
  have hsq : LinearMap.det (hermitianCongrMatrixLinearMap A) ^ 2 =
      (‖A.det‖ ^ (2 * d)) ^ 2 := by
    calc
      LinearMap.det (hermitianCongrMatrixLinearMap A) ^ 2 =
          LinearMap.det (hermitianCongrMatrixLinearMap A) *
            LinearMap.det (hermitianCongrMatrixLinearMap A) := by ring
      _ = ‖A.det‖ ^ (4 * d) := hdecomp
      _ = (‖A.det‖ ^ (2 * d)) ^ 2 := by
        simp only [← pow_mul]
        exact congrArg (fun k : ℕ => ‖A.det‖ ^ k) (by ring)
  have hab := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  simpa only [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hab

theorem det_hermitianCongr_linearMap {d : ℕ} (A : CMatrix d) :
    |(hermitianCongrMatrix A).det| = ‖A.det‖ ^ (2 * d) :=
  abs_det_hermitianCongrMatrixLinearMap A

theorem map_matrixRightMul_volume {n d : ℕ} (A : CMatrix d) (hA : IsUnit A.det) :
    Measure.map (matrixRightMul (n := n) A) volume =
      (ENNReal.ofReal (‖A.det‖ ^ (2 * n)))⁻¹ • volume := by
  have hfactor : 0 < ‖A.det‖ ^ (2 * n) := pow_pos (norm_pos_iff.mpr hA.ne_zero) _
  have hdet : (matrixRightMul (n := n) A).det ≠ 0 := by
    rw [det_matrixRightMul]
    exact hfactor.ne'
  have hdet' : LinearMap.det ((matrixRightMulLinearMap A).restrictScalars ℝ :
    MatrixComplex n d →ₗ[ℝ] MatrixComplex n d) ≠ 0 := hdet
  change Measure.map ((matrixRightMulLinearMap A).restrictScalars ℝ :
    MatrixComplex n d → MatrixComplex n d) volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet', abs_inv]
  change ENNReal.ofReal |(matrixRightMul (n := n) A).det|⁻¹ • volume = _
  rw [det_matrixRightMul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_inv_of_pos hfactor]

theorem gramTargetMeasure_eq_smul {n d : ℕ} (M : MatrixComplex n d)
    (hM : LinearIndependent ℂ (columnsOfMatrix M)) (hd : d ≤ n) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      gramTargetMeasure M hM hd = c • volume := by
  let E := gramTargetLinearEquiv M hM hd
  have hsurj : Function.Surjective E.toLinearEquiv.toLinearMap := E.surjective
  obtain ⟨c, hc, hcfin, hmap⟩ := LinearMap.exists_map_addHaar_eq_smul_addHaar'
    (L := E.toLinearEquiv.toLinearMap)
    (volume : Measure (MatrixComplex n d)) (volume : Measure (GramTarget n d)) hsurj
  have hker : LinearMap.ker E.toLinearEquiv.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr E.injective
  let _ : Subsingleton (LinearMap.ker E.toLinearEquiv.toLinearMap) := ⟨fun x y => by
    apply Subtype.ext
    have hx : x.1 = 0 := by simpa [hker] using x.2
    have hy : y.1 = 0 := by simpa [hker] using y.2
    rw [hx, hy]⟩
  let _ : CompactSpace (LinearMap.ker E.toLinearEquiv.toLinearMap) := inferInstance
  have hmasspos : 0 < Measure.addHaar
      (Set.univ : Set (LinearMap.ker E.toLinearEquiv.toLinearMap)) :=
    isOpen_univ.measure_pos _ Set.univ_nonempty
  have hmassfin : Measure.addHaar
      (Set.univ : Set (LinearMap.ker E.toLinearEquiv.toLinearMap)) < ∞ :=
    isCompact_univ.measure_lt_top
  refine ⟨c * Measure.addHaar (Set.univ : Set (LinearMap.ker E.toLinearEquiv.toLinearMap)),
    by simp [pos_iff_ne_zero, hc.ne', hmasspos.ne'], ENNReal.mul_lt_top hcfin hmassfin, ?_⟩
  rw [gramTargetMeasure]
  change Measure.map E.toLinearEquiv.toLinearMap volume = _
  exact hmap

theorem map_hermitianCongrMatrix_volume {d : ℕ} (A : CMatrix d) (hA : IsUnit A.det) :
    Measure.map (hermitianCongrMatrix A) volume =
      (ENNReal.ofReal (‖A.det‖ ^ (2 * d)))⁻¹ • volume := by
  have hfactor : 0 < ‖A.det‖ ^ (2 * d) := pow_pos (norm_pos_iff.mpr hA.ne_zero) _
  have hdet : (hermitianCongrMatrix A).det ≠ 0 := by
    have habs := det_hermitianCongr_linearMap A
    intro hzero
    rw [hzero, abs_zero] at habs
    exact hfactor.ne' habs.symm
  have hdet' : LinearMap.det (hermitianCongrMatrixLinearMap A) ≠ 0 := hdet
  change Measure.map (hermitianCongrMatrixLinearMap A) volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet', abs_inv]
  change ENNReal.ofReal |(hermitianCongrMatrix A).det|⁻¹ • volume = _
  rw [det_hermitianCongr_linearMap, ENNReal.ofReal_inv_of_pos hfactor]

end

end Tensorization.WishartLaw
