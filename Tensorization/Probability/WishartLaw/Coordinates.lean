module

public import Tensorization.Probability.HaarGaussian
public import Tensorization.RelativeEntropy.Complement
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder
open Tensorization Tensorization.HaarGaussian

noncomputable section

abbrev UpperPair (d : ℕ) := {ij : Fin d × Fin d // ij.1 < ij.2}
abbrev OffDiagRealIndex (d : ℕ) := UpperPair d × Fin 2
abbrev HermitianIndex (d : ℕ) := Fin d ⊕ OffDiagRealIndex d
abbrev HermitianCoords (d : ℕ) := EuclideanSpace ℝ (HermitianIndex d)
abbrev MatrixComplex (n d : ℕ) := EuclideanSpace ℂ (Fin n × Fin d)
abbrev SpectralRayIndex (D : ℕ) := OffDiagRealIndex (D + 1) ⊕ Option (Fin D)
abbrev SpectralRayDomain (D : ℕ) := EuclideanSpace ℝ (SpectralRayIndex D)
abbrev GramFiberIndex (n d : ℕ) := Fin (2 * n * d - d ^ 2)
abbrev GramTarget (n d : ℕ) :=
  EuclideanSpace ℝ (HermitianIndex d ⊕ GramFiberIndex n d)

abbrev DensityState (d : ℕ) := {A : CMatrix d // IsDensity A}

private def upperPairEquiv (d : ℕ) : UpperPair d ≃ Σ i : Fin d, ↥(Finset.Ioi i) where
  toFun p := ⟨p.1.1, p.1.2, Finset.mem_Ioi.mpr p.2⟩
  invFun p := ⟨(p.1, p.2.1), Finset.mem_Ioi.mp p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_upperPair (d : ℕ) :
    Fintype.card (UpperPair d) = d * (d - 1) / 2 := by
  rw [Fintype.card_congr (upperPairEquiv d), Fintype.card_sigma]
  simp_rw [Fintype.card_coe, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range]
  simpa using (Finset.sum_range_reflect (fun i => i) d).trans (Finset.sum_range_id d)

private theorem card_offDiagRealIndex (d : ℕ) :
    Fintype.card (OffDiagRealIndex d) = 2 * (d * (d - 1) / 2) := by
  rw [Fintype.card_prod, card_upperPair, Fintype.card_fin]
  ring

private theorem card_hermitianIndex (d : ℕ) :
    Fintype.card (HermitianIndex d) = d ^ 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_offDiagRealIndex,
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self d)]
  cases d with
  | zero => simp
  | succ d => simp only [Nat.succ_sub_one]; ring

theorem finrank_hermitianCoords (d : ℕ) :
    Module.finrank ℝ (HermitianCoords d) = d ^ 2 := by
  rw [finrank_euclideanSpace, card_hermitianIndex]

theorem finrank_SpectralRayDomain (D : ℕ) :
    Module.finrank ℝ (SpectralRayDomain D) = (D + 1) ^ 2 := by
  rw [finrank_euclideanSpace, Fintype.card_sum, card_offDiagRealIndex,
    Fintype.card_option, Fintype.card_fin,
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (D + 1))]
  cases D with
  | zero => simp
  | succ D => simp only [Nat.succ_sub_one]; ring

private theorem gramFiber_sq_le_two_mul_mul (n d : ℕ) (hd : d ≤ n) :
    d ^ 2 ≤ 2 * n * d := by
  calc
    d ^ 2 = d * d := by ring
    _ ≤ n * d := Nat.mul_le_mul_right d hd
    _ ≤ 2 * n * d := by
      rw [show 2 * n * d = n * d + n * d by ring]
      exact Nat.le_add_right _ _

theorem finrank_GramTarget (n d : ℕ) (hd : d ≤ n) :
    Module.finrank ℝ (GramTarget n d) = 2 * n * d := by
  rw [finrank_euclideanSpace, Fintype.card_sum, card_hermitianIndex,
    Fintype.card_fin, Nat.add_sub_cancel' (gramFiber_sq_le_two_mul_mul n d hd)]

def hermitianDiag {d : ℕ} (q : HermitianCoords d) (i : Fin d) : ℝ := q (Sum.inl i)
def hermitianOffRe {d : ℕ} (q : HermitianCoords d) (ij : UpperPair d) : ℝ :=
  q (Sum.inr (ij, 0))
def hermitianOffIm {d : ℕ} (q : HermitianCoords d) (ij : UpperPair d) : ℝ :=
  q (Sum.inr (ij, 1))
def rayOffRe {D : ℕ} (q : SpectralRayDomain D) (ij : UpperPair (D + 1)) : ℝ :=
  q (Sum.inl (ij, 0))
def rayOffIm {D : ℕ} (q : SpectralRayDomain D) (ij : UpperPair (D + 1)) : ℝ :=
  q (Sum.inl (ij, 1))
def rayY {D : ℕ} (q : SpectralRayDomain D) (j : Fin D) : ℝ := q (Sum.inr (some j))
def rayT {D : ℕ} (q : SpectralRayDomain D) : ℝ := q (Sum.inr none)

def hermitianCoordsOfMatrix {d : ℕ} (A : CMatrix d) : HermitianCoords d :=
  WithLp.toLp 2 fun q => match q with
    | Sum.inl i => (A i i).re
    | Sum.inr (ij, b) =>
        if b = 0 then (A ij.1.1 ij.1.2).re else (A ij.1.1 ij.1.2).im

def matrixOfHermitianCoords {d : ℕ} (q : HermitianCoords d) : CMatrix d :=
  fun i j =>
    if h : i < j then
      let p : UpperPair d := ⟨(i, j), h⟩
      (hermitianOffRe q p : ℂ) + (hermitianOffIm q p : ℂ) * Complex.I
    else if h' : j < i then
      let p : UpperPair d := ⟨(j, i), h'⟩
      (hermitianOffRe q p : ℂ) - (hermitianOffIm q p : ℂ) * Complex.I
    else
      (hermitianDiag q i : ℂ)

abbrev PositiveHermitian (d : ℕ) :=
  {q : HermitianCoords d // (matrixOfHermitianCoords q).PosDef}

def skewOffDiagonal {D : ℕ} (q : SpectralRayDomain D) : CMatrix (D + 1) :=
  fun i j =>
    if h : i < j then
      let p : UpperPair (D + 1) := ⟨(i, j), h⟩
      (rayOffRe q p : ℂ) + (rayOffIm q p : ℂ) * Complex.I
    else if h' : j < i then
      let p : UpperPair (D + 1) := ⟨(j, i), h'⟩
      (-1 : ℂ) * ((rayOffRe q p : ℂ) - (rayOffIm q p : ℂ) * Complex.I)
    else
      0

theorem hermitianCoordsOfMatrix_matrixOfHermitianCoords {d : ℕ}
    (q : HermitianCoords d) :
    hermitianCoordsOfMatrix (matrixOfHermitianCoords q) = q := by
  apply WithLp.ofLp_injective 2
  funext q'
  rcases q' with i | ⟨ij, b⟩
  · simp [hermitianCoordsOfMatrix, matrixOfHermitianCoords, hermitianDiag]
  · have h : ij.1.1 < ij.1.2 := ij.2
    by_cases h' : ij.1.2 < ij.1.1
    · have hfalse : False := by omega
      exact hfalse.elim
    · fin_cases b <;>
        simp [hermitianCoordsOfMatrix, matrixOfHermitianCoords, h, hermitianOffRe,
          hermitianOffIm]

theorem matrixOfHermitianCoords_isHermitian {d : ℕ} (q : HermitianCoords d) :
    (matrixOfHermitianCoords q).IsHermitian := by
  apply Matrix.ext
  intro i j
  by_cases h : i < j
  · have h' : ¬ j < i := by omega
    simp [matrixOfHermitianCoords, h, h', Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.conj_ofReal]
  · by_cases h' : j < i
    · have h'' : ¬ i < j := by omega
      simp [matrixOfHermitianCoords, h, h', Matrix.conjTranspose_apply, RCLike.star_def,
        Complex.conj_ofReal]
      ring
    · have hij : i = j := by omega
      subst j
      simp [matrixOfHermitianCoords, Matrix.conjTranspose_apply, RCLike.star_def,
        Complex.conj_ofReal]

theorem matrixOfHermitianCoords_hermitianCoordsOfMatrix {d : ℕ}
    (A : CMatrix d) (hA : A.IsHermitian) :
    matrixOfHermitianCoords (hermitianCoordsOfMatrix A) = A := by
  apply Matrix.ext
  intro i j
  by_cases h : i < j
  · have h' : ¬ j < i := by omega
    simp [matrixOfHermitianCoords, hermitianCoordsOfMatrix, h, hermitianOffRe,
      hermitianOffIm]
  · by_cases h' : j < i
    · calc
        matrixOfHermitianCoords (hermitianCoordsOfMatrix A) i j =
            (A j i).re - (A j i).im * Complex.I := by
          simp [matrixOfHermitianCoords, hermitianCoordsOfMatrix, h, h', hermitianOffRe,
            hermitianOffIm]
        _ = star (A j i) := by apply Complex.ext <;> simp [RCLike.star_def]
        _ = A i j := hA.apply i j
    · have hij : i = j := by omega
      subst j
      simpa [matrixOfHermitianCoords, hermitianCoordsOfMatrix, hermitianDiag] using
        hA.coe_re_apply_self i

theorem skewOffDiagonal_conjTranspose {D : ℕ} (q : SpectralRayDomain D) :
    (skewOffDiagonal q)ᴴ = -skewOffDiagonal q := by
  apply Matrix.ext
  intro i j
  by_cases h : i < j
  · have h' : ¬ j < i := by omega
    simp [skewOffDiagonal, h, h', Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.conj_ofReal]
    ring
  · by_cases h' : j < i
    · have h'' : ¬ i < j := by omega
      simp [skewOffDiagonal, h, h', Matrix.conjTranspose_apply, RCLike.star_def,
        Complex.conj_ofReal]
      ring
    · have hij : i = j := by omega
      subst j
      simp [skewOffDiagonal, Matrix.conjTranspose_apply]

def matrixOfEuclidean {n d : ℕ} (M : MatrixComplex n d) :
    Matrix (Fin n) (Fin d) ℂ :=
  fun i j => WithLp.ofLp M (i, j)

def euclideanOfMatrix {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℂ) :
    MatrixComplex n d :=
  WithLp.toLp 2 fun p => A p.1 p.2

theorem matrixOfEuclidean_euclideanOfMatrix {n d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℂ) :
    matrixOfEuclidean (euclideanOfMatrix A) = A := by
  funext i j
  rfl

theorem euclideanOfMatrix_matrixOfEuclidean {n d : ℕ} (M : MatrixComplex n d) :
    euclideanOfMatrix (matrixOfEuclidean M) = M := by
  apply WithLp.ofLp_injective 2
  funext p
  rfl

noncomputable def matrixMeasurableEquiv (n d : ℕ) :
    MatrixComplex n d ≃ᵐ Matrix (Fin n) (Fin d) ℂ where
  toFun := matrixOfEuclidean
  invFun := euclideanOfMatrix
  left_inv := euclideanOfMatrix_matrixOfEuclidean
  right_inv := matrixOfEuclidean_euclideanOfMatrix
  measurable_toFun := by
    apply measurable_pi_iff.2
    intro i
    apply measurable_pi_iff.2
    intro j
    exact (measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 (Fin n × Fin d → ℂ))
  measurable_invFun := by
    apply (WithLp.measurable_toLp 2 (Fin n × Fin d → ℂ)).comp
    apply measurable_pi_iff.2
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

theorem measurable_matrixOfEuclidean {n d : ℕ} : Measurable (matrixOfEuclidean (n := n) (d := d)) :=
  (matrixMeasurableEquiv n d).measurable

theorem measurable_euclideanOfMatrix {n d : ℕ} : Measurable (euclideanOfMatrix (n := n) (d := d)) :=
  (matrixMeasurableEquiv n d).symm.measurable

noncomputable def matrixGlobalLinearIsometry (n d : ℕ) :
    MatrixComplex n d ≃ₗᵢ[ℂ] CVector (n * d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (tensorFinEquiv n d).symm

@[simp] theorem matrixGlobalLinearIsometry_apply {n d : ℕ} (M : MatrixComplex n d)
    (k : Fin (n * d)) :
    WithLp.ofLp (matrixGlobalLinearIsometry n d M) k =
      matrixOfEuclidean M ((tensorFinEquiv n d k).1) ((tensorFinEquiv n d k).2) := rfl

noncomputable def hermitianFrobeniusFactor (d : ℕ) : ℝ :=
  2 ^ (d * (d - 1) / 2)

theorem hermitianFrobeniusFactor_pos (d : ℕ) : 0 < hermitianFrobeniusFactor d := by
  unfold hermitianFrobeniusFactor
  positivity

noncomputable def hermitianFrobeniusMeasure (d : ℕ) : Measure (HermitianCoords d) :=
  (ENNReal.ofReal (hermitianFrobeniusFactor d))⁻¹ • volume

def hermitianFrobeniusScale {d : ℕ} (i : HermitianIndex d) : ℝ :=
  match i with
    | Sum.inl _ => 1
    | Sum.inr _ => Real.sqrt 2

theorem hermitianFrobeniusScale_sq_off {d : ℕ} (ij : UpperPair d) (b : Fin 2) :
    hermitianFrobeniusScale (Sum.inr (ij, b)) ^ 2 = 2 := by
  simp [hermitianFrobeniusScale, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

def rawHermitianScaleMap (d : ℕ) :
    (HermitianIndex d → ℝ) →ₗ[ℝ] (HermitianIndex d → ℝ) :=
  LinearMap.pi fun i =>
    (Algebra.lsmul ℝ ℝ ℝ (hermitianFrobeniusScale i)).comp (LinearMap.proj i)

def hermitianScaleMap (d : ℕ) : HermitianCoords d →ₗ[ℝ] HermitianCoords d :=
  let e := WithLp.linearEquiv 2 ℝ (HermitianIndex d → ℝ)
  e.symm.toLinearMap.comp ((rawHermitianScaleMap d).comp e.toLinearMap)

private theorem det_hermitianScaleMap (d : ℕ) :
    LinearMap.det (hermitianScaleMap d) = hermitianFrobeniusFactor d := by
  have hconj := LinearMap.det_conj (rawHermitianScaleMap d)
    (WithLp.linearEquiv 2 ℝ (HermitianIndex d → ℝ)).symm
  simp only [LinearEquiv.symm_symm] at hconj
  rw [hermitianScaleMap, hconj, rawHermitianScaleMap, LinearMap.det_pi]
  simp_rw [Algebra.det_lsmul, Module.finrank_self, pow_one]
  rw [Fintype.prod_sum_type]
  simp only [hermitianFrobeniusScale, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.card_univ, card_offDiagRealIndex, hermitianFrobeniusFactor]
  rw [show (Real.sqrt 2) ^ (2 * (d * (d - 1) / 2)) =
      2 ^ (d * (d - 1) / 2) by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]

private theorem hermitianScaleMap_apply {d : ℕ} (q : HermitianCoords d)
    (i : HermitianIndex d) :
    hermitianScaleMap d q i = hermitianFrobeniusScale i * q i := rfl

private theorem map_hermitianScaleMap (d : ℕ) :
    Measure.map (hermitianScaleMap d) volume = hermitianFrobeniusMeasure d := by
  have hdet : LinearMap.det (hermitianScaleMap d) ≠ 0 := by
    rw [det_hermitianScaleMap]
    exact (hermitianFrobeniusFactor_pos d).ne'
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    det_hermitianScaleMap, hermitianFrobeniusMeasure,
    abs_of_pos (inv_pos.mpr (hermitianFrobeniusFactor_pos d)),
    ENNReal.ofReal_inv_of_pos (hermitianFrobeniusFactor_pos d)]

def frobeniusCompletion {d : ℕ} (q : HermitianCoords d) : CMatrix d :=
  matrixOfHermitianCoords (hermitianScaleMap d q)

noncomputable def frobeniusHermitianVolume (d : ℕ) : Measure (CMatrix d) :=
  Measure.comap (matrixMeasurableEquiv d d).symm
    (Measure.map (fun q : HermitianCoords d => euclideanOfMatrix (frobeniusCompletion q)) volume)

theorem measurable_hermitianCoordsOfMatrix {d : ℕ} :
    Measurable (hermitianCoordsOfMatrix (d := d)) := by
  apply (WithLp.measurable_toLp 2 (HermitianIndex d → ℝ)).comp
  apply measurable_pi_iff.2
  intro q
  rcases q with i | ⟨ij, b⟩
  · exact Complex.measurable_re.comp ((measurable_pi_apply i).comp (measurable_pi_apply i))
  · by_cases hb : b = 0
    · subst b
      exact Complex.measurable_re.comp
        ((measurable_pi_apply ij.1.2).comp (measurable_pi_apply ij.1.1))
    · simp only [hb, ↓reduceIte]
      exact Complex.measurable_im.comp
        ((measurable_pi_apply ij.1.2).comp (measurable_pi_apply ij.1.1))

theorem measurable_matrixOfHermitianCoords {d : ℕ} :
    Measurable (matrixOfHermitianCoords (d := d)) := by
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  by_cases h : i < j
  · simp only [matrixOfHermitianCoords, hermitianOffRe, hermitianOffIm, h, ↓reduceDIte]
    fun_prop
  · by_cases h' : j < i
    · simp only [matrixOfHermitianCoords, hermitianOffRe, hermitianOffIm, h, h',
        ↓reduceDIte]
      fun_prop
    · simp only [matrixOfHermitianCoords, hermitianDiag, h, h', ↓reduceDIte]
      fun_prop

private theorem measurable_frobeniusCompletion {d : ℕ} :
    Measurable (frobeniusCompletion (d := d)) := by
  exact measurable_matrixOfHermitianCoords.comp
    (LinearMap.continuous_of_finiteDimensional _).measurable

private theorem frobeniusHermitianVolume_eq_map (d : ℕ) :
    frobeniusHermitianVolume d = Measure.map (frobeniusCompletion (d := d)) volume := by
  rw [frobeniusHermitianVolume, MeasurableEquiv.comap_symm]
  change Measure.map matrixOfEuclidean
    (Measure.map (euclideanOfMatrix ∘ frobeniusCompletion) volume) = _
  rw [Measure.map_map measurable_matrixOfEuclidean
    (measurable_euclideanOfMatrix.comp measurable_frobeniusCompletion)]
  rfl

private theorem hermitianCoordsOfMatrix_frobeniusCompletion {d : ℕ}
    (q : HermitianCoords d) :
    hermitianCoordsOfMatrix (frobeniusCompletion q) = hermitianScaleMap d q := by
  exact hermitianCoordsOfMatrix_matrixOfHermitianCoords _

theorem measurePreserving_hermitianCoordsOfMatrix (d : ℕ) :
    MeasurePreserving (hermitianCoordsOfMatrix (d := d))
      (frobeniusHermitianVolume d) (hermitianFrobeniusMeasure d) := by
  refine ⟨measurable_hermitianCoordsOfMatrix, ?_⟩
  rw [frobeniusHermitianVolume_eq_map, Measure.map_map measurable_hermitianCoordsOfMatrix
    measurable_frobeniusCompletion]
  have hcomp : hermitianCoordsOfMatrix ∘ frobeniusCompletion =
      (hermitianScaleMap d : HermitianCoords d → HermitianCoords d) := by
    funext q
    exact hermitianCoordsOfMatrix_frobeniusCompletion q
  rw [hcomp, map_hermitianScaleMap]

def columnsToMatrix {n d : ℕ} (z : Fin d → CVector n) : Matrix (Fin n) (Fin d) ℂ :=
  fun i j => WithLp.ofLp (z j) i

def columnsOfMatrix {n d : ℕ} (M : MatrixComplex n d) : Fin d → CVector n :=
  fun j => WithLp.toLp 2 fun i => matrixOfEuclidean M i j

theorem columnsToMatrix_columnsOfMatrix {n d : ℕ} (M : MatrixComplex n d) :
    columnsToMatrix (columnsOfMatrix M) = matrixOfEuclidean M := by
  funext i j
  rfl

theorem columnsOfMatrix_columnsToMatrix {n d : ℕ} (z : Fin d → CVector n) :
    columnsOfMatrix (euclideanOfMatrix (columnsToMatrix z)) = z := by
  funext j
  apply WithLp.ofLp_injective 2
  funext i
  rfl

theorem matrixGlobalLinearIsometry_euclideanOfMatrix_columnsToMatrix {n d : ℕ}
    (z : Fin d → CVector n) :
    matrixGlobalLinearIsometry n d (euclideanOfMatrix (columnsToMatrix z)) =
      columnsToGlobal z := by
  apply WithLp.ofLp_injective 2
  funext k
  rfl

theorem measurable_columnsToMatrix {n d : ℕ} :
    Measurable (columnsToMatrix (n := n) (d := d)) := by
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  exact (measurable_pi_apply i).comp
    ((WithLp.measurable_ofLp 2 (Fin n → ℂ)).comp (measurable_pi_apply j))

theorem measurable_columnsOfMatrix {n d : ℕ} :
    Measurable (columnsOfMatrix (n := n) (d := d)) := by
  apply Measurable.of_eval
  intro j
  apply (WithLp.measurable_toLp 2 (Fin n → ℂ)).comp
  apply measurable_pi_iff.2
  intro i
  exact (measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 (Fin n × Fin d → ℂ))

def gaussianGram {n d : ℕ} (z : Fin d → CVector n) : CMatrix d :=
  fun i j => ⟪z i, z j⟫_ℂ

theorem gaussianGram_eq_conjTranspose_mul {n d : ℕ} (z : Fin d → CVector n) :
    gaussianGram z = (columnsToMatrix z)ᴴ * columnsToMatrix z := by
  ext i j
  simp [gaussianGram, columnsToMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, RCLike.star_def, mul_comm]

theorem trace_gaussianGram {n d : ℕ} (z : Fin d → CVector n) :
    Matrix.trace (gaussianGram z) = (totalSquaredLength z : ℂ) := by
  change (∑ i, ⟪z i, z i⟫_ℂ) = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ)
  simp only [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem measurable_gaussianGram {n d : ℕ} :
    Measurable (gaussianGram (n := n) (d := d)) := by
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  exact continuous_inner.measurable.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

noncomputable def normalizedGramMatrix {n D : ℕ} (z : Fin (D + 1) → CVector n) :
    CMatrix (D + 1) :=
  (totalSquaredLength z : ℂ)⁻¹ • gaussianGram z

theorem isDensity_normalizedGramMatrix {n D : ℕ} (z : Fin (D + 1) → CVector n)
    (hz : 0 < totalSquaredLength z) : IsDensity (normalizedGramMatrix z) := by
  have hscalar : 0 ≤ (totalSquaredLength z : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact_mod_cast inv_nonneg.mpr hz.le
  refine ⟨?_, ?_⟩
  · exact (Matrix.posSemidef_gram ℂ z).smul hscalar
  · rw [normalizedGramMatrix, Matrix.trace_smul, trace_gaussianGram]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne')

theorem measurable_normalizedGramMatrix {n D : ℕ} :
    Measurable (normalizedGramMatrix (n := n) (D := D)) := by
  exact ((Complex.measurable_ofReal.comp (measurable_totalSquaredLength n (D + 1))).inv).smul
    measurable_gaussianGram

noncomputable def normalizedGaussianGram {n D : ℕ} (z : GaussianColumnsNonzero n (D + 1)) :
    DensityState (D + 1) :=
  ⟨normalizedGramMatrix z.1,
    isDensity_normalizedGramMatrix z.1 (totalSquaredLength_pos_of_nonzero z)⟩

theorem normalizedGaussianGram_apply {n D : ℕ} (z : GaussianColumnsNonzero n (D + 1)) :
    (normalizedGaussianGram z).1 = normalizedGramMatrix z.1 := rfl

theorem measurable_normalizedGaussianGram {n D : ℕ} :
    Measurable (normalizedGaussianGram (n := n) (D := D)) := by
  exact (measurable_normalizedGramMatrix.comp measurable_subtype_coe).subtype_mk

noncomputable def normalizedGaussianGramMeasure (n D : ℕ) :
    Measure (DensityState (D + 1)) :=
  Measure.map normalizedGaussianGram (gaussianColumnsNonzeroMeasure n (D + 1))

theorem normalizedGaussianGramMeasure_univ {n D : ℕ} (hn : 0 < n) :
    normalizedGaussianGramMeasure n D Set.univ = 1 := by
  rw [normalizedGaussianGramMeasure, Measure.map_apply measurable_normalizedGaussianGram
    MeasurableSet.univ, Set.preimage_univ, gaussianColumnsNonzeroMeasure_univ hn]

noncomputable instance instIsProbabilityMeasureNormalizedGaussianGramMeasure
    (n D : ℕ) [NeZero n] : IsProbabilityMeasure (normalizedGaussianGramMeasure n D) where
  measure_univ := normalizedGaussianGramMeasure_univ (Nat.pos_of_ne_zero (NeZero.ne n))

def spectrumOfHermitian {d : ℕ} {A : CMatrix d} (hA : A.IsHermitian) : Fin d → ℝ :=
  fun i => hA.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i)

theorem spectrumOfHermitian_nonneg {d : ℕ} {A : CMatrix d} (hA : A.IsHermitian)
    (hP : A.PosSemidef) (i : Fin d) : 0 ≤ spectrumOfHermitian hA i := by
  unfold spectrumOfHermitian Matrix.IsHermitian.eigenvalues₀
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr hP).nonneg_eigenvalues
    finrank_euclideanSpace _

theorem sum_spectrumOfHermitian {d : ℕ} {A : CMatrix d} (hA : A.IsHermitian) :
    ∑ i, spectrumOfHermitian hA i = A.trace.re := by
  have hC : A.trace = ∑ j : Fin (Fintype.card (Fin d)), (hA.eigenvalues₀ j : ℂ) := by
    rw [Matrix.trace_eq_sum_roots_charpoly_of_splits hA.splits_charpoly,
      hA.roots_charpoly_eq_eigenvalues₀, Fin.univ_val_map, Multiset.sum_coe, List.sum_ofFn]
    rfl
  have hsum := Equiv.sum_comp (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv
    (fun j : Fin (Fintype.card (Fin d)) => hA.eigenvalues₀ j)
  change (∑ i, spectrumOfHermitian hA i) = A.trace.re
  rw [show (∑ i, spectrumOfHermitian hA i) =
      ∑ j : Fin (Fintype.card (Fin d)), hA.eigenvalues₀ j from hsum]
  have hRe := congrArg Complex.re hC
  simpa only [Complex.re_sum, Complex.ofReal_re] using hRe.symm

def densitySpectrum {d : ℕ} (ρ : DensityState d) : ProbabilitySimplex d :=
  ⟨spectrumOfHermitian ρ.2.1.isHermitian,
    spectrumOfHermitian_nonneg _ ρ.2.1,
    by rw [sum_spectrumOfHermitian, ρ.2.2]; rfl⟩

def densityStateTranspose {d : ℕ} (ρ : DensityState d) : DensityState d :=
  ⟨ρ.1ᵀ, ρ.2.1.transpose, by rw [Matrix.trace_transpose, ρ.2.2]⟩

theorem measurable_densityStateTranspose {d : ℕ} :
    Measurable (densityStateTranspose (d := d)) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_subtype_coe)

private theorem spectrumOfHermitian_transpose {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) (hT : Aᵀ.IsHermitian) :
    spectrumOfHermitian hT = spectrumOfHermitian hA := by
  have hsortA := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hsortT := hT.sort_roots_charpoly_eq_eigenvalues₀
  rw [Matrix.charpoly_transpose] at hsortT
  have hfun : hT.eigenvalues₀ = hA.eigenvalues₀ := by
    apply List.ofFn_injective
    exact hsortT.symm.trans hsortA
  funext i
  exact congrFun hfun _

theorem densitySpectrum_transpose {d : ℕ} (ρ : DensityState d) :
    densitySpectrum (densityStateTranspose ρ) = densitySpectrum ρ := by
  apply Subtype.ext
  exact spectrumOfHermitian_transpose ρ.2.1.isHermitian ρ.2.1.isHermitian.transpose

theorem spectrumOfHermitian_smul_of_pos {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hAc : ((c : ℂ) • A).IsHermitian) :
    spectrumOfHermitian hAc = fun i => c * spectrumOfHermitian hA i := by
  have hspec : (c : ℂ) • A = (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary)
      (Matrix.diagonal (Complex.ofReal ∘ fun i => c * hA.eigenvalues i)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_smul, ← Matrix.diagonal_smul]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.diagonal_apply_eq, Complex.real_smul]
    · simp [Matrix.diagonal_apply_ne _ h]
  have hchar : ((c : ℂ) • A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((c * hA.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots : ((c : ℂ) • A).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ fun i => c * hA.eigenvalues i) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C, -Complex.ofReal_mul]
    · simp [-Complex.ofReal_mul, Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hreA : A.charpoly.roots.map RCLike.re =
      Multiset.map hA.eigenvalues Finset.univ.val := by
    rw [hA.roots_charpoly_eq_eigenvalues]
    simp [Function.comp_def]
  have hreC : ((c : ℂ) • A).charpoly.roots.map RCLike.re =
      Multiset.map (fun i => c * hA.eigenvalues i) Finset.univ.val := by
    rw [hroots]
    simp [Function.comp_def]
  have hsortMap := Multiset.map_sort (fun x : ℝ => c * x)
    (A.charpoly.roots.map RCLike.re) (· ≥ ·) (· ≥ ·) (by
      intro a _ha b _hb
      change b ≤ a ↔ c * b ≤ c * a
      exact (mul_le_mul_iff_of_pos_left hc (a := c) (b := b) (c := a)).symm)
  rw [hA.sort_roots_charpoly_eq_eigenvalues₀] at hsortMap
  have hmult : Multiset.map (fun x : ℝ => c * x) (A.charpoly.roots.map RCLike.re) =
      ((c : ℂ) • A).charpoly.roots.map RCLike.re := by
    rw [hreA, hreC]
    simp [Function.comp_def]
  rw [hmult, hAc.sort_roots_charpoly_eq_eigenvalues₀] at hsortMap
  have hEig : hAc.eigenvalues₀ = fun i => c * hA.eigenvalues₀ i := by
    apply List.ofFn_injective
    rw [← hsortMap]
    simp [List.map_ofFn, Function.comp_def]
  funext i
  exact congrFun hEig _

abbrev GaussianColumnsFullRank (n d : ℕ) :=
  {z : Fin d → CVector n // LinearIndependent ℂ z}

noncomputable def gaussianColumnsFullRankMeasure (n d : ℕ) :
    Measure (GaussianColumnsFullRank n d) :=
  (gaussianColumns n d).comap Subtype.val

theorem measurableSet_linearIndependent_columns (n d : ℕ) :
    MeasurableSet {z : Fin d → CVector n | LinearIndependent ℂ z} :=
  isOpen_setOfPred_linearIndependent.measurableSet

private theorem gaussian_ae_notMem_span_of_linearIndependent {n d : ℕ}
    (hd : d < n) (z : Fin d → CVector n) (hz : LinearIndependent ℂ z) :
    ∀ᵐ x ∂complexGaussian n, x ∉ Submodule.span ℂ (Set.range z) := by
  let S := Submodule.span ℂ (Set.range z)
  let SR := S.restrictScalars ℝ
  have hSfin : Module.finrank ℂ S = d := by
    dsimp only [S]
    simpa using finrank_span_eq_card hz
  have hS_ne : S ≠ ⊤ := by
    intro htop
    rw [htop] at hSfin
    simp only [finrank_top, finrank_euclideanSpace_fin] at hSfin
    omega
  have hSR_ne : SR ≠ ⊤ := by
    intro htop
    apply hS_ne
    apply SetLike.ext
    intro x
    change x ∈ SR ↔ x ∈ (⊤ : Submodule ℂ (CVector n))
    rw [htop]
    simp
  have hvol : volume (SR : Set (CVector n)) = 0 :=
    Measure.addHaar_submodule volume SR hSR_ne
  have hgauss : complexGaussian n (SR : Set (CVector n)) = 0 := by
    rw [complexGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ hvol
  change complexGaussian n (S : Set (CVector n)) = 0 at hgauss
  apply ae_iff.2
  simp only [not_not]
  have hset : {a | a ∈ S} = (S : Set (CVector n)) := by
    ext x
    rfl
  rw [hset]
  exact hgauss

theorem gaussianColumns_eventually_fullRank {n d : ℕ} (hd : d ≤ n) :
    ∀ᵐ z ∂gaussianColumns n d, LinearIndependent ℂ z := by
  induction d generalizing n with
  | zero =>
      exact ae_of_all _ fun z => by simp
  | succ d ih =>
      have hd' : d ≤ n := by omega
      have hdlt : d < n := by omega
      have htail : ∀ᵐ z ∂gaussianColumns n d, LinearIndependent ℂ z := ih hd'
      have hgoodXY : MeasurableSet {p : CVector n × (Fin d → CVector n) |
          LinearIndependent ℂ p.2 ∧ p.1 ∉ Submodule.span ℂ (Set.range p.2)} := by
        have hcont : Continuous (fun p : CVector n × (Fin d → CVector n) =>
            (Fin.cons p.1 p.2 : Fin (d + 1) → CVector n)) := by fun_prop
        have hset := (isOpen_setOfPred_linearIndependent (𝕜 := ℂ) (E := CVector n)
          (ι := Fin (d + 1))).preimage hcont
        convert hset.measurableSet using 1
        ext p
        change (LinearIndependent ℂ p.2 ∧
          p.1 ∉ Submodule.span ℂ (Set.range p.2)) ↔
            LinearIndependent ℂ (Fin.cons p.1 p.2 : Fin (d + 1) → CVector n)
        exact linearIndependent_finCons.symm
      have hswap : ∀ᵐ p ∂(gaussianColumns n d).prod (complexGaussian n),
          LinearIndependent ℂ p.1 ∧ p.2 ∉ Submodule.span ℂ (Set.range p.1) := by
        apply (Measure.ae_prod_iff_ae_ae (hgoodXY.preimage measurable_swap)).2
        filter_upwards [htail] with z hz
        exact (gaussian_ae_notMem_span_of_linearIndependent hdlt z hz).mono
          fun x hx => ⟨hz, hx⟩
      have hprod : ∀ᵐ p ∂(complexGaussian n).prod (gaussianColumns n d),
          LinearIndependent ℂ p.2 ∧ p.1 ∉ Submodule.span ℂ (Set.range p.2) := by
        have hmap : ∀ᵐ p ∂Measure.map Prod.swap
            ((gaussianColumns n d).prod (complexGaussian n)),
            LinearIndependent ℂ p.2 ∧ p.1 ∉ Submodule.span ℂ (Set.range p.2) := by
          rw [ae_map_iff measurable_swap.aemeasurable hgoodXY]
          exact hswap
        rw [Measure.prod_swap] at hmap
        exact hmap
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => CVector n) 0
      have he : MeasurePreserving e (gaussianColumns n (d + 1))
          ((complexGaussian n).prod (gaussianColumns n d)) := by
        simpa [e, gaussianColumns] using measurePreserving_piFinSuccAbove
          (fun _ : Fin (d + 1) => complexGaussian n) 0
      have hpre : ∀ᵐ z ∂gaussianColumns n (d + 1),
          LinearIndependent ℂ (e z).2 ∧
            (e z).1 ∉ Submodule.span ℂ (Set.range (e z).2) := by
        have hmapped : ∀ᵐ p ∂Measure.map e (gaussianColumns n (d + 1)),
            LinearIndependent ℂ p.2 ∧
              p.1 ∉ Submodule.span ℂ (Set.range p.2) := by
          rw [he.map_eq]
          exact hprod
        exact (ae_map_iff e.measurable.aemeasurable hgoodXY).1 hmapped
      filter_upwards [hpre] with z hz
      apply linearIndependent_finSucc.2
      simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail] using hz

theorem gaussianColumnsFullRankMeasure_map_subtype_coe_eq {n d : ℕ} (hd : d ≤ n) :
    Measure.map (Subtype.val : GaussianColumnsFullRank n d → Fin d → CVector n)
      (gaussianColumnsFullRankMeasure n d) = gaussianColumns n d := by
  calc
    Measure.map (Subtype.val : GaussianColumnsFullRank n d → Fin d → CVector n)
        (gaussianColumnsFullRankMeasure n d) =
        (gaussianColumns n d).restrict {z | LinearIndependent ℂ z} :=
      map_comap_subtype_coe (measurableSet_linearIndependent_columns n d) _
    _ = gaussianColumns n d :=
      Measure.restrict_eq_self_of_ae_mem (gaussianColumns_eventually_fullRank hd)

theorem gaussianColumnsFullRankMeasure_univ {n d : ℕ} (hd : d ≤ n) :
    gaussianColumnsFullRankMeasure n d Set.univ = 1 := by
  have h := congrArg (fun μ : Measure (Fin d → CVector n) => μ Set.univ)
    (gaussianColumnsFullRankMeasure_map_subtype_coe_eq hd)
  simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using h

noncomputable instance instIsProbabilityMeasureGaussianColumnsFullRank
    (n d : ℕ) [Fact (d ≤ n)] : IsProbabilityMeasure (gaussianColumnsFullRankMeasure n d) where
  measure_univ := gaussianColumnsFullRankMeasure_univ (Fact.out)

noncomputable def positiveGramOfFullRank {n d : ℕ} (z : GaussianColumnsFullRank n d) :
    PositiveHermitian d :=
  ⟨hermitianCoordsOfMatrix (gaussianGram z.1), by
    have hG : (gaussianGram z.1).PosDef := Matrix.posDef_gram_of_linearIndependent z.2
    rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ hG.1]
    exact hG⟩

theorem positiveGramOfFullRank_apply {n d : ℕ} (z : GaussianColumnsFullRank n d) :
    matrixOfHermitianCoords (positiveGramOfFullRank z).1 = gaussianGram z.1 := by
  have hG : (gaussianGram z.1).PosDef := Matrix.posDef_gram_of_linearIndependent z.2
  exact matrixOfHermitianCoords_hermitianCoordsOfMatrix _ hG.1

theorem measurable_positiveGramOfFullRank {n d : ℕ} :
    Measurable (positiveGramOfFullRank (n := n) (d := d)) := by
  exact (measurable_hermitianCoordsOfMatrix.comp
    (measurable_gaussianGram.comp measurable_subtype_coe)).subtype_mk

noncomputable def wishartMatrixMeasure (n d : ℕ) : Measure (PositiveHermitian d) :=
  Measure.map positiveGramOfFullRank (gaussianColumnsFullRankMeasure n d)

theorem wishartMatrixMeasure_univ {n D : ℕ} (hn : D + 1 ≤ n) :
    wishartMatrixMeasure n (D + 1) Set.univ = 1 := by
  rw [wishartMatrixMeasure, Measure.map_apply measurable_positiveGramOfFullRank
    MeasurableSet.univ, Set.preimage_univ, gaussianColumnsFullRankMeasure_univ hn]

noncomputable instance instIsProbabilityMeasureWishartMatrixMeasure
    (n d : ℕ) [Fact (d ≤ n)] : IsProbabilityMeasure (wishartMatrixMeasure n d) where
  measure_univ := by
    rw [wishartMatrixMeasure, Measure.map_apply measurable_positiveGramOfFullRank
      MeasurableSet.univ, Set.preimage_univ, gaussianColumnsFullRankMeasure_univ Fact.out]

def globalToColumns {n D : ℕ} (x : CVector (n * (D + 1))) : Fin (D + 1) → CVector n :=
  fun j => WithLp.toLp 2 fun i =>
    WithLp.ofLp x ((tensorFinEquiv n (D + 1)).symm (i, j))

theorem columnsToGlobal_globalToColumns {n D : ℕ} (x : CVector (n * (D + 1))) :
    columnsToGlobal (globalToColumns x) = x := by
  apply WithLp.ofLp_injective 2
  funext k
  simp [globalToColumns]

theorem globalToColumns_columnsToGlobal {n D : ℕ} (z : Fin (D + 1) → CVector n) :
    globalToColumns (columnsToGlobal z) = z := by
  funext j
  apply WithLp.ofLp_injective 2
  funext i
  simp [globalToColumns]

theorem globalToColumns_smul {n D : ℕ} (c : ℝ) (x : CVector (n * (D + 1))) :
    globalToColumns (c • x) = c • globalToColumns x := by
  funext j
  apply WithLp.ofLp_injective 2
  funext i
  rfl

theorem measurable_globalToColumns {n D : ℕ} :
    Measurable (globalToColumns (n := n) (D := D)) := by
  apply Measurable.of_eval
  intro j
  apply (WithLp.measurable_toLp 2 (Fin n → ℂ)).comp
  apply measurable_pi_iff.2
  intro i
  exact (measurable_pi_apply ((tensorFinEquiv n (D + 1)).symm (i, j))).comp
    (WithLp.measurable_ofLp 2 (Fin (n * (D + 1)) → ℂ))

theorem totalSquaredLength_globalToColumns {n D : ℕ} (x : CVector (n * (D + 1))) :
    totalSquaredLength (globalToColumns x) = ‖x‖ ^ 2 := by
  rw [← norm_columnsToGlobal_sq (globalToColumns x), columnsToGlobal_globalToColumns]

theorem totalSquaredLength_smul {n D : ℕ} (c : ℝ) (z : Fin (D + 1) → CVector n) :
    totalSquaredLength (c • z) = c ^ 2 * totalSquaredLength z := by
  simp [totalSquaredLength, Pi.smul_apply, norm_smul, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum, mul_pow]

theorem gaussianGram_smul {n D : ℕ} (c : ℝ) (z : Fin (D + 1) → CVector n) :
    gaussianGram (c • z) = ((c ^ 2 : ℝ) : ℂ) • gaussianGram z := by
  ext i j
  simp [gaussianGram, Complex.real_smul]
  ring

theorem normalizedGramMatrix_smul {n D : ℕ} {c : ℝ} (hc : 0 < c)
    (z : Fin (D + 1) → CVector n) :
    normalizedGramMatrix (c • z) = normalizedGramMatrix z := by
  rw [normalizedGramMatrix, normalizedGramMatrix, totalSquaredLength_smul,
    gaussianGram_smul, smul_smul]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  congr 1
  push_cast
  field_simp [hcC]

noncomputable def normalizedGlobalGram {n D : ℕ} (x : CSphere (n * (D + 1))) :
    DensityState (D + 1) :=
  ⟨normalizedGramMatrix (globalToColumns x.1), by
    apply isDensity_normalizedGramMatrix
    rw [totalSquaredLength_globalToColumns]
    have hx : ‖(x.1 : CVector (n * (D + 1)))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.2
    rw [hx]
    norm_num⟩

theorem normalizedGlobalGram_apply {n D : ℕ} (x : CSphere (n * (D + 1))) :
    (normalizedGlobalGram x).1 = normalizedGramMatrix (globalToColumns x.1) := rfl

theorem measurable_normalizedGlobalGram {n D : ℕ} :
    Measurable (normalizedGlobalGram (n := n) (D := D)) := by
  exact (measurable_normalizedGramMatrix.comp
    (measurable_globalToColumns.comp measurable_subtype_coe)).subtype_mk

private def globalNonzeroColumns {n D : ℕ} (z : GaussianColumnsNonzero n (D + 1)) :
    ({0}ᶜ : Set (CVector (n * (D + 1)))) := by
  refine ⟨columnsToGlobal z.1, ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro hzero
  have htot : totalSquaredLength z.1 = 0 := by
    rw [← norm_columnsToGlobal_sq z.1, hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  exact (totalSquaredLength_pos_of_nonzero z).ne' htot

private theorem measurable_globalNonzeroColumns {n D : ℕ} :
    Measurable (globalNonzeroColumns (n := n) (D := D)) := by
  exact ((measurable_columnsToGlobal n (D + 1)).comp measurable_subtype_coe).subtype_mk

private theorem globalNonzeroColumns_map {n D : ℕ} (hn : 0 < n) :
    Measure.map (globalNonzeroColumns (n := n) (D := D))
      (gaussianColumnsNonzeroMeasure n (D + 1)) = complexGaussianNonzero (n * (D + 1)) := by
  have hND : 0 < n * (D + 1) := Nat.mul_pos hn (Nat.succ_pos D)
  apply (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).map_injective
  rw [Measure.map_map measurable_subtype_coe measurable_globalNonzeroColumns]
  change Measure.map (columnsToGlobal ∘
    (Subtype.val : GaussianColumnsNonzero n (D + 1) → Fin (D + 1) → CVector n))
      (gaussianColumnsNonzeroMeasure n (D + 1)) = _
  rw [← Measure.map_map (measurable_columnsToGlobal n (D + 1)) measurable_subtype_coe,
    gaussianColumnsNonzeroMeasure_map_subtype_coe_eq hn,
    gaussianColumns_map_columnsToGlobal, complexGaussianNonzero_map_subtype_coe_eq hND]

private theorem normalizedGlobalGram_complexDirection_globalNonzeroColumns {n D : ℕ}
    (z : GaussianColumnsNonzero n (D + 1)) :
    normalizedGlobalGram (complexDirection (globalNonzeroColumns z)) =
      normalizedGaussianGram z := by
  apply Subtype.ext
  have hR : 0 < ‖columnsToGlobal z.1‖ := by
    exact norm_pos_iff.mpr (globalNonzeroColumns z).2
  change normalizedGramMatrix (globalToColumns
    ((complexDirection (globalNonzeroColumns z) : CSphere (n * (D + 1))) :
      CVector (n * (D + 1)))) = normalizedGramMatrix z.1
  rw [complexDirection, homeomorphUnitSphereProd_apply_fst_coe]
  rw [globalToColumns_smul]
  change normalizedGramMatrix (‖columnsToGlobal z.1‖⁻¹ •
    globalToColumns (columnsToGlobal z.1)) = normalizedGramMatrix z.1
  rw [normalizedGramMatrix_smul (inv_pos.mpr hR), globalToColumns_columnsToGlobal]

theorem normalizedGaussianGramMeasure_eq_sphere {n D : ℕ} (hn : 0 < n) :
    normalizedGaussianGramMeasure n D =
      Measure.map normalizedGlobalGram (complexSphereMeasure (n * (D + 1))) := by
  have hND : 0 < n * (D + 1) := Nat.mul_pos hn (Nat.succ_pos D)
  have hdir : Measure.map (complexDirection ∘ globalNonzeroColumns)
      (gaussianColumnsNonzeroMeasure n (D + 1)) = complexSphereMeasure (n * (D + 1)) := by
    rw [← Measure.map_map measurable_complexDirection measurable_globalNonzeroColumns,
      globalNonzeroColumns_map hn, complexDirection_map hND]
  calc
    normalizedGaussianGramMeasure n D =
        Measure.map (normalizedGlobalGram ∘ complexDirection ∘ globalNonzeroColumns)
          (gaussianColumnsNonzeroMeasure n (D + 1)) := by
      unfold normalizedGaussianGramMeasure
      congr 1
      funext z
      exact (normalizedGlobalGram_complexDirection_globalNonzeroColumns z).symm
    _ = Measure.map normalizedGlobalGram
        (Measure.map (complexDirection ∘ globalNonzeroColumns)
          (gaussianColumnsNonzeroMeasure n (D + 1))) := by
      rw [Measure.map_map measurable_normalizedGlobalGram
        (measurable_complexDirection.comp measurable_globalNonzeroColumns)]
    _ = Measure.map normalizedGlobalGram (complexSphereMeasure (n * (D + 1))) := by rw [hdir]

end

end Tensorization.WishartLaw
