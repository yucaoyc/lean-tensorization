module

public import Tensorization.Probability.WishartLaw.SpectralJacobian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius Polynomial Topology Pointwise
open Tensorization Tensorization.HaarGaussian

noncomputable section

abbrev OpenSimplexSpectrum (D : ℕ) :=
  {y : Fin D → ℝ // y ∈ simplexOpenChart D ∧ StrictAnti (simplexComplete y)}

abbrev OffDiagonalCoords (d : ℕ) := EuclideanSpace ℝ (OffDiagRealIndex d)

def offdiagRayPoint {D : ℕ} (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) (t : ℝ) : SpectralRayDomain D :=
  WithLp.toLp 2 fun q => match q with
    | Sum.inl p => A p
    | Sum.inr none => t
    | Sum.inr (some j) => y j

@[simp] theorem offdiagRayPoint_offRe {D : ℕ} (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) (t : ℝ) (ij : UpperPair (D + 1)) :
    rayOffRe (offdiagRayPoint A y t) ij = A (ij, 0) := rfl

@[simp] theorem offdiagRayPoint_offIm {D : ℕ} (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) (t : ℝ) (ij : UpperPair (D + 1)) :
    rayOffIm (offdiagRayPoint A y t) ij = A (ij, 1) := rfl

@[simp] theorem offdiagRayPoint_y {D : ℕ} (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) (t : ℝ) (j : Fin D) : rayY (offdiagRayPoint A y t) j = y j := rfl

@[simp] theorem offdiagRayPoint_t {D : ℕ} (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) (t : ℝ) : rayT (offdiagRayPoint A y t) = t := rfl

noncomputable def offdiagSpectralUnitary {d : ℕ}
    (A : OffDiagonalCoords d) : MatrixUnitary d :=
  match d with
  | 0 => 1
  | _ + 1 => spectralRayUnitary (offdiagRayPoint A 0 0)

@[simp] theorem spectralRayUnitary_offdiagRayPoint {D : ℕ}
    (A : OffDiagonalCoords (D + 1)) (y : Fin D → ℝ) (t : ℝ) :
    offdiagSpectralUnitary A = spectralRayUnitary (offdiagRayPoint A y t) := by
  apply Subtype.ext
  change NormedSpace.exp (skewOffDiagonal (offdiagRayPoint A 0 0)) =
    NormedSpace.exp (skewOffDiagonal (offdiagRayPoint A y t))
  congr 1

theorem measurableSet_openSimplexSpectrum (D : ℕ) :
    MeasurableSet {y : Fin D → ℝ |
      y ∈ simplexOpenChart D ∧ StrictAnti (simplexComplete y)} := by
  change MeasurableSet (simplexOpenChart D ∩ {y : Fin D → ℝ |
    StrictAnti (simplexComplete y)})
  apply MeasurableSet.inter (measurableSet_simplexOpenChart D)
  have hset : {y : Fin D → ℝ | StrictAnti (simplexComplete y)} =
      ⋂ i : Fin (D + 1), ⋂ j : Fin (D + 1),
        {y : Fin D → ℝ | i < j → simplexComplete y j < simplexComplete y i} := by
    ext y
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i < j
  · have hm : MeasurableSet {y : Fin D → ℝ | simplexComplete y j < simplexComplete y i} :=
      measurableSet_lt ((measurable_pi_apply j).comp measurable_simplexComplete)
        ((measurable_pi_apply i).comp measurable_simplexComplete)
    simpa [hij] using hm
  · simp [hij]

abbrev HaarAngularDomain (D : ℕ) :=
  MatrixUnitary (D + 1) × (OpenSimplexSpectrum D × Set.Ioi (0 : ℝ))

def haarUnitary {D : ℕ} (p : HaarAngularDomain D) : MatrixUnitary (D + 1) := p.1
def haarSpectrum {D : ℕ} (p : HaarAngularDomain D) : OpenSimplexSpectrum D := p.2.1
def haarTrace {D : ℕ} (p : HaarAngularDomain D) : Set.Ioi (0 : ℝ) := p.2.2

def haarSpectralMatrix {D : ℕ} (p : HaarAngularDomain D) : CMatrix (D + 1) :=
  ((haarTrace p).1 : ℂ) • ((haarUnitary p : CMatrix (D + 1)) *
    Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p).1 i : ℂ)) *
      star (haarUnitary p : CMatrix (D + 1)))

theorem haarSimplexComplete_pos {D : ℕ} (p : HaarAngularDomain D) (i : Fin (D + 1)) :
    0 < simplexComplete (haarSpectrum p).1 i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [simplexComplete_last]
    exact sub_pos.mpr (haarSpectrum p).2.1.2
  · simp only [simplexComplete_castSucc]
    exact (haarSpectrum p).2.1.1 j

theorem haarSpectralMatrix_unitary_posDef {D : ℕ} (p : HaarAngularDomain D) :
    ((haarUnitary p : CMatrix (D + 1)) *
      Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p).1 i : ℂ)) *
      star (haarUnitary p : CMatrix (D + 1))).PosDef := by
  have hD : (Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p).1 i : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr (haarSimplexComplete_pos p i)
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := haarUnitary p))).mpr hD

theorem haarSpectralMatrix_posDef {D : ℕ} (p : HaarAngularDomain D) :
    (haarSpectralMatrix p).PosDef := by
  exact (haarSpectralMatrix_unitary_posDef p).smul
    (Complex.zero_lt_real.mpr (haarTrace p).2)

theorem haarSpectralMatrix_trace {D : ℕ} (p : HaarAngularDomain D) :
    (haarSpectralMatrix p).trace = ((haarTrace p).1 : ℂ) := by
  rw [haarSpectralMatrix, Matrix.trace_smul,
    Matrix.trace_mul_comm ((haarUnitary p : CMatrix (D + 1)) *
      Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p).1 i : ℂ))),
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [← Complex.ofReal_sum, sum_simplexComplete, Complex.ofReal_one, smul_eq_mul, mul_one]

theorem measurable_haarSpectralMatrix {D : ℕ} : Measurable (haarSpectralMatrix (D := D)) := by
  have ht : Measurable (fun p : HaarAngularDomain D => ((haarTrace p).1 : ℂ)) :=
    Complex.measurable_ofReal.comp
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
  have hU : Measurable (fun p : HaarAngularDomain D => (haarUnitary p : CMatrix (D + 1))) :=
    measurable_subtype_coe.comp measurable_fst
  have hy : Measurable (fun p : HaarAngularDomain D =>
      simplexComplete (haarSpectrum p).1) :=
    measurable_simplexComplete.comp
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
  have hD : Measurable (fun p : HaarAngularDomain D =>
      Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p).1 i : ℂ))) := by
    apply measurable_pi_iff.2
    intro i
    apply measurable_pi_iff.2
    intro j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp hy)
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact measurable_const
  have hUstar : Measurable (fun p : HaarAngularDomain D =>
      star (haarUnitary p : CMatrix (D + 1))) := by
    apply measurable_pi_iff.2
    intro i
    apply measurable_pi_iff.2
    intro j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    have hentry : Measurable (fun p : HaarAngularDomain D =>
        (haarUnitary p : CMatrix (D + 1)) j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hU)
    simpa only [Function.comp_def] using continuous_star.measurable.comp hentry
  have hprod : Measurable (fun p : HaarAngularDomain D =>
      (haarUnitary p : CMatrix (D + 1)) *
        Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p).1 i : ℂ)) *
          star (haarUnitary p : CMatrix (D + 1))) := by
    apply measurable_pi_iff.2
    intro i
    apply measurable_pi_iff.2
    intro j
    simp only [Matrix.mul_apply]
    apply Finset.measurable_fun_sum
    intro k _
    apply Measurable.mul
    · apply Finset.measurable_fun_sum
      intro l _
      exact ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hU)).mul
        ((measurable_pi_apply k).comp ((measurable_pi_apply l).comp hD))
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply k).comp hUstar)
  exact ht.smul hprod

noncomputable def haarSpectralPoint {D : ℕ} (p : HaarAngularDomain D) :
    PositiveHermitian (D + 1) :=
  ⟨hermitianCoordsOfMatrix (haarSpectralMatrix p), by
    rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (haarSpectralMatrix_posDef p).1]
    exact haarSpectralMatrix_posDef p⟩

theorem measurable_haarSpectralPoint {D : ℕ} : Measurable (haarSpectralPoint (D := D)) := by
  exact (measurable_hermitianCoordsOfMatrix.comp measurable_haarSpectralMatrix).subtype_mk

private theorem spectrumOfHermitian_eq_comp_cast_of_antitone_haar {d : ℕ} {A : CMatrix d}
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

private theorem charpoly_unitary_conj_haar {d : ℕ} (U : MatrixUnitary d) (A : CMatrix d) :
    ((U : CMatrix d) * A * star (U : CMatrix d)).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem positiveTraceReal_haarSpectralPoint {D : ℕ} (p : HaarAngularDomain D) :
    positiveTraceReal (haarSpectralPoint p) = (haarTrace p).1 := by
  unfold positiveTraceReal
  change (matrixOfHermitianCoords (hermitianCoordsOfMatrix (haarSpectralMatrix p))).trace.re = _
  rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (haarSpectralMatrix_posDef p).1,
    haarSpectralMatrix_trace]
  rfl

private theorem normalizeTraceMatrix_haarSpectralPoint {D : ℕ} (p : HaarAngularDomain D) :
    normalizeTraceMatrix (haarSpectralPoint p) =
      (haarUnitary p : CMatrix (D + 1)) *
        Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p).1 i : ℂ)) *
          star (haarUnitary p : CMatrix (D + 1)) := by
  have hmatrix : matrixOfHermitianCoords (haarSpectralPoint p).1 = haarSpectralMatrix p :=
    matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (haarSpectralMatrix_posDef p).1
  rw [normalizeTraceMatrix, hmatrix, positiveTraceInv, positiveTraceReal_haarSpectralPoint,
    haarSpectralMatrix, smul_smul]
  have ht : (((haarTrace p).1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (haarTrace p).2.ne'
  simp [ht]

theorem haarSpectralPoint_spectrum {D : ℕ} (p : HaarAngularDomain D) :
    densitySpectrum (normalizeTracePositive (haarSpectralPoint p)) =
      simplexOpenPoint (haarSpectrum p).2.1 := by
  let w : Fin (D + 1) → ℝ := simplexComplete (haarSpectrum p).1
  let w' : Fin (Fintype.card (Fin (D + 1))) → ℝ :=
    fun j => w (Fin.cast (Fintype.card_fin (D + 1)) j)
  have hmatrix := normalizeTraceMatrix_haarSpectralPoint p
  have hchar : (normalizeTraceMatrix (haarSpectralPoint p)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (w i : ℂ)) := by
    rw [hmatrix, charpoly_unitary_conj_haar, Matrix.charpoly_diagonal]
  have hroots₀ : (normalizeTraceMatrix (haarSpectralPoint p)).charpoly.roots =
      Multiset.map (fun i => (w i : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots : (normalizeTraceMatrix (haarSpectralPoint p)).charpoly.roots =
      Multiset.map (fun j => (w' j : ℂ)) Finset.univ.val := by
    rw [hroots₀]
    let e := (Fin.castOrderIso (Fintype.card_fin (D + 1))).symm.toEquiv
    have he : Multiset.map e (Finset.univ : Finset (Fin (D + 1))).val =
        (Finset.univ : Finset (Fin (Fintype.card (Fin (D + 1))))).val :=
      Multiset.map_univ_val_equiv e
    have hce : (fun i => w' (e i)) = w := by
      funext i
      exact congrArg w (e.symm_apply_apply i)
    have hceC : (fun i => (w i : ℂ)) = (fun i => (w' (e i) : ℂ)) :=
      congrArg (fun f : Fin (D + 1) → ℝ => fun i => (f i : ℂ)) hce.symm
    calc
      _ = Multiset.map (fun j => (w' j : ℂ))
          (Multiset.map e (Finset.univ : Finset (Fin (D + 1))).val) := by
        rw [hceC]
        exact (Multiset.map_map (fun j => (w' j : ℂ)) e
          (Finset.univ : Finset (Fin (D + 1))).val).symm
      _ = _ := congrArg (fun s : Multiset (Fin (Fintype.card (Fin (D + 1)))) =>
        Multiset.map (fun j => (w' j : ℂ)) s) he
  have hstrict : StrictAnti w' := by
    intro i j hij
    exact (haarSpectrum p).2.2 hij
  have hanti : Antitone w' := hstrict.antitone
  have hspectrum := spectrumOfHermitian_eq_comp_cast_of_antitone_haar
    (normalizeTracePositive (haarSpectralPoint p)).2.1.isHermitian hroots hanti
  apply Subtype.ext
  funext i
  change spectrumOfHermitian (normalizeTracePositive (haarSpectralPoint p)).2.1.isHermitian i = w i
  rw [hspectrum]
  exact congrArg w (by apply Fin.ext; rfl)

noncomputable def openSimplexSpectrumMeasure (D : ℕ) : Measure (OpenSimplexSpectrum D) :=
  (volume : Measure (Fin D → ℝ)).comap Subtype.val

noncomputable def positiveRadialVolume : Measure (Set.Ioi (0 : ℝ)) :=
  (volume : Measure ℝ).comap Subtype.val

theorem openSimplexSpectrumMeasure_map_subtype_coe (D : ℕ) :
    Measure.map (Subtype.val : OpenSimplexSpectrum D → Fin D → ℝ)
      (openSimplexSpectrumMeasure D) =
        (volume : Measure (Fin D → ℝ)).restrict
          {y | y ∈ simplexOpenChart D ∧ StrictAnti (simplexComplete y)} := by
  exact map_comap_subtype_coe (measurableSet_openSimplexSpectrum D) _

theorem positiveRadialVolume_map_subtype_coe :
    Measure.map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) positiveRadialVolume =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  exact map_comap_subtype_coe measurableSet_Ioi _

noncomputable instance instIsFiniteMeasureOnCompactsOpenSimplexSpectrumMeasure (D : ℕ) :
    IsFiniteMeasureOnCompacts (openSimplexSpectrumMeasure D) :=
  IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
    (MeasurableEmbedding.subtype_coe (measurableSet_openSimplexSpectrum D))

noncomputable instance instSigmaFiniteOpenSimplexSpectrumMeasure (D : ℕ) :
    SigmaFinite (openSimplexSpectrumMeasure D) := by
  apply SigmaFinite.of_map (openSimplexSpectrumMeasure D) measurable_subtype_coe.aemeasurable
  rw [openSimplexSpectrumMeasure_map_subtype_coe]
  infer_instance

noncomputable instance instSFiniteOpenSimplexSpectrumMeasure (D : ℕ) :
    SFinite (openSimplexSpectrumMeasure D) := inferInstance

noncomputable instance instIsFiniteMeasureOnCompactsPositiveRadialVolume :
    IsFiniteMeasureOnCompacts positiveRadialVolume :=
  IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

noncomputable instance instSigmaFinitePositiveRadialVolume : SigmaFinite positiveRadialVolume := by
  apply SigmaFinite.of_map positiveRadialVolume measurable_subtype_coe.aemeasurable
  rw [positiveRadialVolume_map_subtype_coe]
  infer_instance

noncomputable instance instSFinitePositiveRadialVolume : SFinite positiveRadialVolume :=
  inferInstance

noncomputable def haarAngularMeasure (D : ℕ) : Measure (HaarAngularDomain D) :=
  (unitaryHaar (D + 1)).prod ((openSimplexSpectrumMeasure D).prod positiveRadialVolume)

noncomputable instance instSigmaFiniteHaarAngularMeasure (D : ℕ) :
    SigmaFinite (haarAngularMeasure D) := by
  unfold haarAngularMeasure
  infer_instance

noncomputable instance instSFiniteHaarAngularMeasure (D : ℕ) : SFinite (haarAngularMeasure D) :=
  inferInstance

noncomputable instance : MeasurableSpace Circle := Subtype.instMeasurableSpace
noncomputable instance : BorelSpace Circle := Subtype.borelSpace _

abbrev DiagonalPhase (d : ℕ) := Fin d → Circle

noncomputable def diagonalPhaseMatrix {d : ℕ} (s : DiagonalPhase d) : MatrixUnitary d := by
  have hs : (fun i => (s i : ℂ)) ∈ unitary (Fin d → ℂ) := by
    rw [Pi.mem_unitary_iff]
    intro i
    rw [Unitary.mem_iff]
    constructor
    · rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
      exact_mod_cast Circle.normSq_coe (s i)
    · rw [RCLike.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self]
      exact_mod_cast Circle.normSq_coe (s i)
  exact ⟨Matrix.diagonal (fun i => (s i : ℂ)), Matrix.diagonal_mem_unitary.mpr hs⟩

@[simp] theorem diagonalPhaseMatrix_coe {d : ℕ} (s : DiagonalPhase d) :
    (diagonalPhaseMatrix s : CMatrix d) = Matrix.diagonal (fun i => (s i : ℂ)) := rfl

noncomputable def diagonalPhaseHaar (d : ℕ) : Measure (DiagonalPhase d) :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by simp⟩⟩ :
    TopologicalSpace.PositiveCompacts (DiagonalPhase d))

noncomputable instance instIsHaarMeasureDiagonalPhaseHaar (d : ℕ) :
    Measure.IsHaarMeasure (diagonalPhaseHaar d) := by
  unfold diagonalPhaseHaar
  infer_instance

theorem diagonalPhaseHaar_univ {d : ℕ} : diagonalPhaseHaar d Set.univ = 1 := by
  exact Measure.haarMeasure_self

noncomputable instance instIsProbabilityMeasureDiagonalPhaseHaar (d : ℕ) :
    IsProbabilityMeasure (diagonalPhaseHaar d) where
  measure_univ := diagonalPhaseHaar_univ

theorem diagonalPhaseHaar_map_mul_left {d : ℕ} (s : DiagonalPhase d) :
    Measure.map (s * ·) (diagonalPhaseHaar d) = diagonalPhaseHaar d := by
  exact map_mul_left_eq_self (diagonalPhaseHaar d) s

theorem diagonalPhaseHaar_map_mul_right {d : ℕ} (s : DiagonalPhase d) :
    Measure.map (· * s) (diagonalPhaseHaar d) = diagonalPhaseHaar d := by
  have : Measure.IsHaarMeasure (Measure.map (· * s) (diagonalPhaseHaar d)) :=
    Measure.isHaarMeasure_map_mul_right (diagonalPhaseHaar d) s
  have : IsProbabilityMeasure (Measure.map (· * s) (diagonalPhaseHaar d)) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const s) MeasurableSet.univ,
      Set.preimage_univ, diagonalPhaseHaar_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem haarOrbitFiber {d : ℕ} (U V : MatrixUnitary d) {w : Fin d → ℝ}
    (hw : Function.Injective w) :
    (U : CMatrix d) * Matrix.diagonal (fun i => (w i : ℂ)) * star (U : CMatrix d) =
      (V : CMatrix d) * Matrix.diagonal (fun i => (w i : ℂ)) * star (V : CMatrix d) ↔
        ∃ s : DiagonalPhase d, U = V * diagonalPhaseMatrix s := by
  let D : CMatrix d := Matrix.diagonal (fun i => (w i : ℂ))
  constructor
  · intro h
    let W : MatrixUnitary d := V⁻¹ * U
    have hWcoe : (W : CMatrix d) = star (V : CMatrix d) * (U : CMatrix d) := rfl
    have hconj := congrArg (fun M : CMatrix d => star (V : CMatrix d) * M * (V : CMatrix d)) h
    have hWD : (W : CMatrix d) * D * star (W : CMatrix d) = D := by
      dsimp [D]
      rw [hWcoe]
      simp only [star_mul]
      rw [star_star (V : CMatrix d)]
      calc
        (star (V : CMatrix d) * (U : CMatrix d)) *
            Matrix.diagonal (fun i => (w i : ℂ)) *
              (star (U : CMatrix d) * (V : CMatrix d)) =
            star (V : CMatrix d) *
              (((U : CMatrix d) * Matrix.diagonal (fun i => (w i : ℂ)) *
                star (U : CMatrix d)) * (V : CMatrix d)) := by
                  simp only [Matrix.mul_assoc]
        _ = star (V : CMatrix d) *
              (((V : CMatrix d) * Matrix.diagonal (fun i => (w i : ℂ)) *
                star (V : CMatrix d)) * (V : CMatrix d)) := by rw [h]
        _ = (star (V : CMatrix d) * (V : CMatrix d)) *
              Matrix.diagonal (fun i => (w i : ℂ)) *
                (star (V : CMatrix d) * (V : CMatrix d)) := by
                  simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (w i : ℂ)) := by
          rw [Unitary.coe_star_mul_self]
          simp
    have hcomm₀ := congrArg (fun M : CMatrix d => M * (W : CMatrix d)) hWD
    have hcomm : (W : CMatrix d) * D = D * (W : CMatrix d) := by
      simpa [Matrix.mul_assoc] using hcomm₀
    have hWoff : ∀ {i j : Fin d}, i ≠ j → (W : CMatrix d) i j = 0 := by
      intro i j hij
      have hentry := congrFun (congrFun hcomm i) j
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
      have hwne : w j ≠ w i := by
        intro hwi
        exact hij (hw hwi).symm
      have hcast : (w j : ℂ) ≠ (w i : ℂ) := by exact_mod_cast hwne
      have hz : (W : CMatrix d) i j * ((w j : ℂ) - (w i : ℂ)) = 0 := by
        linear_combination hentry
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hcast)
    have hWdiag : (W : CMatrix d) = Matrix.diagonal (fun i => (W : CMatrix d) i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, hWoff hij]
    let s : DiagonalPhase d := fun i => ⟨(W : CMatrix d) i i, by
      refine mem_sphere_zero_iff_norm.mpr ?_
      have hunit := congrFun (congrFun (Unitary.coe_star_mul_self W) i) i
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Matrix.one_apply_eq] at hunit
      rw [Finset.sum_eq_single i] at hunit
      · have hnormSqC : (Complex.normSq ((W : CMatrix d) i i) : ℂ) = 1 := by
          rw [Complex.normSq_eq_conj_mul_self]
          exact hunit
        have hnormSq : Complex.normSq ((W : CMatrix d) i i) = 1 := by
          exact_mod_cast hnormSqC
        rw [Complex.normSq_eq_norm_sq] at hnormSq
        nlinarith [Complex.norm_nonneg ((W : CMatrix d) i i)]
      · intro k _ hki
        rw [hWoff hki]
        simp
      · simp⟩
    have hWs : W = diagonalPhaseMatrix s := by
      apply Subtype.ext
      exact hWdiag
    refine ⟨s, ?_⟩
    calc
      U = V * W := by simp [W]
      _ = V * diagonalPhaseMatrix s := by rw [hWs]
  · rintro ⟨s, rfl⟩
    have hcomm : (diagonalPhaseMatrix s : CMatrix d) * D = D * diagonalPhaseMatrix s := by
      simp only [D, diagonalPhaseMatrix_coe, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    simp only [Submonoid.coe_mul, star_mul]
    calc
      ((V : CMatrix d) * diagonalPhaseMatrix s) * D *
          (star (diagonalPhaseMatrix s : CMatrix d) * star (V : CMatrix d)) =
          (V : CMatrix d) * ((diagonalPhaseMatrix s : CMatrix d) * D) *
            star (diagonalPhaseMatrix s : CMatrix d) * star (V : CMatrix d) := by
              simp [Matrix.mul_assoc]
      _ = (V : CMatrix d) * (D * diagonalPhaseMatrix s) *
            star (diagonalPhaseMatrix s : CMatrix d) * star (V : CMatrix d) := by rw [hcomm]
      _ = (V : CMatrix d) * D *
            ((diagonalPhaseMatrix s : CMatrix d) * star (diagonalPhaseMatrix s : CMatrix d)) *
              star (V : CMatrix d) := by simp [Matrix.mul_assoc]
      _ = (V : CMatrix d) * D * star (V : CMatrix d) := by
        rw [Unitary.mul_star_self_of_mem (diagonalPhaseMatrix s).prop]
        simp

private theorem charpoly_eq_prod_spectrum_haar {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) :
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

private theorem eval_prod_X_sub_C_derivative_haar {d : ℕ} (w : Fin d → ℂ) (k : Fin d) :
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

private theorem sum_card_Ioi_haar (d : ℕ) :
    ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range]
  simpa using (Finset.sum_range_reflect (fun i => i) d).trans (Finset.sum_range_id d)

private theorem ordered_pair_prod_haar {d : ℕ} (w : Fin d → ℂ) :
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
        Finset.prod_pow_eq_pow_sum, sum_card_Ioi_haar]

private theorem discr_charpoly_eq_vandermondeSquared {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) :
    Polynomial.discr A.charpoly = (vandermondeSquared (spectrumOfHermitian hA) : ℂ) := by
  have hchar := charpoly_eq_prod_spectrum_haar hA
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
      exact eval_prod_X_sub_C_derivative_haar (fun i => (spectrumOfHermitian hA i : ℂ)) i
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
      ordered_pair_prod_haar]
    rw [← mul_assoc, ← mul_pow]
    simp only [neg_mul, one_mul, neg_neg, one_pow]
    have hdet : ((Matrix.vandermonde (fun i => spectrumOfHermitian hA i)).det : ℂ) =
        (Matrix.vandermonde (fun i => (spectrumOfHermitian hA i : ℂ))).det := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
      push_cast
      rfl
    rw [← hdet]
    exact_mod_cast (vandermondeSquared_eq_det_sq (fun i => spectrumOfHermitian hA i)).symm

def hermitianComplexAbs (z : ℂ) : ℝ := ‖z‖

noncomputable def hermitianDiscriminantAbsFactor {d : ℕ}
    (q : PositiveHermitian d) : ℝ≥0∞ :=
  ENNReal.ofReal (hermitianComplexAbs (Polynomial.discr (matrixOfHermitianCoords q.1).charpoly))

theorem continuous_hermitianDiscriminantAbsFactor {d : ℕ} :
    Continuous (hermitianDiscriminantAbsFactor (d := d)) := by
  have hcoords : Continuous (fun q : PositiveHermitian d => WithLp.ofLp q.1) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have heval : Continuous (fun q : PositiveHermitian d =>
      MvPolynomial.aeval (WithLp.ofLp q.1) (hermitianDiscriminant d)) := by
    simpa only [MvPolynomial.aeval_eq_eval, Function.comp_def] using
      (MvPolynomial.continuous_eval (hermitianDiscriminant d)).comp hcoords
  have hdiscr : Continuous (fun q : PositiveHermitian d =>
      Polynomial.discr (matrixOfHermitianCoords q.1).charpoly) := by
    apply Continuous.congr (Complex.continuous_ofReal.comp heval)
    intro q
    exact aeval_hermitianDiscriminant q.1
  exact ENNReal.continuous_ofReal.comp (continuous_norm.comp hdiscr)

theorem measurable_hermitianDiscriminantAbsFactor {d : ℕ} :
    Measurable (hermitianDiscriminantAbsFactor (d := d)) :=
  continuous_hermitianDiscriminantAbsFactor.measurable

theorem hermitianDiscriminantAbsFactor_eq {d : ℕ}
    (q : PositiveHermitian d) :
    hermitianDiscriminantAbsFactor q =
      ENNReal.ofReal (vandermondeSquared (spectrumOfCoords q.1)) := by
  have hreal : Polynomial.discr (matrixOfHermitianCoords q.1).charpoly =
      (vandermondeSquared (spectrumOfCoords q.1) : ℂ) :=
    discr_charpoly_eq_vandermondeSquared (matrixOfHermitianCoords_isHermitian q.1)
  have habs_norm : hermitianComplexAbs
      (Polynomial.discr (matrixOfHermitianCoords q.1).charpoly) =
      ‖Polynomial.discr (matrixOfHermitianCoords q.1).charpoly‖ := by
    rw [hreal]
    rfl
  rw [hermitianDiscriminantAbsFactor, habs_norm,
    abs_discr_eq_vandermondeSquared (matrixOfHermitianCoords_isHermitian q.1)]
  rfl

def d2A (z : ℂ) : CMatrix 2 := !![0, z; -(starRingEnd ℂ) z, 0]

theorem d2A_conjTranspose (z : ℂ) : (d2A z)ᴴ = -d2A z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2A, Matrix.conjTranspose_apply, RCLike.star_def]

def sinc₂ (r : ℝ) : ℝ := if r = 0 then 1 else Real.sin (2 * r) / (2 * r)

@[simp] theorem sinc₂_zero : sinc₂ 0 = 1 := by simp [sinc₂]

theorem sinc₂_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    sinc₂ r = Real.sin (2 * r) / (2 * r) := by simp [sinc₂, hr]

theorem sinc₂_eq_real_sinc (r : ℝ) : sinc₂ r = Real.sinc (2 * r) := by
  by_cases hr : r = 0
  · subst r
    simp
  · rw [sinc₂_of_ne_zero hr, Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) hr)]

theorem continuous_sinc₂ : Continuous sinc₂ := by
  rw [show sinc₂ = fun r => Real.sinc (2 * r) from funext sinc₂_eq_real_sinc]
  fun_prop

theorem measurable_sinc₂ : Measurable sinc₂ := continuous_sinc₂.measurable

def w₂ (y : ℝ) : Fin 2 → ℝ := ![y, 1 - y]

theorem strictAnti_w₂ {y : ℝ} (hy : 1 / 2 < y) : StrictAnti (w₂ y) := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  fin_cases i
  change 1 - y < y
  linarith

@[simp] theorem vandermondeSquared_w₂ (y : ℝ) :
    vandermondeSquared (w₂ y) = (2 * y - 1) ^ 2 := by
  rw [vandermondeSquared_fin_two]
  simp [w₂]
  ring

def W₂ (y t : ℝ) : ℝ := t ^ 3 * (2 * y - 1) ^ 2

def d2UpperPair : UpperPair 2 := ⟨(0, 1), by decide⟩

def offdiagIndexEquivTwo : OffDiagRealIndex 2 ≃ Fin 2 where
  toFun p := p.2
  invFun b := (d2UpperPair, b)
  left_inv p := by
    change (d2UpperPair, p.2) = p
    have hcard : Fintype.card (UpperPair 2) = 1 := by decide
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcard
    have hpair : p.1 = d2UpperPair := (hx p.1).trans (hx d2UpperPair).symm
    exact Prod.ext hpair.symm rfl
  right_inv _ := rfl

noncomputable def offdiagComplexLinearEquiv : OffDiagonalCoords 2 ≃ₗᵢ[ℝ] ℂ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ offdiagIndexEquivTwo).trans
    Complex.orthonormalBasisOneI.repr.symm

@[simp] theorem offdiagComplexLinearEquiv_apply (A : OffDiagonalCoords 2) :
    offdiagComplexLinearEquiv A =
      A (d2UpperPair, 0) + A (d2UpperPair, 1) * Complex.I := by
  change Complex.orthonormalBasisOneI.repr.symm
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ offdiagIndexEquivTwo A) = _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
    offdiagIndexEquivTwo]

@[simp] theorem offdiagComplexLinearEquiv_symm_apply (z : ℂ) (ij : UpperPair 2) (b : Fin 2) :
    offdiagComplexLinearEquiv.symm z (ij, b) = if b = 0 then z.re else z.im := by
  fin_cases b <;>
    simp [offdiagComplexLinearEquiv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', offdiagIndexEquivTwo]

noncomputable def offdiagComplexStandardLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toLinearEquiv.toLinearMap.comp
    (offdiagComplexLinearEquiv.toLinearEquiv.toLinearMap.comp
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ offdiagIndexEquivTwo).symm.toLinearEquiv.toLinearMap)

theorem offdiagComplexStandardLinearMap_eq_id :
    offdiagComplexStandardLinearMap = LinearMap.id := by
  ext x i
  fin_cases i <;> simp [offdiagComplexStandardLinearMap, offdiagComplexLinearEquiv]

theorem det_offdiagComplexStandardLinearMap :
    LinearMap.det offdiagComplexStandardLinearMap = 1 := by
  rw [offdiagComplexStandardLinearMap_eq_id]
  simp

theorem measurePreserving_offdiagComplexLinearEquiv :
    MeasurePreserving offdiagComplexLinearEquiv volume volume :=
  LinearIsometryEquiv.measurePreserving offdiagComplexLinearEquiv

theorem skewOffDiagonal_offdiagRayPoint_two (A : OffDiagonalCoords 2) :
    skewOffDiagonal (offdiagRayPoint A 0 0) = d2A (offdiagComplexLinearEquiv A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewOffDiagonal, offdiagRayPoint, rayOffRe, rayOffIm, d2A, d2UpperPair] ; ring

theorem norm_d2A (z : ℂ) : ‖d2A z‖ = Real.sqrt 2 * ‖z‖ := by
  rw [Matrix.frobenius_norm_def]
  norm_num [d2A, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity : 0 ≤ z.re ^ 2 + z.im ^ 2)]
  rw [show z.re ^ 2 + z.im ^ 2 + (z.re ^ 2 + z.im ^ 2) =
    2 * (z.re ^ 2 + z.im ^ 2) by ring]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

def offdiagInputMatrix {d : ℕ} (A : OffDiagonalCoords d) : CMatrix d :=
  fun i j =>
    if h : i < j then
      let p : UpperPair d := ⟨(i, j), h⟩
      (A (p, 0) : ℂ) + (A (p, 1) : ℂ) * Complex.I
    else if h' : j < i then
      let p : UpperPair d := ⟨(j, i), h'⟩
      (-1 : ℂ) * ((A (p, 0) : ℂ) - (A (p, 1) : ℂ) * Complex.I)
    else
      0

def offdiagInputLinearMap {d : ℕ} :
    OffDiagonalCoords d →ₗ[ℝ] CMatrix d where
  toFun := offdiagInputMatrix
  map_add' A B := by
    apply Matrix.ext
    intro i j
    by_cases h : i < j <;> by_cases h' : j < i <;>
      simp [offdiagInputMatrix, h, h'] <;> ring
  map_smul' c A := by
    apply Matrix.ext
    intro i j
    by_cases h : i < j <;> by_cases h' : j < i <;>
      simp [offdiagInputMatrix, h, h', Complex.real_smul] <;> ring

noncomputable def offdiagInputCLM {d : ℕ} :
    OffDiagonalCoords d →L[ℝ] CMatrix d :=
  LinearMap.toContinuousLinearMap offdiagInputLinearMap

@[simp] theorem offdiagInputCLM_apply {d : ℕ} (A : OffDiagonalCoords d) (i j : Fin d) :
    offdiagInputCLM A i j =
      if h : i < j then
        let p : UpperPair d := ⟨(i, j), h⟩
        (A (p, 0) : ℂ) + (A (p, 1) : ℂ) * Complex.I
      else if h' : j < i then
        let p : UpperPair d := ⟨(j, i), h'⟩
        (-1 : ℂ) * ((A (p, 0) : ℂ) - (A (p, 1) : ℂ) * Complex.I)
      else
        0 := rfl

def offdiagProjectionLinearMap {d : ℕ} :
    CMatrix d →ₗ[ℝ] OffDiagonalCoords d where
  toFun M := WithLp.toLp 2 fun p =>
    if p.2 = 0 then (M p.1.1.1 p.1.1.2).re else (M p.1.1.1 p.1.1.2).im
  map_add' M N := by
    apply WithLp.ofLp_injective 2
    funext p
    by_cases hp : p.2 = 0 <;> simp [hp]
  map_smul' c M := by
    apply WithLp.ofLp_injective 2
    funext p
    by_cases hp : p.2 = 0 <;> simp [hp, Complex.real_smul]

noncomputable def offdiagProjectionCLM {d : ℕ} :
    CMatrix d →L[ℝ] OffDiagonalCoords d :=
  LinearMap.toContinuousLinearMap offdiagProjectionLinearMap

@[simp] theorem offdiagProjectionCLM_apply {d : ℕ} (M : CMatrix d)
    (p : OffDiagRealIndex d) :
    offdiagProjectionCLM M p =
      if p.2 = 0 then (M p.1.1.1 p.1.1.2).re else (M p.1.1.1 p.1.1.2).im := rfl

@[simp] theorem offdiagProjectionCLM_offdiagInputCLM {d : ℕ}
    (A : OffDiagonalCoords d) : offdiagProjectionCLM (offdiagInputCLM A) = A := by
  apply WithLp.ofLp_injective 2
  funext p
  rcases p with ⟨ij, b⟩
  fin_cases b
  · change (offdiagInputCLM A ij.1.1 ij.1.2).re = A (ij, 0)
    rw [offdiagInputCLM_apply, dite_eq_left ij.2]
    simp
  · change (offdiagInputCLM A ij.1.1 ij.1.2).im = A (ij, 1)
    rw [offdiagInputCLM_apply, dite_eq_left ij.2]
    simp

theorem contDiff_matrixExp_dexp {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun A : CMatrix d => NormedSpace.exp A) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt

noncomputable def dexpLeftCLM {d : ℕ} (A : CMatrix d) : CMatrix d →L[ℝ] CMatrix d :=
  ((ContinuousLinearMap.mul ℝ (CMatrix d)) (NormedSpace.exp (-A))).comp
    (fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A)

@[simp] theorem dexpLeftCLM_apply {d : ℕ} (A B : CMatrix d) :
    dexpLeftCLM A B = NormedSpace.exp (-A) *
      fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A B := by
  change (ContinuousLinearMap.mul ℝ (CMatrix d)) (NormedSpace.exp (-A))
    (fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A B) = _
  exact ContinuousLinearMap.mul_apply' (𝕜 := ℝ) (R := CMatrix d) _ _

theorem continuous_dexpLeftCLM {d : ℕ} :
    Continuous (fun A : CMatrix d => dexpLeftCLM A) := by
  have hf : Continuous (fun A : CMatrix d =>
      fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) A) :=
    (contDiff_matrixExp_dexp (d := d) (k := 1)).continuous_fderiv one_ne_zero
  have he : Continuous (fun A : CMatrix d =>
      (ContinuousLinearMap.mul ℝ (CMatrix d)) (NormedSpace.exp (-A))) :=
    (ContinuousLinearMap.mul ℝ (CMatrix d)).continuous.comp
      ((contDiff_matrixExp_dexp (d := d) (k := 0)).continuous.comp continuous_neg)
  exact (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.comp (he.prodMk hf)

noncomputable instance instMeasurableSpaceDexpLeftCLM (d : ℕ) :
    MeasurableSpace (CMatrix d →L[ℝ] CMatrix d) :=
  ContinuousLinearMap.instMeasurableSpace

noncomputable instance instBorelSpaceDexpLeftCLM (d : ℕ) :
    BorelSpace (CMatrix d →L[ℝ] CMatrix d) :=
  ContinuousLinearMap.instBorelSpace

theorem measurable_dexpLeftCLM {d : ℕ} :
    Measurable (fun A : CMatrix d => dexpLeftCLM A) :=
  continuous_dexpLeftCLM.measurable

@[simp] theorem dexpLeftCLM_zero {d : ℕ} :
    dexpLeftCLM (0 : CMatrix d) = 1 := by
  apply ContinuousLinearMap.ext
  intro B
  rw [dexpLeftCLM_apply]
  have h : fderiv ℝ (fun M : CMatrix d => NormedSpace.exp M) 0 = 1 :=
    (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := CMatrix d)).fderiv
  rw [h]
  simp

noncomputable def offdiagDexpT {d : ℕ} (A : OffDiagonalCoords d) :
    OffDiagonalCoords d →L[ℝ] OffDiagonalCoords d :=
  offdiagProjectionCLM.comp ((dexpLeftCLM (offdiagInputCLM A)).comp offdiagInputCLM)

@[simp] theorem offdiagDexpT_apply {d : ℕ} (A B : OffDiagonalCoords d) :
    offdiagDexpT A B = offdiagProjectionCLM (dexpLeftCLM (offdiagInputCLM A)
      (offdiagInputCLM B)) := rfl

theorem continuous_offdiagDexpT {d : ℕ} :
    Continuous (fun A : OffDiagonalCoords d => offdiagDexpT A) := by
  have hL : Continuous (fun A : OffDiagonalCoords d => dexpLeftCLM (offdiagInputCLM A)) :=
    continuous_dexpLeftCLM.comp offdiagInputCLM.continuous
  have hR : Continuous (fun A : OffDiagonalCoords d =>
      (dexpLeftCLM (offdiagInputCLM A)).comp offdiagInputCLM) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.comp (hL.prodMk continuous_const)
  exact (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.comp (continuous_const.prodMk hR)

noncomputable instance instMeasurableSpaceOffdiagDexpT (d : ℕ) :
    MeasurableSpace (OffDiagonalCoords d →L[ℝ] OffDiagonalCoords d) :=
  ContinuousLinearMap.instMeasurableSpace

noncomputable instance instBorelSpaceOffdiagDexpT (d : ℕ) :
    BorelSpace (OffDiagonalCoords d →L[ℝ] OffDiagonalCoords d) :=
  ContinuousLinearMap.instBorelSpace

theorem measurable_offdiagDexpT {d : ℕ} :
    Measurable (fun A : OffDiagonalCoords d => offdiagDexpT A) :=
  continuous_offdiagDexpT.measurable

@[simp] theorem offdiagDexpT_zero {d : ℕ} :
    offdiagDexpT (0 : OffDiagonalCoords d) = 1 := by
  apply ContinuousLinearMap.ext
  intro B
  simp [offdiagDexpT_apply]

@[simp] theorem offdiagInputCLM_zero {d : ℕ} :
    offdiagInputCLM (0 : OffDiagonalCoords d) = 0 := map_zero _

@[simp] theorem offdiagInputCLM_two (A : OffDiagonalCoords 2) :
    offdiagInputCLM A = d2A (offdiagComplexLinearEquiv A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [offdiagInputCLM_apply, d2A, offdiagComplexLinearEquiv_apply, d2UpperPair] ; ring

@[simp] theorem offdiagComplexLinearEquiv_offdiagProjectionCLM_two (M : CMatrix 2) :
    offdiagComplexLinearEquiv (offdiagProjectionCLM M) = M 0 1 := by
  rw [offdiagComplexLinearEquiv_apply]
  simp [offdiagProjectionCLM_apply, d2UpperPair]

private theorem d2_expSeries_even_of_sq_eq_neg {M : CMatrix 2} {r : ℝ}
    (hM : M ^ 2 = -(r ^ 2) • (1 : CMatrix 2)) (n : ℕ) :
    NormedSpace.expSeries ℝ (CMatrix 2) (2 * n) (fun _ => M) =
      (((-1 : ℝ) ^ n * r ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) • (1 : CMatrix 2)) := by
  rw [NormedSpace.expSeries_apply_eq, pow_mul, hM]
  simp only [smul_pow, one_pow, smul_smul]
  congr 1
  rw [neg_pow, pow_mul]
  ring

private theorem d2_expSeries_odd_of_sq_eq_neg {M : CMatrix 2} {r : ℝ}
    (hM : M ^ 2 = -(r ^ 2) • (1 : CMatrix 2)) (hr : r ≠ 0) (n : ℕ) :
    NormedSpace.expSeries ℝ (CMatrix 2) (2 * n + 1) (fun _ => M) =
      ((((-1 : ℝ) ^ n * r ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) / r) • M) := by
  rw [NormedSpace.expSeries_apply_eq, pow_succ, pow_mul, hM]
  simp only [smul_pow, one_pow]
  rw [neg_pow, ← pow_mul, smul_mul_assoc, one_mul, smul_smul]
  congr 1
  field_simp [hr]
  ring

private theorem d2_exp_of_sq_eq_neg {M : CMatrix 2} {r : ℝ}
    (hM : M ^ 2 = -(r ^ 2) • (1 : CMatrix 2)) (hr : r ≠ 0) :
    NormedSpace.exp M = Real.cos r • (1 : CMatrix 2) +
      (Real.sin r / r) • M := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine HasSum.tsum_eq ?_
  simp_rw [← NormedSpace.expSeries_apply_eq]
  apply HasSum.even_add_odd
  · have hc := (Real.hasSum_cos r).smul_const (1 : CMatrix 2)
    convert hc using 1
    ext n : 1
    rw [d2_expSeries_even_of_sq_eq_neg hM]
  · have hs := ((Real.hasSum_sin r).div_const r).smul_const M
    convert hs using 1
    ext n : 1
    rw [d2_expSeries_odd_of_sq_eq_neg hM hr]

private def d2RadialE : CMatrix 2 := !![0, 1; -1, 0]
private def d2RadialF : CMatrix 2 := !![0, Complex.I; Complex.I, 0]

private theorem d2RadialE_eq_d2A_one : d2RadialE = d2A 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d2RadialE, d2A]

private theorem d2RadialF_eq_d2A_I : d2RadialF = d2A Complex.I := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d2RadialF, d2A]

private theorem d2_radial_affine_sq (r s : ℝ) :
    (r • d2RadialE + s • d2RadialF) ^ 2 =
      -(Real.sqrt (r ^ 2 + s ^ 2) ^ 2) • (1 : CMatrix 2) := by
  rw [Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + s ^ 2)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2RadialE, d2RadialF, Matrix.mul_apply, Fin.sum_univ_two, pow_two,
      Complex.real_smul] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem d2_exp_radial_affine (r s : ℝ)
    (hr : Real.sqrt (r ^ 2 + s ^ 2) ≠ 0) :
    NormedSpace.exp (r • d2RadialE + s • d2RadialF) =
      Real.cos (Real.sqrt (r ^ 2 + s ^ 2)) • (1 : CMatrix 2) +
        (Real.sin (Real.sqrt (r ^ 2 + s ^ 2)) / Real.sqrt (r ^ 2 + s ^ 2)) •
          (r • d2RadialE + s • d2RadialF) :=
  d2_exp_of_sq_eq_neg (d2_radial_affine_sq r s) hr

private theorem d2_exp_radial_E (x : ℝ) (hx : x ≠ 0) :
    NormedSpace.exp (x • d2RadialE) = Real.cos x • (1 : CMatrix 2) +
      (Real.sin x / x) • (x • d2RadialE) := by
  have hsq : (x • d2RadialE) ^ 2 = -(x ^ 2) • (1 : CMatrix 2) := by
    have h := d2_radial_affine_sq x 0
    rw [show x ^ 2 + (0 : ℝ) ^ 2 = x ^ 2 by ring,
      Real.sq_sqrt (sq_nonneg x)] at h
    simpa using h
  simpa using d2_exp_of_sq_eq_neg hsq hx

private theorem d2_hasDerivAt_sin_div (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.sin y / y)
      ((Real.cos x * x - Real.sin x) / x ^ 2) x := by
  convert! (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx using 1 ; simp [id_eq]

private abbrev d2HasDerivAt (f : ℝ → CMatrix 2) (f' : CMatrix 2) (x : ℝ) : Prop :=
  @HasDerivAt ℝ _ (CMatrix 2) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
    Matrix.frobeniusNormedSpace.toModule PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (by infer_instance) f f' x

private theorem d2_fderiv_exp_radial_E {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (r • d2RadialE) d2RadialE =
      NormedSpace.exp (r • d2RadialE) * d2RadialE := by
  have h₁ : HasLineDerivAt ℝ (fun M : CMatrix 2 => NormedSpace.exp M)
      (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (r • d2RadialE) d2RadialE)
      (r • d2RadialE) d2RadialE :=
    ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (r • d2RadialE)).hasFDerivAt.hasLineDerivAt d2RadialE
  have hm : d2HasDerivAt (fun x : ℝ => x • d2RadialE) d2RadialE r := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const d2RadialE
  have htotal : d2HasDerivAt
      (fun x : ℝ => Real.cos x • (1 : CMatrix 2) + (Real.sin x / x) • (x • d2RadialE))
      ((-Real.sin r) • (1 : CMatrix 2) +
        ((Real.sin r / r) • d2RadialE +
          ((Real.cos r * r - Real.sin r) / r ^ 2) • (r • d2RadialE))) r :=
    ((Real.hasDerivAt_cos r).smul_const (1 : CMatrix 2)).add
      ((d2_hasDerivAt_sin_div r hr.ne').smul hm)
  have hvalue : (-Real.sin r) • (1 : CMatrix 2) +
      ((Real.sin r / r) • d2RadialE +
        ((Real.cos r * r - Real.sin r) / r ^ 2) • (r • d2RadialE)) =
      NormedSpace.exp (r • d2RadialE) * d2RadialE := by
    rw [d2_exp_radial_E r hr.ne']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d2RadialE, Matrix.mul_apply, Fin.sum_univ_two, pow_two,
        Complex.real_smul] <;> field_simp [hr.ne'] <;> ring
  have hformula : d2HasDerivAt
      (fun x : ℝ => Real.cos x • (1 : CMatrix 2) + (Real.sin x / x) • (x • d2RadialE))
      (NormedSpace.exp (r • d2RadialE) * d2RadialE) r := by
    rw [← hvalue]
    exact htotal
  have hexp : d2HasDerivAt (fun x : ℝ => NormedSpace.exp (x • d2RadialE))
      (NormedSpace.exp (r • d2RadialE) * d2RadialE) r := by
    apply hformula.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hr.ne'] with x hx
    exact d2_exp_radial_E x hx
  have h₂ : HasLineDerivAt ℝ (fun M : CMatrix 2 => NormedSpace.exp M)
      (NormedSpace.exp (r • d2RadialE) * d2RadialE) (r • d2RadialE) d2RadialE := by
    change d2HasDerivAt (fun t : ℝ => NormedSpace.exp (r • d2RadialE + t • d2RadialE))
      (NormedSpace.exp (r • d2RadialE) * d2RadialE) 0
    apply (HasDerivAt.comp_const_add r 0 (by simpa only [add_zero] using hexp)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t => by
      change NormedSpace.exp (r • d2RadialE + t • d2RadialE) =
        NormedSpace.exp ((r + t) • d2RadialE)
      rw [add_smul])
  exact h₁.unique h₂

private theorem d2_fderiv_exp_radial_F {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (r • d2RadialE) d2RadialF =
      (Real.sin r / r) • d2RadialF := by
  let ρ : ℝ → ℝ := fun s => Real.sqrt (r ^ 2 + s ^ 2)
  have hρ0 : ρ 0 = r := by simp [ρ, Real.sqrt_sq hr.le]
  have h₁ : HasLineDerivAt ℝ (fun M : CMatrix 2 => NormedSpace.exp M)
      (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (r • d2RadialE) d2RadialF)
      (r • d2RadialE) d2RadialF :=
    ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (r • d2RadialE)).hasFDerivAt.hasLineDerivAt d2RadialF
  have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
  have hq : HasDerivAt (fun s : ℝ => r ^ 2 + s ^ 2) 0 0 := by
    convert! (hasDerivAt_const 0 (r ^ 2)).add (hid.pow 2) using 1 ; simp
  have hρ : HasDerivAt ρ 0 0 := by
    simpa [ρ] using hq.sqrt (by positivity : r ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
  have hcos : HasDerivAt (fun s => Real.cos (ρ s)) 0 0 := by
    simpa using hρ.cos
  have hc : HasDerivAt (fun s => Real.sin (ρ s) / ρ s) 0 0 := by
    have houter := d2_hasDerivAt_sin_div (ρ 0) (by rw [hρ0]; exact hr.ne')
    simpa [Function.comp_def] using houter.comp 0 hρ
  have hm : d2HasDerivAt (fun s : ℝ => r • d2RadialE + s • d2RadialF) d2RadialF 0 := by
    convert! (hasDerivAt_const 0 (r • d2RadialE)).add
      (hid.smul_const d2RadialF) using 1 ; simp
  have htotal : d2HasDerivAt
      (fun s => Real.cos (ρ s) • (1 : CMatrix 2) +
        (Real.sin (ρ s) / ρ s) • (r • d2RadialE + s • d2RadialF))
      ((0 : ℝ) • (1 : CMatrix 2) +
        ((Real.sin (ρ 0) / ρ 0) • d2RadialF +
          (0 : ℝ) • (r • d2RadialE + (0 : ℝ) • d2RadialF))) 0 :=
    (hcos.smul_const (1 : CMatrix 2)).add (hc.smul hm)
  have hformula : d2HasDerivAt
      (fun s => Real.cos (ρ s) • (1 : CMatrix 2) +
        (Real.sin (ρ s) / ρ s) • (r • d2RadialE + s • d2RadialF))
      ((Real.sin r / r) • d2RadialF) 0 := by
    simpa [hρ0] using htotal
  have hexp : d2HasDerivAt (fun s : ℝ => NormedSpace.exp (r • d2RadialE + s • d2RadialF))
      ((Real.sin r / r) • d2RadialF) 0 := by
    apply hformula.congr_of_eventuallyEq
    filter_upwards [] with s
    have hpos : 0 < r ^ 2 + s ^ 2 := by nlinarith [sq_pos_of_pos hr]
    have hρne : Real.sqrt (r ^ 2 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    exact d2_exp_radial_affine r s hρne
  exact h₁.unique hexp

private theorem d2_dexpLeft_radial_E {r : ℝ} (hr : 0 < r) :
    dexpLeftCLM (r • d2RadialE) d2RadialE = d2RadialE := by
  rw [dexpLeftCLM_apply, d2_fderiv_exp_radial_E hr, ← Matrix.mul_assoc]
  have hcomm : Commute (-(r • d2RadialE)) (r • d2RadialE) :=
    (Commute.refl (r • d2RadialE)).neg_left
  have hprod : NormedSpace.exp (-(r • d2RadialE)) * NormedSpace.exp (r • d2RadialE) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm]
    simp
  rw [hprod, one_mul]

private theorem d2_offdiagProjection_dexpLeft_radial_F {r : ℝ} (hr : 0 < r) :
    offdiagProjectionCLM (dexpLeftCLM (r • d2RadialE) d2RadialF) =
      sinc₂ r • offdiagProjectionCLM d2RadialF := by
  apply offdiagComplexLinearEquiv.injective
  rw [map_smul, offdiagComplexLinearEquiv_offdiagProjectionCLM_two,
    offdiagComplexLinearEquiv_offdiagProjectionCLM_two,
    dexpLeftCLM_apply, d2_fderiv_exp_radial_F hr]
  have hexpNeg : NormedSpace.exp (-(r • d2RadialE)) = Real.cos r • (1 : CMatrix 2) +
      (Real.sin r / r) • (-(r • d2RadialE)) := by
    have h := d2_exp_radial_E (-r) (neg_ne_zero.mpr hr.ne')
    rw [Real.cos_neg, Real.sin_neg,
      show -Real.sin r / -r = Real.sin r / r by field_simp [hr.ne']] at h
    simpa only [neg_smul] using h
  rw [hexpNeg]
  simp [d2RadialE, d2RadialF, Matrix.mul_apply, Fin.sum_univ_two,
    sinc₂_of_ne_zero hr.ne', Complex.real_smul, Real.sin_two_mul]
  field_simp [hr.ne']

@[simp] private theorem offdiagProjectionCLM_d2A (z : ℂ) :
    offdiagProjectionCLM (d2A z) = offdiagComplexLinearEquiv.symm z := by
  have h := offdiagProjectionCLM_offdiagInputCLM (offdiagComplexLinearEquiv.symm z)
  rw [offdiagInputCLM_two, offdiagComplexLinearEquiv.apply_symm_apply] at h
  exact h

private noncomputable def d2ConjCLM (U : MatrixUnitary 2) : CMatrix 2 →L[ℝ] CMatrix 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (U : CMatrix 2) * M * star (U : CMatrix 2)
      map_add' := by
        intro M N
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c M
        simp }

@[simp] private theorem d2ConjCLM_apply (U : MatrixUnitary 2) (M : CMatrix 2) :
    d2ConjCLM U M = (U : CMatrix 2) * M * star (U : CMatrix 2) := rfl

private theorem d2_exp_conj (U : MatrixUnitary 2) (M : CMatrix 2) :
    NormedSpace.exp (d2ConjCLM U M) = d2ConjCLM U (NormedSpace.exp M) := by
  change NormedSpace.exp ((U : CMatrix 2) * M * star (U : CMatrix 2)) =
    (U : CMatrix 2) * NormedSpace.exp M * star (U : CMatrix 2)
  simpa only [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply,
    ← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Matrix.exp_units_conj (Unitary.toUnits U) M

private theorem d2_fderiv_exp_conj (U : MatrixUnitary 2) (A B : CMatrix 2) :
    fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (d2ConjCLM U A) (d2ConjCLM U B) =
      d2ConjCLM U (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B) := by
  have hleft : HasFDerivAt (fun M : CMatrix 2 => NormedSpace.exp (d2ConjCLM U M))
      ((fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (d2ConjCLM U A)).comp
        (d2ConjCLM U)) A :=
    ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (d2ConjCLM U A)).hasFDerivAt.comp A (d2ConjCLM U).hasFDerivAt
  have hright : HasFDerivAt (fun M : CMatrix 2 => NormedSpace.exp (d2ConjCLM U M))
      ((d2ConjCLM U).comp (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A)) A := by
    have h := (d2ConjCLM U).hasFDerivAt.comp A
      ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero A).hasFDerivAt
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun M => d2_exp_conj U M)
  have heq := hleft.unique hright
  exact congrArg (fun L : CMatrix 2 →L[ℝ] CMatrix 2 => L B) heq

private theorem d2_dexpLeft_conj (U : MatrixUnitary 2) (A B : CMatrix 2) :
    dexpLeftCLM (d2ConjCLM U A) (d2ConjCLM U B) =
      d2ConjCLM U (dexpLeftCLM A B) := by
  rw [dexpLeftCLM_apply, dexpLeftCLM_apply, d2_fderiv_exp_conj]
  change NormedSpace.exp (-((U : CMatrix 2) * A * star (U : CMatrix 2))) *
      ((U : CMatrix 2) * fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B *
        star (U : CMatrix 2)) =
    (U : CMatrix 2) * (NormedSpace.exp (-A) *
      fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B) * star (U : CMatrix 2)
  have hExp : NormedSpace.exp (-((U : CMatrix 2) * A * star (U : CMatrix 2))) =
      (U : CMatrix 2) * NormedSpace.exp (-A) * star (U : CMatrix 2) := by
    have h := d2_exp_conj U (-A)
    change NormedSpace.exp ((U : CMatrix 2) * (-A) * star (U : CMatrix 2)) =
      (U : CMatrix 2) * NormedSpace.exp (-A) * star (U : CMatrix 2) at h
    simpa [Matrix.mul_neg, Matrix.neg_mul] using h
  rw [hExp]
  noncomm_ring
  simp only [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

private noncomputable def d2PhaseUnitary (u : Circle) : MatrixUnitary 2 :=
  diagonalPhaseMatrix ![u, 1]

private theorem d2ConjCLM_phase_E (u : Circle) (r : ℝ) :
    d2ConjCLM (d2PhaseUnitary u) (r • d2RadialE) = d2A ((r : ℂ) * (u : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2ConjCLM_apply, d2PhaseUnitary, diagonalPhaseMatrix_coe,
      d2RadialE, d2A, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, RCLike.star_def, Complex.real_smul] ; ring

private theorem d2ConjCLM_phase_F (u : Circle) :
    d2ConjCLM (d2PhaseUnitary u) d2RadialF = d2A ((u : ℂ) * Complex.I) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2ConjCLM_apply, d2PhaseUnitary, diagonalPhaseMatrix_coe,
      d2RadialF, d2A, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, RCLike.star_def] ; ring

private theorem d2Projection_conj_phase (u : Circle) (M : CMatrix 2) :
    offdiagProjectionCLM (d2ConjCLM (d2PhaseUnitary u) M) =
      offdiagComplexLinearEquiv.symm
        ((u : ℂ) * offdiagComplexLinearEquiv (offdiagProjectionCLM M)) := by
  apply offdiagComplexLinearEquiv.injective
  rw [offdiagComplexLinearEquiv.apply_symm_apply,
    offdiagComplexLinearEquiv_offdiagProjectionCLM_two,
    offdiagComplexLinearEquiv_offdiagProjectionCLM_two]
  simp [d2ConjCLM_apply, d2PhaseUnitary, diagonalPhaseMatrix_coe,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

private theorem d2_offdiagDexpT_phase_u (u : Circle) {r : ℝ} (hr : 0 < r) :
    offdiagDexpT (offdiagComplexLinearEquiv.symm ((r : ℂ) * (u : ℂ)))
      (offdiagComplexLinearEquiv.symm (u : ℂ)) = offdiagComplexLinearEquiv.symm (u : ℂ) := by
  have hphaseR : d2ConjCLM (d2PhaseUnitary u) (r • d2RadialE) =
      d2A ((r : ℂ) * (u : ℂ)) := d2ConjCLM_phase_E u r
  have hphase1 : d2ConjCLM (d2PhaseUnitary u) d2RadialE = d2A (u : ℂ) := by
    simpa using d2ConjCLM_phase_E u 1
  apply offdiagComplexLinearEquiv.injective
  rw [offdiagDexpT_apply, offdiagInputCLM_two, offdiagInputCLM_two,
    offdiagComplexLinearEquiv.apply_symm_apply, offdiagComplexLinearEquiv.apply_symm_apply,
    ← hphaseR, ← hphase1, d2_dexpLeft_conj, d2_dexpLeft_radial_E hr,
    hphase1, offdiagProjectionCLM_d2A, offdiagComplexLinearEquiv.apply_symm_apply]

private theorem d2_offdiagDexpT_phase_uI (u : Circle) {r : ℝ} (hr : 0 < r) :
    offdiagDexpT (offdiagComplexLinearEquiv.symm ((r : ℂ) * (u : ℂ)))
      (offdiagComplexLinearEquiv.symm ((u : ℂ) * Complex.I)) =
        sinc₂ r • offdiagComplexLinearEquiv.symm ((u : ℂ) * Complex.I) := by
  have hphaseR : d2ConjCLM (d2PhaseUnitary u) (r • d2RadialE) =
      d2A ((r : ℂ) * (u : ℂ)) := d2ConjCLM_phase_E u r
  have hphaseF := d2ConjCLM_phase_F u
  apply offdiagComplexLinearEquiv.injective
  rw [offdiagDexpT_apply, offdiagInputCLM_two, offdiagInputCLM_two,
    offdiagComplexLinearEquiv.apply_symm_apply, offdiagComplexLinearEquiv.apply_symm_apply,
    ← hphaseR, ← hphaseF, d2_dexpLeft_conj, d2Projection_conj_phase,
    d2_offdiagProjection_dexpLeft_radial_F hr, map_smul,
    offdiagComplexLinearEquiv.apply_symm_apply,
    offdiagComplexLinearEquiv_offdiagProjectionCLM_two]
  simp [d2RadialF, Complex.real_smul, mul_comm]
  ring

private theorem d2_det_of_phase_basis {T : ℂ →ₗ[ℝ] ℂ} {u : ℂ} (hu : u ≠ 0) {s : ℝ}
    (huT : T u = u) (huIT : T (u * Complex.I) = s • (u * Complex.I)) :
    LinearMap.det T = s := by
  let e : ℂ ≃ₗ[ℝ] ℂ := (Units.mk0 u hu).mulLeftLinearEquiv ℝ ℂ
  let b : Module.Basis (Fin 2) ℝ ℂ := Complex.basisOneI.map e
  have hb0 : b 0 = u := by simp [b, e]
  have hb1 : b 1 = u * Complex.I := by simp [b, e]
  have he1 : e 1 = u := by simp [e]
  have heu : e.symm u = 1 := by rw [← he1, e.symm_apply_apply]
  have heI : e ((s : ℂ) * Complex.I) = (s : ℂ) * (u * Complex.I) := by
    simp [e, mul_comm, mul_left_comm]
  have hesI : e.symm ((s : ℂ) * (u * Complex.I)) = (s : ℂ) * Complex.I := by
    rw [← heI, e.symm_apply_apply]
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b T = !![1, 0; 0, s] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, b, hb0, hb1, huT, huIT, heu, hesI]
  rw [hm, Matrix.det_fin_two]
  norm_num

private noncomputable def d2ComplexDexpT (z : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  offdiagComplexLinearEquiv.toLinearEquiv.toLinearMap.comp
    ((offdiagDexpT (offdiagComplexLinearEquiv.symm z)).toLinearMap.comp
      offdiagComplexLinearEquiv.symm.toLinearEquiv.toLinearMap)

private theorem d2_det_offdiagDexpT_phase (u : Circle) {r : ℝ} (hr : 0 < r) :
    (offdiagDexpT (offdiagComplexLinearEquiv.symm ((r : ℂ) * (u : ℂ)))).det = sinc₂ r := by
  let z : ℂ := (r : ℂ) * (u : ℂ)
  let T : ℂ →ₗ[ℝ] ℂ := d2ComplexDexpT z
  have hu : (u : ℂ) ≠ 0 := by
    intro h
    have hn : Complex.normSq (u : ℂ) = 1 := by exact_mod_cast Circle.normSq_coe u
    rw [h] at hn
    norm_num at hn
  have h0 : T (u : ℂ) = (u : ℂ) := by
    change offdiagComplexLinearEquiv
      (offdiagDexpT (offdiagComplexLinearEquiv.symm z)
        (offdiagComplexLinearEquiv.symm (u : ℂ))) = (u : ℂ)
    rw [d2_offdiagDexpT_phase_u u hr, offdiagComplexLinearEquiv.apply_symm_apply]
  have h1 : T ((u : ℂ) * Complex.I) = sinc₂ r • ((u : ℂ) * Complex.I) := by
    change offdiagComplexLinearEquiv
      (offdiagDexpT (offdiagComplexLinearEquiv.symm z)
        (offdiagComplexLinearEquiv.symm ((u : ℂ) * Complex.I))) = _
    rw [d2_offdiagDexpT_phase_uI u hr, map_smul,
      offdiagComplexLinearEquiv.apply_symm_apply]
  have hdet : LinearMap.det T = sinc₂ r := d2_det_of_phase_basis hu h0 h1
  have hconj := LinearMap.det_conj
    (offdiagDexpT (offdiagComplexLinearEquiv.symm z)).toLinearMap
    offdiagComplexLinearEquiv.toLinearEquiv
  exact hconj.symm.trans hdet

noncomputable def d2PhaseOf (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by simp [hz])⟩

private theorem d2PhaseOf_mul_norm (z : ℂ) (hz : z ≠ 0) :
    (‖z‖ : ℂ) * (d2PhaseOf z hz : ℂ) = z := by
  change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

private theorem d2_det_offdiagDexpT_symm_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    (offdiagDexpT (offdiagComplexLinearEquiv.symm z)).det = sinc₂ ‖z‖ := by
  have h := d2_det_offdiagDexpT_phase (d2PhaseOf z hz) (norm_pos_iff.mpr hz)
  simpa only [d2PhaseOf_mul_norm z hz] using h

theorem d2_det_offdiagDexpT_symm (z : ℂ) :
    (offdiagDexpT (offdiagComplexLinearEquiv.symm z)).det = sinc₂ ‖z‖ := by
  let f : ℂ → ℝ := fun z => (offdiagDexpT (offdiagComplexLinearEquiv.symm z)).det
  let g : ℂ → ℝ := fun z => sinc₂ ‖z‖
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp
    (continuous_offdiagDexpT.comp offdiagComplexLinearEquiv.symm.continuous)
  have hg : Continuous g := continuous_sinc₂.comp continuous_norm
  have heq : Set.EqOn f g ({0}ᶜ : Set ℂ) := by
    intro z hz
    exact d2_det_offdiagDexpT_symm_of_ne_zero (by simpa using hz)
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0) hf hg heq) z

theorem d2_det_offdiagDexpT (A : OffDiagonalCoords 2) :
    (offdiagDexpT A).det = sinc₂ ‖offdiagComplexLinearEquiv A‖ := by
  have h := d2_det_offdiagDexpT_symm (offdiagComplexLinearEquiv A)
  rw [offdiagComplexLinearEquiv.symm_apply_apply] at h
  exact h

def E_z : Set ℂ := Metric.ball 0 (Real.pi / 4)

def O_z : Set (OffDiagonalCoords 2) := offdiagComplexLinearEquiv.symm '' E_z

theorem sinc₂_pos_of_mem_O_z {A : OffDiagonalCoords 2} (hA : A ∈ O_z) :
    0 < sinc₂ ‖offdiagComplexLinearEquiv A‖ := by
  obtain ⟨z, hz, rfl⟩ := hA
  rw [offdiagComplexLinearEquiv.apply_symm_apply, sinc₂_eq_real_sinc]
  apply Real.sinc_pos
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ‖z‖)]
  have hzlt : ‖z‖ < Real.pi / 4 := by
    simpa [E_z, Metric.mem_ball, dist_zero_right] using hz
  nlinarith [Real.pi_pos]

theorem d2_det_offdiagDexpT_pos {A : OffDiagonalCoords 2} (hA : A ∈ O_z) :
    0 < (offdiagDexpT A).det := by
  rw [d2_det_offdiagDexpT]
  exact sinc₂_pos_of_mem_O_z hA

def E_y : Set ℝ := Set.Ioo (2 / 3) (6 / 7)

def E_t : Set ℝ := Set.Ioo 1 2

theorem d2_radialTestIntegral_pos :
    0 < ∫⁻ t in E_t, ENNReal.ofReal (t ^ 3 * Real.exp (-t / 2)) := by
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ 3 * Real.exp (-t / 2))) := by
    fun_prop
  rw [setLIntegral_pos_iff hmeas]
  have hEne : E_t.Nonempty := ⟨3 / 2, by norm_num [E_t]⟩
  have hEopen : IsOpen E_t := by rw [E_t]; exact isOpen_Ioo
  have hpos : 0 < (volume : Measure ℝ) E_t := IsOpen.measure_pos volume hEopen hEne
  apply hpos.trans_le
  apply measure_mono
  intro t ht
  refine ⟨?_, ht⟩
  have ht0 : 0 < t := by linarith [ht.1]
  exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos ht0 3) (Real.exp_pos _))).ne'

theorem d2_radialTestIntegral_lt_top :
    (∫⁻ t in E_t, ENNReal.ofReal (t ^ 3 * Real.exp (-t / 2))) < ∞ := by
  have hcont : Continuous (fun t : ℝ => t ^ 3 * Real.exp (-t / 2)) := by fun_prop
  have hint : IntegrableOn (fun t : ℝ => t ^ 3 * Real.exp (-t / 2))
      (Set.Icc (1 : ℝ) 2) := hcont.integrableOn_Icc
  have hint' : IntegrableOn (fun t : ℝ => t ^ 3 * Real.exp (-t / 2)) E_t := by
    apply hint.mono_set
    simpa [E_t] using (Set.Ioo_subset_Icc_self : Set.Ioo (1 : ℝ) 2 ⊆ Set.Icc 1 2)
  exact hint'.setLIntegral_lt_top

theorem E_z_nonempty : E_z.Nonempty := by
  exact ⟨0, Metric.mem_ball_self (by positivity : 0 < Real.pi / 4)⟩

theorem isOpen_E_z : IsOpen E_z := Metric.isOpen_ball

theorem O_z_nonempty : O_z.Nonempty := E_z_nonempty.image _

theorem isOpen_O_z : IsOpen O_z := by
  exact offdiagComplexLinearEquiv.symm.toHomeomorph.isOpenMap E_z isOpen_E_z

theorem O_z_volume_lt_top : (volume : Measure (OffDiagonalCoords 2)) O_z < ∞ := by
  have hOz : O_z = Metric.ball 0 (Real.pi / 4) := by
    ext A
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, offdiagComplexLinearEquiv.symm.norm_map]
      simpa [E_z, Metric.mem_ball, dist_eq_norm] using hz
    · intro hA
      refine ⟨offdiagComplexLinearEquiv A, ?_, offdiagComplexLinearEquiv.symm_apply_apply A⟩
      rw [E_z, Metric.mem_ball, dist_zero_right, offdiagComplexLinearEquiv.norm_map]
      simpa [Metric.mem_ball, dist_eq_norm] using hA
  rw [hOz]
  exact measure_ball_lt_top

theorem three_quarters_mem_E_y : (3 / 4 : ℝ) ∈ E_y := by norm_num [E_y]

theorem five_sixths_mem_E_y : (5 / 6 : ℝ) ∈ E_y := by norm_num [E_y]

theorem d2Sphere_normSq (q : CSphere 2) :
    Complex.normSq (q.1 0) + Complex.normSq (q.1 1) = 1 := by
  have hq : ‖(q.1 : CVector 2)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.2
  have h := EuclideanSpace.norm_sq_eq (q.1 : CVector 2)
  rw [hq, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm] at h
  norm_num at h
  exact h.symm

set_option linter.unnecessarySimpa false in
def d2SU (q : CSphere 2) : MatrixUnitary 2 :=
  ⟨!![q.1 0, -(starRingEnd ℂ) (q.1 1); q.1 1, (starRingEnd ℂ) (q.1 0)], by
    rw [Unitary.mem_iff]
    have h := d2Sphere_normSq q
    have hC : (starRingEnd ℂ) (q.1 0) * q.1 0 +
        (starRingEnd ℂ) (q.1 1) * q.1 1 = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
      exact_mod_cast h
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, RCLike.star_def] <;>
      simpa [mul_comm, add_comm] using hC⟩

@[simp] theorem d2SU_coe (q : CSphere 2) :
    (d2SU q : CMatrix 2) =
      !![q.1 0, -(starRingEnd ℂ) (q.1 1); q.1 1, (starRingEnd ℂ) (q.1 0)] := rfl

@[simp] theorem d2SU_det (q : CSphere 2) : (d2SU q : CMatrix 2).det = 1 := by
  rw [d2SU_coe, Matrix.det_fin_two]
  change q.1 0 * (starRingEnd ℂ) (q.1 0) -
    (-(starRingEnd ℂ) (q.1 1)) * q.1 1 = 1
  have h := d2Sphere_normSq q
  have hC : (starRingEnd ℂ) (q.1 0) * q.1 0 +
      (starRingEnd ℂ) (q.1 1) * q.1 1 = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h
  linear_combination hC

noncomputable def d2UnitaryTriv (p : CSphere 2 × Circle) : MatrixUnitary 2 :=
  d2SU p.1 * diagonalPhaseMatrix ![1, p.2]

@[simp] theorem d2UnitaryTriv_coe (q : CSphere 2) (s : Circle) :
    (d2UnitaryTriv (q, s) : CMatrix 2) =
      !![q.1 0, -(starRingEnd ℂ) (q.1 1) * (s : ℂ);
        q.1 1, (starRingEnd ℂ) (q.1 0) * (s : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2UnitaryTriv, Matrix.mul_apply, diagonalPhaseMatrix_coe,
      Matrix.diagonal_apply]

@[simp] theorem d2UnitaryTriv_det (q : CSphere 2) (s : Circle) :
    (d2UnitaryTriv (q, s) : CMatrix 2).det = (s : ℂ) := by
  rw [d2UnitaryTriv, Submonoid.coe_mul, Matrix.det_mul, d2SU_det, one_mul,
    diagonalPhaseMatrix_coe, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

noncomputable def d2FirstColumn (U : MatrixUnitary 2) : CSphere 2 := by
  refine ⟨WithLp.toLp 2 (fun i => (U : CMatrix 2) i 0), ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have h := congrFun (congrFun (Unitary.coe_star_mul_self U) 0) 0
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq, RCLike.star_def] at h
  have hreal : Complex.normSq ((U : CMatrix 2) 0 0) +
      Complex.normSq ((U : CMatrix 2) 1 0) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at h
    exact_mod_cast h
  have hsq : ‖WithLp.toLp 2 (fun i => (U : CMatrix 2) i 0)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(U : CMatrix 2) 0 0‖ ^ 2 + ‖(U : CMatrix 2) 1 0‖ ^ 2 = 1
    rw [Complex.sq_norm, Complex.sq_norm]
    exact hreal
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => (U : CMatrix 2) i 0))]

@[simp] theorem d2FirstColumn_apply (U : MatrixUnitary 2) (i : Fin 2) :
    (d2FirstColumn U).1 i = (U : CMatrix 2) i 0 := rfl

noncomputable def d2Det (U : MatrixUnitary 2) : Circle :=
  ⟨(U : CMatrix 2).det, mem_sphere_zero_iff_norm.mpr (by
    have h := Matrix.det_of_mem_unitary U.property
    rw [Unitary.mem_iff] at h
    have hnorm : Complex.normSq (U : CMatrix 2).det = 1 := by
      have h' : (starRingEnd ℂ) (U : CMatrix 2).det * (U : CMatrix 2).det = 1 := by
        simpa only [RCLike.star_def] using h.1
      rw [← Complex.normSq_eq_conj_mul_self] at h'
      exact_mod_cast h'
    rw [Complex.normSq_eq_norm_sq] at hnorm
    nlinarith [norm_nonneg (U : CMatrix 2).det])⟩

@[simp] theorem d2Det_coe (U : MatrixUnitary 2) : (d2Det U : ℂ) = (U : CMatrix 2).det := rfl

@[simp] theorem d2Det_mul (U V : MatrixUnitary 2) : d2Det (U * V) = d2Det U * d2Det V := by
  apply Circle.ext
  simp [Submonoid.coe_mul, Matrix.det_mul]

@[simp] theorem d2Det_d2UnitaryTriv (q : CSphere 2) (s : Circle) :
    d2Det (d2UnitaryTriv (q, s)) = s := by
  apply Circle.ext
  exact d2UnitaryTriv_det q s

@[simp] theorem d2FirstColumn_d2UnitaryTriv (q : CSphere 2) (s : Circle) :
    d2FirstColumn (d2UnitaryTriv (q, s)) = q := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  change (d2UnitaryTriv (q, s) : CMatrix 2) i 0 = q.1 i
  fin_cases i <;> simp [d2UnitaryTriv_coe]

theorem d2_secondColumn (U : MatrixUnitary 2) :
    (U : CMatrix 2) 0 1 = -(d2Det U : ℂ) * (starRingEnd ℂ) ((U : CMatrix 2) 1 0) ∧
      (U : CMatrix 2) 1 1 = (d2Det U : ℂ) * (starRingEnd ℂ) ((U : CMatrix 2) 0 0) := by
  have h00 := congrFun (congrFun (Unitary.coe_star_mul_self U) 0) 0
  have h01 := congrFun (congrFun (Unitary.coe_star_mul_self U) 0) 1
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq, RCLike.star_def] at h00 h01
  norm_num [Matrix.one_apply] at h01
  have hC : (U : CMatrix 2) 0 0 * (starRingEnd ℂ) ((U : CMatrix 2) 0 0) +
      (U : CMatrix 2) 1 0 * (starRingEnd ℂ) ((U : CMatrix 2) 1 0) = 1 := by
    simpa [mul_comm] using h00
  change (U : CMatrix 2) 0 1 = -(U : CMatrix 2).det *
      (starRingEnd ℂ) ((U : CMatrix 2) 1 0) ∧
    (U : CMatrix 2) 1 1 = (U : CMatrix 2).det *
      (starRingEnd ℂ) ((U : CMatrix 2) 0 0)
  rw [Matrix.det_fin_two]
  constructor
  · linear_combination (-(U : CMatrix 2) 0 1) * hC + (U : CMatrix 2) 0 0 * h01
  · linear_combination (-(U : CMatrix 2) 1 1) * hC + (U : CMatrix 2) 1 0 * h01

@[simp] theorem d2UnitaryTriv_firstColumn_det (U : MatrixUnitary 2) :
    d2UnitaryTriv (d2FirstColumn U, d2Det U) = U := by
  apply Subtype.ext
  rw [d2UnitaryTriv_coe]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · simpa [mul_comm] using (d2_secondColumn U).1.symm
  · rfl
  · simpa [mul_comm] using (d2_secondColumn U).2.symm

theorem d2UnitaryTriv_injective : Function.Injective d2UnitaryTriv := by
  rintro ⟨q, s⟩ ⟨r, t⟩ h
  have hq := congrArg d2FirstColumn h
  have hs := congrArg d2Det h
  simp only [d2FirstColumn_d2UnitaryTriv, d2Det_d2UnitaryTriv] at hq hs
  exact Prod.ext hq hs

theorem d2UnitaryTriv_surjective : Function.Surjective d2UnitaryTriv := by
  intro U
  exact ⟨(d2FirstColumn U, d2Det U), d2UnitaryTriv_firstColumn_det U⟩

theorem continuous_d2UnitaryTriv : Continuous d2UnitaryTriv := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [d2UnitaryTriv, d2SU, diagonalPhaseMatrix] <;>
    fun_prop

noncomputable def d2UnitaryTrivEquiv : (CSphere 2 × Circle) ≃ᵐ MatrixUnitary 2 :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective d2UnitaryTriv ⟨d2UnitaryTriv_injective, d2UnitaryTriv_surjective⟩)
    continuous_d2UnitaryTriv).toMeasurableEquiv

@[simp] theorem d2UnitaryTrivEquiv_apply (p : CSphere 2 × Circle) :
    d2UnitaryTrivEquiv p = d2UnitaryTriv p := rfl

@[simp] theorem d2UnitaryTrivEquiv_symm_apply (U : MatrixUnitary 2) :
    d2UnitaryTrivEquiv.symm U = (d2FirstColumn U, d2Det U) := by
  apply d2UnitaryTrivEquiv.injective
  rw [d2UnitaryTrivEquiv.apply_symm_apply, d2UnitaryTrivEquiv_apply,
    d2UnitaryTriv_firstColumn_det]

noncomputable def diagonalPhaseEval : DiagonalPhase 1 ≃* Circle :=
  MulEquiv.piUnique (fun _ : Fin 1 => Circle)

@[simp] theorem diagonalPhaseEval_apply (s : DiagonalPhase 1) : diagonalPhaseEval s = s 0 := rfl

theorem continuous_diagonalPhaseEval : Continuous diagonalPhaseEval := by
  exact continuous_apply 0

theorem continuous_diagonalPhaseEval_symm : Continuous diagonalPhaseEval.symm := by
  change Continuous (fun z : Circle => fun _ : Fin 1 => z)
  fun_prop

noncomputable def diagonalPhaseEvalMeasurableEquiv : DiagonalPhase 1 ≃ᵐ Circle :=
  { diagonalPhaseEval.toEquiv with
    measurable_toFun := continuous_diagonalPhaseEval.measurable
    measurable_invFun := continuous_diagonalPhaseEval_symm.measurable }

noncomputable def circleHaar : Measure Circle :=
  Measure.map (fun s : DiagonalPhase 1 => s 0) (diagonalPhaseHaar 1)

theorem circleHaar_univ : circleHaar Set.univ = 1 := by
  rw [circleHaar, Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ,
    Set.preimage_univ, diagonalPhaseHaar_univ]

noncomputable instance instIsProbabilityMeasureCircleHaar : IsProbabilityMeasure circleHaar where
  measure_univ := circleHaar_univ

noncomputable instance instIsHaarMeasureCircleHaar : Measure.IsHaarMeasure circleHaar := by
  have h := diagonalPhaseEval.isHaarMeasure_map (diagonalPhaseHaar 1)
    continuous_diagonalPhaseEval continuous_diagonalPhaseEval_symm
  unfold circleHaar
  rw [show (fun s : DiagonalPhase 1 => s 0) = diagonalPhaseEval from
    funext (fun s => (diagonalPhaseEval_apply s).symm)]
  exact h

theorem circleHaar_map_mul_left (z : Circle) :
    Measure.map (z * ·) circleHaar = circleHaar := by
  exact map_mul_left_eq_self circleHaar z

theorem circleHaar_map_mul_right (z : Circle) :
    Measure.map (· * z) circleHaar = circleHaar := by
  simpa only [mul_comm] using circleHaar_map_mul_left z

noncomputable def d2RMap (a c : ℂ) : CVector 2 →ₗ[ℝ] CVector 2 where
  toFun x := WithLp.toLp 2
    ![a * x 0 - c * (starRingEnd ℂ) (x 1), a * x 1 + c * (starRingEnd ℂ) (x 0)]
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [mul_add, sub_eq_add_neg] <;> ring
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [sub_eq_add_neg] <;> ring

@[simp] theorem d2RMap_apply (a c : ℂ) (x : CVector 2) :
    d2RMap a c x = WithLp.toLp 2
      ![a * x 0 - c * (starRingEnd ℂ) (x 1), a * x 1 + c * (starRingEnd ℂ) (x 0)] := rfl

theorem d2RMap_conj_neg_left (a c : ℂ) (h : Complex.normSq a + Complex.normSq c = 1)
    (x : CVector 2) : d2RMap ((starRingEnd ℂ) a) (-c) (d2RMap a c x) = x := by
  have hC : (starRingEnd ℂ) a * a + (starRingEnd ℂ) c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h
  apply WithLp.ofLp_injective 2
  funext i
  simp only [d2RMap_apply]
  fin_cases i
  · simp
    linear_combination (x 0) * hC
  · simp
    linear_combination (x 1) * hC

theorem d2RMap_conj_neg_right (a c : ℂ) (h : Complex.normSq a + Complex.normSq c = 1)
    (x : CVector 2) : d2RMap a c (d2RMap ((starRingEnd ℂ) a) (-c) x) = x := by
  have hC : (starRingEnd ℂ) a * a + (starRingEnd ℂ) c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h
  apply WithLp.ofLp_injective 2
  funext i
  simp only [d2RMap_apply]
  fin_cases i
  · simp
    linear_combination (x 0) * hC
  · simp
    linear_combination (x 1) * hC

theorem d2RMap_norm (a c : ℂ) (h : Complex.normSq a + Complex.normSq c = 1)
    (x : CVector 2) : ‖d2RMap a c x‖ = ‖x‖ := by
  have hsq : ‖d2RMap a c x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change ‖a * x 0 - c * (starRingEnd ℂ) (x 1)‖ ^ 2 +
      ‖a * x 1 + c * (starRingEnd ℂ) (x 0)‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
    simp only [Complex.sq_norm]
    simp [Complex.normSq_apply] at h ⊢
    linear_combination ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2) * h
  nlinarith [norm_nonneg (d2RMap a c x), norm_nonneg x]

noncomputable def d2REquiv (a c : ℂ) (h : Complex.normSq a + Complex.normSq c = 1) :
    CVector 2 ≃ₗᵢ[ℝ] CVector 2 where
  toLinearEquiv :=
    { d2RMap a c with
      invFun := d2RMap ((starRingEnd ℂ) a) (-c)
      left_inv := d2RMap_conj_neg_left a c h
      right_inv := d2RMap_conj_neg_right a c h }
  norm_map' := d2RMap_norm a c h

@[simp] theorem d2REquiv_apply (a c : ℂ) (h : Complex.normSq a + Complex.normSq c = 1)
    (x : CVector 2) : d2REquiv a c h x = d2RMap a c x := rfl

@[simp] theorem d2REquiv_symm_apply (a c : ℂ) (h : Complex.normSq a + Complex.normSq c = 1)
    (x : CVector 2) : (d2REquiv a c h).symm x = d2RMap ((starRingEnd ℂ) a) (-c) x := rfl

theorem d2RightParameter_normSq (r : CSphere 2) (s : Circle) :
    Complex.normSq (r.1 0) + Complex.normSq ((s : ℂ) * r.1 1) = 1 := by
  rw [Complex.normSq_mul, Circle.normSq_coe, one_mul]
  exact d2Sphere_normSq r

noncomputable def d2RightSphereAction (r : CSphere 2) (s : Circle) : CSphere 2 ≃ᵐ CSphere 2 :=
  linearIsometrySphereAction (d2REquiv (r.1 0) ((s : ℂ) * r.1 1) (d2RightParameter_normSq r s))

@[simp] theorem d2RightSphereAction_coe (r q : CSphere 2) (s : Circle) :
    ((d2RightSphereAction r s q : CSphere 2) : CVector 2) =
      d2RMap (r.1 0) ((s : ℂ) * r.1 1) (q : CVector 2) := rfl

theorem measurePreserving_d2RightSphereAction (r : CSphere 2) (s : Circle) :
    MeasurePreserving (d2RightSphereAction r s) (complexSphereMeasure 2) (complexSphereMeasure 2) := by
  simpa only [d2RightSphereAction, complexSphereMeasure, sphereProbability] using
    (measurePreserving_sphereSurface
      (d2REquiv (r.1 0) ((s : ℂ) * r.1 1) (d2RightParameter_normSq r s))).smul_measure
        (sphereSurface (CVector 2) Set.univ)⁻¹

@[simp] theorem d2FirstColumn_mul (U V : MatrixUnitary 2) :
    d2FirstColumn (U * V) = unitarySphereAction U (d2FirstColumn V) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  change ((U : CMatrix 2) * (V : CMatrix 2)) i 0 =
    ((U : CMatrix 2).mulVec (WithLp.ofLp (d2FirstColumn V).1)) i
  rfl

theorem d2UnitaryTriv_left (V : MatrixUnitary 2) (q : CSphere 2) (s : Circle) :
    V * d2UnitaryTriv (q, s) =
      d2UnitaryTriv (unitarySphereAction V q, d2Det V * s) := by
  calc
    V * d2UnitaryTriv (q, s) =
        d2UnitaryTriv (d2FirstColumn (V * d2UnitaryTriv (q, s)),
          d2Det (V * d2UnitaryTriv (q, s))) := (d2UnitaryTriv_firstColumn_det _).symm
    _ = d2UnitaryTriv (unitarySphereAction V q, d2Det V * s) := by simp

@[simp] theorem d2FirstColumn_d2UnitaryTriv_mul (q r : CSphere 2) (s t : Circle) :
    d2FirstColumn (d2UnitaryTriv (q, s) * d2UnitaryTriv (r, t)) =
      d2RightSphereAction r s q := by
  apply Subtype.ext
  rw [d2RightSphereAction_coe]
  apply WithLp.ofLp_injective 2
  funext i
  change ((d2UnitaryTriv (q, s) : CMatrix 2) * (d2UnitaryTriv (r, t) : CMatrix 2)) i 0 =
    (d2RMap (r.1 0) ((s : ℂ) * r.1 1) (q : CVector 2)) i
  fin_cases i <;>
    simp [d2UnitaryTriv_coe, d2RMap_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem d2UnitaryTriv_right (q r : CSphere 2) (s t : Circle) :
    d2UnitaryTriv (q, s) * d2UnitaryTriv (r, t) =
      d2UnitaryTriv (d2RightSphereAction r s q, s * t) := by
  calc
    d2UnitaryTriv (q, s) * d2UnitaryTriv (r, t) =
        d2UnitaryTriv (d2FirstColumn (d2UnitaryTriv (q, s) * d2UnitaryTriv (r, t)),
          d2Det (d2UnitaryTriv (q, s) * d2UnitaryTriv (r, t))) :=
      (d2UnitaryTriv_firstColumn_det _).symm
    _ = d2UnitaryTriv (d2RightSphereAction r s q, s * t) := by
      rw [d2FirstColumn_d2UnitaryTriv_mul, d2Det_mul, d2Det_d2UnitaryTriv,
        d2Det_d2UnitaryTriv]

noncomputable def d2UnitaryVolume : Measure (MatrixUnitary 2) :=
  Measure.map d2UnitaryTriv ((complexSphereMeasure 2).prod circleHaar)

theorem d2UnitaryVolume_univ : d2UnitaryVolume Set.univ = 1 := by
  rw [d2UnitaryVolume, Measure.map_apply continuous_d2UnitaryTriv.measurable MeasurableSet.univ,
    Set.preimage_univ]
  exact measure_univ

noncomputable instance instIsProbabilityMeasureD2UnitaryVolume :
    IsProbabilityMeasure d2UnitaryVolume where
  measure_univ := d2UnitaryVolume_univ

noncomputable instance instIsOpenPosMeasureD2UnitaryVolume :
    Measure.IsOpenPosMeasure d2UnitaryVolume := by
  unfold d2UnitaryVolume
  exact continuous_d2UnitaryTriv.isOpenPosMeasure_map d2UnitaryTriv_surjective

theorem measurePreserving_d2UnitaryLeftProduct (V : MatrixUnitary 2) :
    MeasurePreserving
      (fun p : CSphere 2 × Circle => (unitarySphereAction V p.1, d2Det V * p.2))
      ((complexSphereMeasure 2).prod circleHaar) ((complexSphereMeasure 2).prod circleHaar) := by
  have hc : MeasurePreserving (d2Det V * ·) circleHaar circleHaar :=
    ⟨measurable_const_mul _, circleHaar_map_mul_left (d2Det V)⟩
  rw [show (fun p : CSphere 2 × Circle => (unitarySphereAction V p.1, d2Det V * p.2)) =
    Prod.map (unitarySphereAction V) (d2Det V * ·) from
      funext (fun p => (Prod.map_apply' _ _ p).symm)]
  exact (measurePreserving_unitarySphereAction_fixed V).prod hc

theorem d2UnitaryVolume_map_mul_left (V : MatrixUnitary 2) :
    Measure.map (V * ·) d2UnitaryVolume = d2UnitaryVolume := by
  have hp := measurePreserving_d2UnitaryLeftProduct V
  unfold d2UnitaryVolume
  rw [Measure.map_map (measurable_const_mul V) continuous_d2UnitaryTriv.measurable]
  calc
    Measure.map ((V * ·) ∘ d2UnitaryTriv) ((complexSphereMeasure 2).prod circleHaar) =
        Measure.map (d2UnitaryTriv ∘
          (fun p : CSphere 2 × Circle => (unitarySphereAction V p.1, d2Det V * p.2)))
          ((complexSphereMeasure 2).prod circleHaar) := by
      congr 1
      funext p
      exact d2UnitaryTriv_left V p.1 p.2
    _ = Measure.map d2UnitaryTriv (Measure.map
          (fun p : CSphere 2 × Circle => (unitarySphereAction V p.1, d2Det V * p.2))
          ((complexSphereMeasure 2).prod circleHaar)) := by
      rw [Measure.map_map continuous_d2UnitaryTriv.measurable hp.measurable]
    _ = Measure.map d2UnitaryTriv ((complexSphereMeasure 2).prod circleHaar) := by rw [hp.map_eq]

noncomputable instance instIsHaarMeasureD2UnitaryVolume :
    Measure.IsHaarMeasure d2UnitaryVolume where
  toIsMulLeftInvariant := ⟨d2UnitaryVolume_map_mul_left⟩
  toIsFiniteMeasureOnCompacts := inferInstance
  toIsOpenPosMeasure := inferInstance

theorem continuous_d2RightSphereAction_uncurry (r : CSphere 2) :
    Continuous (fun p : Circle × CSphere 2 => d2RightSphereAction r p.1 p.2) := by
  apply continuous_induced_rng.2
  change Continuous (fun p : Circle × CSphere 2 =>
    d2RMap (r.1 0) ((p.1 : ℂ) * r.1 1) (p.2 : CVector 2))
  simp only [d2RMap_apply]
  fun_prop

theorem measurePreserving_d2UnitaryRightProduct (r : CSphere 2) (t : Circle) :
    MeasurePreserving
      (fun p : CSphere 2 × Circle => (d2RightSphereAction r p.2 p.1, p.2 * t))
      ((complexSphereMeasure 2).prod circleHaar) ((complexSphereMeasure 2).prod circleHaar) := by
  have hc : MeasurePreserving (· * t) circleHaar circleHaar :=
    ⟨measurable_mul_const t, circleHaar_map_mul_right t⟩
  have hs := hc.skew_product (g := fun s q => d2RightSphereAction r s q)
    (continuous_d2RightSphereAction_uncurry r).measurable
    (ae_of_all _ fun s => (measurePreserving_d2RightSphereAction r s).map_eq)
  have h₁ : MeasurePreserving (Prod.swap : CSphere 2 × Circle → Circle × CSphere 2)
      ((complexSphereMeasure 2).prod circleHaar) (circleHaar.prod (complexSphereMeasure 2)) :=
    Measure.measurePreserving_swap
  have h₂ : MeasurePreserving (Prod.swap : Circle × CSphere 2 → CSphere 2 × Circle)
      (circleHaar.prod (complexSphereMeasure 2)) ((complexSphereMeasure 2).prod circleHaar) :=
    Measure.measurePreserving_swap
  simpa only [Function.comp_def, Prod.swap] using h₂.comp (hs.comp h₁)

theorem d2UnitaryVolume_map_mul_right (V : MatrixUnitary 2) :
    Measure.map (· * V) d2UnitaryVolume = d2UnitaryVolume := by
  obtain ⟨⟨r, t⟩, rfl⟩ := d2UnitaryTriv_surjective V
  have hp := measurePreserving_d2UnitaryRightProduct r t
  unfold d2UnitaryVolume
  rw [Measure.map_map (measurable_mul_const _) continuous_d2UnitaryTriv.measurable]
  calc
    Measure.map ((· * d2UnitaryTriv (r, t)) ∘ d2UnitaryTriv)
        ((complexSphereMeasure 2).prod circleHaar) =
      Measure.map (d2UnitaryTriv ∘
        (fun p : CSphere 2 × Circle => (d2RightSphereAction r p.2 p.1, p.2 * t)))
        ((complexSphereMeasure 2).prod circleHaar) := by
      congr 1
      funext p
      exact d2UnitaryTriv_right p.1 r p.2 t
    _ = Measure.map d2UnitaryTriv (Measure.map
        (fun p : CSphere 2 × Circle => (d2RightSphereAction r p.2 p.1, p.2 * t))
        ((complexSphereMeasure 2).prod circleHaar)) := by
      rw [Measure.map_map continuous_d2UnitaryTriv.measurable hp.measurable]
    _ = Measure.map d2UnitaryTriv ((complexSphereMeasure 2).prod circleHaar) := by rw [hp.map_eq]

theorem d2UnitaryVolume_eq_haar : d2UnitaryVolume = unitaryHaar 2 := by
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure d2UnitaryVolume (unitaryHaar 2)

noncomputable def d2ExpSphere (z : ℂ) : CSphere 2 := by
  refine ⟨WithLp.toLp 2
    ![(Real.cos ‖z‖ : ℂ), -(Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z], ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have hnormSq : Complex.normSq (Real.cos ‖z‖ : ℂ) +
      Complex.normSq (-(Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z) = 1 := by
    by_cases hz : z = 0
    · subst z
      simp
    · have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [Real.sinc_of_ne_zero hr]
      simp only [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal,
        Complex.normSq_conj]
      rw [Complex.normSq_eq_norm_sq]
      field_simp [hr]
      nlinarith [Real.sin_sq_add_cos_sq ‖z‖]
  have hsq : ‖WithLp.toLp 2
      ![(Real.cos ‖z‖ : ℂ), -(Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(Real.cos ‖z‖ : ℂ)‖ ^ 2 +
      ‖-(Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z‖ ^ 2 = 1
    rw [Complex.sq_norm, Complex.sq_norm]
    exact hnormSq
  nlinarith [norm_nonneg (WithLp.toLp 2
    ![(Real.cos ‖z‖ : ℂ), -(Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z] :
    CVector 2)]

@[simp] theorem d2ExpSphere_apply_zero (z : ℂ) :
    (d2ExpSphere z).1 0 = (Real.cos ‖z‖ : ℂ) := rfl

@[simp] theorem d2ExpSphere_apply_one (z : ℂ) :
    (d2ExpSphere z).1 1 = -(Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z := rfl

theorem continuous_d2ExpSphere : Continuous d2ExpSphere := by
  apply continuous_induced_rng.2
  change Continuous (fun z : ℂ => WithLp.toLp 2
    ![(Real.cos ‖z‖ : ℂ), -(Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z])
  fun_prop

noncomputable def d2PhaseSphere (s : Circle) (q : CSphere 2) : CSphere 2 :=
  ⟨(s : ℂ) • (q : CVector 2), by
    rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp s.property,
      mem_sphere_zero_iff_norm.mp q.property, one_mul]⟩

@[simp] theorem d2PhaseSphere_apply (s : Circle) (q : CSphere 2) (i : Fin 2) :
    (d2PhaseSphere s q).1 i = (s : ℂ) * q.1 i := by
  simp [d2PhaseSphere]

theorem continuous_d2PhaseSphere :
    Continuous (fun p : Circle × CSphere 2 => d2PhaseSphere p.1 p.2) := by
  apply continuous_induced_rng.2
  change Continuous (fun p : Circle × CSphere 2 => (p.1 : ℂ) • (p.2 : CVector 2))
  fun_prop

theorem d2A_sq (z : ℂ) : (d2A z) ^ 2 = -(‖z‖ ^ 2) • (1 : CMatrix 2) := by
  have hz : ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2A, Matrix.mul_apply, Fin.sum_univ_two, pow_two, Complex.real_smul]
  all_goals rw [← Complex.ofReal_mul, ← pow_two, hz, mul_comm]

theorem d2_exp_d2A_formula (z : ℂ) :
    NormedSpace.exp (d2A z) = Real.cos ‖z‖ • (1 : CMatrix 2) + Real.sinc ‖z‖ • d2A z := by
  by_cases hz : z = 0
  · subst z
    have hA : d2A (0 : ℂ) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d2A]
    rw [hA]
    simp
  · have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [Real.sinc_of_ne_zero hr]
    exact d2_exp_of_sq_eq_neg (d2A_sq z) hr

theorem d2_exp_d2A (z : ℂ) :
    NormedSpace.exp (d2A z) = (d2SU (d2ExpSphere z) : CMatrix 2) := by
  rw [d2_exp_d2A_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2ExpSphere, d2SU_coe, d2A, Complex.real_smul]
  rw [← Complex.ofReal_cos, Complex.conj_ofReal]

noncomputable def d2InvSinc (r : ℝ) : ℝ := (Real.sinc r)⁻¹

@[simp] theorem d2InvSinc_zero : d2InvSinc 0 = 1 := by simp [d2InvSinc]

theorem d2InvSinc_of_ne_zero {r : ℝ} (hr : r ≠ 0) : d2InvSinc r = r / Real.sin r := by
  rw [d2InvSinc, Real.sinc_of_ne_zero hr, inv_div]

theorem continuousOn_d2InvSinc {s : Set ℝ} (hs : ∀ r ∈ s, Real.sinc r ≠ 0) :
    ContinuousOn d2InvSinc s := by
  exact Real.continuous_sinc.continuousOn.inv₀ hs

private theorem continuous_d2UnitaryEntry (i j : Fin 2) :
    Continuous (fun U : MatrixUnitary 2 => (U : CMatrix 2) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

def d2SphericalTarget : Set (CSphere 2) := {q | 1 / Real.sqrt 2 < ‖q.1 0‖}

def d2UnitaryTarget : Set (MatrixUnitary 2) :=
  {U | 1 / Real.sqrt 2 < ‖(U : CMatrix 2) 0 0‖}

theorem isOpen_d2SphericalTarget : IsOpen d2SphericalTarget := by
  apply isOpen_lt continuous_const
  fun_prop

theorem isOpen_d2UnitaryTarget : IsOpen d2UnitaryTarget := by
  exact isOpen_lt continuous_const (continuous_norm.comp (continuous_d2UnitaryEntry 0 0))

theorem d2UnitaryTarget_eq_triv_image :
    d2UnitaryTarget = d2UnitaryTriv '' (d2SphericalTarget ×ˢ Set.univ) := by
  ext U
  constructor
  · intro hU
    refine ⟨(d2FirstColumn U, d2Det U), ⟨?_, Set.mem_univ _⟩,
      d2UnitaryTriv_firstColumn_det U⟩
    exact hU
  · rintro ⟨⟨q, s⟩, ⟨hq, _⟩, rfl⟩
    change 1 / Real.sqrt 2 < ‖q.1 0‖ at hq
    change 1 / Real.sqrt 2 < ‖(d2UnitaryTriv (q, s) : CMatrix 2) 0 0‖
    rw [d2UnitaryTriv_coe]
    change 1 / Real.sqrt 2 < ‖q.1 0‖
    exact hq

private theorem d2_one_div_sqrt_two : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs]
  exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm

noncomputable def d2Phase (a : ℂ) : Circle :=
  if ha : a = 0 then 1 else d2PhaseOf a ha

@[simp] private theorem d2Phase_zero : d2Phase 0 = 1 := by simp [d2Phase]

private theorem d2Phase_coe_of_ne_zero {a : ℂ} (ha : a ≠ 0) :
    (d2Phase a : ℂ) = a / (‖a‖ : ℂ) := by
  simp [d2Phase, ha, d2PhaseOf]

private theorem d2Circle_coe_ne_zero (s : Circle) : (s : ℂ) ≠ 0 := by
  rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.mp s.property]
  norm_num

private theorem d2Circle_conj_mul_self (s : Circle) :
    (starRingEnd ℂ) (s : ℂ) * (s : ℂ) = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self]
  exact_mod_cast Circle.normSq_coe s

private theorem d2Phase_mul_ofReal_pos (s : Circle) {c : ℝ} (hc : 0 < c) :
    d2Phase ((s : ℂ) * (c : ℂ)) = s := by
  apply Circle.ext
  rw [d2Phase_coe_of_ne_zero (mul_ne_zero (d2Circle_coe_ne_zero s)
    (Complex.ofReal_ne_zero.mpr hc.ne'))]
  simp only [norm_mul, mem_sphere_zero_iff_norm.mp s.property, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne']

private theorem continuousOn_d2Phase : ContinuousOn d2Phase ({0}ᶜ : Set ℂ) := by
  have hraw : ContinuousOn (fun a : ℂ => a / (‖a‖ : ℂ)) ({0}ᶜ : Set ℂ) := by
    apply ContinuousOn.div continuousOn_id
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    intro a ha
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (by simpa using ha))
  apply continuousOn_iff_continuous_domRestrict.2
  apply continuous_induced_rng.2
  apply hraw.domRestrict.congr
  intro a
  exact (d2Phase_coe_of_ne_zero (a := (a : ℂ)) a.property).symm

private theorem continuous_d2Det : Continuous (d2Det : MatrixUnitary 2 → Circle) := by
  apply continuous_induced_rng.2
  change Continuous (fun U : MatrixUnitary 2 => (U : CMatrix 2).det)
  simp only [Matrix.det_fin_two]
  exact ((continuous_d2UnitaryEntry 0 0).mul (continuous_d2UnitaryEntry 1 1)).sub
    ((continuous_d2UnitaryEntry 0 1).mul (continuous_d2UnitaryEntry 1 0))

private theorem offdiagSpectralUnitary_two (A : OffDiagonalCoords 2) :
    offdiagSpectralUnitary A = d2SU (d2ExpSphere (offdiagComplexLinearEquiv A)) := by
  apply Subtype.ext
  change NormedSpace.exp (skewOffDiagonal (offdiagRayPoint A 0 0)) =
    (d2SU (d2ExpSphere (offdiagComplexLinearEquiv A)) : CMatrix 2)
  rw [skewOffDiagonal_offdiagRayPoint_two, d2_exp_d2A]

private theorem d2SU_mul_diagonalPhaseMatrix (q : CSphere 2) (s : DiagonalPhase 2) :
    d2SU q * diagonalPhaseMatrix s =
      d2UnitaryTriv (d2PhaseSphere (s 0) q, s 0 * s 1) := by
  have hfirst : d2FirstColumn (d2SU q * diagonalPhaseMatrix s) = d2PhaseSphere (s 0) q := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    change ((d2SU q : CMatrix 2) * (diagonalPhaseMatrix s : CMatrix 2)) i 0 =
      (d2PhaseSphere (s 0) q).1 i
    fin_cases i <;>
      simp [d2SU_coe, diagonalPhaseMatrix_coe, d2PhaseSphere_apply,
        Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
  have hdet : d2Det (d2SU q * diagonalPhaseMatrix s) = s 0 * s 1 := by
    have hSU : d2Det (d2SU q) = 1 := by
      apply Circle.ext
      exact d2SU_det q
    have hdiag : d2Det (diagonalPhaseMatrix s) = s 0 * s 1 := by
      apply Circle.ext
      change (diagonalPhaseMatrix s : CMatrix 2).det = (s 0 : ℂ) * (s 1 : ℂ)
      rw [diagonalPhaseMatrix_coe, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [d2Det_mul, hSU, hdiag, one_mul]
  calc
    d2SU q * diagonalPhaseMatrix s =
        d2UnitaryTriv (d2FirstColumn (d2SU q * diagonalPhaseMatrix s),
          d2Det (d2SU q * diagonalPhaseMatrix s)) :=
      (d2UnitaryTriv_firstColumn_det _).symm
    _ = d2UnitaryTriv (d2PhaseSphere (s 0) q, s 0 * s 1) := by rw [hfirst, hdet]

noncomputable def d2ChartForward (p : OffDiagonalCoords 2 × DiagonalPhase 2) :
    MatrixUnitary 2 :=
  d2UnitaryTriv
    (d2PhaseSphere (p.2 0) (d2ExpSphere (offdiagComplexLinearEquiv p.1)), p.2 0 * p.2 1)

private theorem d2ChartForward_eq_section (p : OffDiagonalCoords 2 × DiagonalPhase 2) :
    d2ChartForward p = offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2 := by
  rw [offdiagSpectralUnitary_two, d2SU_mul_diagonalPhaseMatrix]
  rfl

theorem continuous_d2ChartForward : Continuous d2ChartForward := by
  have hs : Continuous (fun p : OffDiagonalCoords 2 × DiagonalPhase 2 => p.2 0) :=
    (continuous_apply 0).comp continuous_snd
  have ht : Continuous (fun p : OffDiagonalCoords 2 × DiagonalPhase 2 => p.2 1) :=
    (continuous_apply 1).comp continuous_snd
  have hq : Continuous (fun p : OffDiagonalCoords 2 × DiagonalPhase 2 =>
      d2ExpSphere (offdiagComplexLinearEquiv p.1)) :=
    continuous_d2ExpSphere.comp (offdiagComplexLinearEquiv.continuous.comp continuous_fst)
  exact continuous_d2UnitaryTriv.comp
    ((continuous_d2PhaseSphere.comp (hs.prodMk hq)).prodMk (hs.mul ht))

@[simp] private theorem d2ChartForward_apply_zero (z : ℂ) (s : DiagonalPhase 2) :
    ((d2ChartForward (offdiagComplexLinearEquiv.symm z, s) : MatrixUnitary 2) : CMatrix 2) 0 0 =
      (s 0 : ℂ) * (Real.cos ‖z‖ : ℂ) := by
  simp [d2ChartForward, d2UnitaryTriv_coe]

@[simp] private theorem d2ChartForward_apply_one_zero (z : ℂ) (s : DiagonalPhase 2) :
    ((d2ChartForward (offdiagComplexLinearEquiv.symm z, s) : MatrixUnitary 2) : CMatrix 2) 1 0 =
      (s 0 : ℂ) * (-(Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z) := by
  simp [d2ChartForward, d2UnitaryTriv_coe]

@[simp] private theorem d2ChartForward_det (z : ℂ) (s : DiagonalPhase 2) :
    d2Det (d2ChartForward (offdiagComplexLinearEquiv.symm z, s)) = s 0 * s 1 := by
  simp [d2ChartForward]

noncomputable def d2ChartSource : Set (OffDiagonalCoords 2 × DiagonalPhase 2) :=
  O_z ×ˢ Set.univ

theorem d2ChartForward_mem_target {p : OffDiagonalCoords 2 × DiagonalPhase 2}
    (hp : p ∈ d2ChartSource) : d2ChartForward p ∈ d2UnitaryTarget := by
  rcases p with ⟨A, s⟩
  obtain ⟨hA, _⟩ := hp
  obtain ⟨z, hz, rfl⟩ := hA
  have hr : ‖z‖ < Real.pi / 4 := by
    simpa [E_z, Metric.mem_ball, dist_zero_right] using hz
  have hcos : 1 / Real.sqrt 2 < Real.cos ‖z‖ := by
    rw [d2_one_div_sqrt_two, ← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (norm_nonneg z)
      (by nlinarith [Real.pi_pos]) hr
  have hcpos : 0 < Real.cos ‖z‖ := lt_trans (by positivity) hcos
  change 1 / Real.sqrt 2 < ‖(d2ChartForward
    (offdiagComplexLinearEquiv.symm z, s) : CMatrix 2) 0 0‖
  rw [d2ChartForward_apply_zero, norm_mul, mem_sphere_zero_iff_norm.mp (s 0).property,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
  exact hcos

theorem d2ChartForward_sphere_mem {p : OffDiagonalCoords 2 × DiagonalPhase 2}
    (hp : p ∈ d2ChartSource) :
    d2PhaseSphere (p.2 0) (d2ExpSphere (offdiagComplexLinearEquiv p.1)) ∈
      d2SphericalTarget := by
  have h := d2ChartForward_mem_target hp
  have hfirst : d2FirstColumn (d2ChartForward p) =
      d2PhaseSphere (p.2 0) (d2ExpSphere (offdiagComplexLinearEquiv p.1)) := by
    simp [d2ChartForward]
  change 1 / Real.sqrt 2 < ‖(d2FirstColumn (d2ChartForward p)).1 0‖ at h
  rw [hfirst] at h
  exact h

noncomputable def d2ChartRadius (U : MatrixUnitary 2) : ℝ :=
  Real.arccos ‖(U : CMatrix 2) 0 0‖

noncomputable def d2ChartZ (U : MatrixUnitary 2) : ℂ :=
  -(d2Phase ((U : CMatrix 2) 0 0) : ℂ) * (starRingEnd ℂ) ((U : CMatrix 2) 1 0) *
    (d2InvSinc (d2ChartRadius U) : ℂ)

noncomputable def d2ChartSymm (U : MatrixUnitary 2) :
    OffDiagonalCoords 2 × DiagonalPhase 2 :=
  (offdiagComplexLinearEquiv.symm (d2ChartZ U),
    ![d2Phase ((U : CMatrix 2) 0 0),
      (d2Phase ((U : CMatrix 2) 0 0))⁻¹ * d2Det U])

private theorem d2Unitary_norm_zero_le_one (U : MatrixUnitary 2) :
    ‖(U : CMatrix 2) 0 0‖ ≤ 1 := by
  have h := d2Sphere_normSq (d2FirstColumn U)
  change Complex.normSq ((U : CMatrix 2) 0 0) +
    Complex.normSq ((U : CMatrix 2) 1 0) = 1 at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg ((U : CMatrix 2) 0 0), sq_nonneg ‖(U : CMatrix 2) 1 0‖]

private theorem d2ChartRadius_nonneg (U : MatrixUnitary 2) : 0 ≤ d2ChartRadius U :=
  Real.arccos_nonneg _

private theorem d2ChartRadius_le_pi_div_two (U : MatrixUnitary 2) :
    d2ChartRadius U ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (norm_nonneg _)

private theorem d2_cos_chartRadius (U : MatrixUnitary 2) :
    Real.cos (d2ChartRadius U) = ‖(U : CMatrix 2) 0 0‖ := by
  exact Real.cos_arccos (by linarith [norm_nonneg ((U : CMatrix 2) 0 0)])
    (d2Unitary_norm_zero_le_one U)

private theorem d2_sin_chartRadius (U : MatrixUnitary 2) :
    Real.sin (d2ChartRadius U) = ‖(U : CMatrix 2) 1 0‖ := by
  have h := d2Sphere_normSq (d2FirstColumn U)
  change Complex.normSq ((U : CMatrix 2) 0 0) +
    Complex.normSq ((U : CMatrix 2) 1 0) = 1 at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have hnonneg : 0 ≤ 1 - ‖(U : CMatrix 2) 0 0‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(U : CMatrix 2) 1 0‖]
  rw [d2ChartRadius, Real.sin_arccos,
    Real.sqrt_eq_iff_eq_sq hnonneg (norm_nonneg ((U : CMatrix 2) 1 0))]
  nlinarith

private theorem d2_sinc_chartRadius_ne_zero (U : MatrixUnitary 2) :
    Real.sinc (d2ChartRadius U) ≠ 0 := by
  apply ne_of_gt (Real.sinc_pos _)
  rw [abs_of_nonneg (d2ChartRadius_nonneg U)]
  exact lt_of_le_of_lt (d2ChartRadius_le_pi_div_two U) (by nlinarith [Real.pi_pos])

private theorem d2ChartZ_norm (U : MatrixUnitary 2) : ‖d2ChartZ U‖ = d2ChartRadius U := by
  by_cases hr : d2ChartRadius U = 0
  · have hb : ‖(U : CMatrix 2) 1 0‖ = 0 := by
      rw [← d2_sin_chartRadius U, hr, Real.sin_zero]
    have hb0 : (U : CMatrix 2) 1 0 = 0 := norm_eq_zero.mp hb
    rw [hr]
    simp [d2ChartZ, hb0, hr]
  · have hrpos : 0 < d2ChartRadius U :=
      lt_of_le_of_ne (d2ChartRadius_nonneg U) (Ne.symm hr)
    have hsinpos : 0 < Real.sin (d2ChartRadius U) :=
      Real.sin_pos_of_pos_of_lt_pi hrpos
        (lt_of_le_of_lt (d2ChartRadius_le_pi_div_two U) (by nlinarith [Real.pi_pos]))
    have hdivpos : 0 < d2ChartRadius U / Real.sin (d2ChartRadius U) :=
      div_pos hrpos hsinpos
    rw [d2ChartZ, norm_mul, norm_mul, norm_neg,
      mem_sphere_zero_iff_norm.mp (d2Phase ((U : CMatrix 2) 0 0)).property,
      one_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      d2InvSinc_of_ne_zero hr, abs_of_pos hdivpos, ← d2_sin_chartRadius U]
    field_simp [hsinpos.ne']

private theorem d2ChartRadius_lt_pi_div_four {U : MatrixUnitary 2}
    (hU : U ∈ d2UnitaryTarget) : d2ChartRadius U < Real.pi / 4 := by
  have hthreshold : Real.sqrt 2 / 2 < ‖(U : CMatrix 2) 0 0‖ := by
    rwa [← d2_one_div_sqrt_two]
  have hsqrt : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have h := Real.arccos_lt_arccos (x := Real.sqrt 2 / 2)
    (y := ‖(U : CMatrix 2) 0 0‖) (by linarith [Real.sqrt_nonneg 2]) hthreshold
    (d2Unitary_norm_zero_le_one U)
  have harccos : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.cos_pi_div_four]
    exact Real.arccos_cos (by positivity) (by nlinarith [Real.pi_pos])
  rw [← harccos]
  exact h

theorem d2ChartSymm_mem_source {U : MatrixUnitary 2}
    (hU : U ∈ d2UnitaryTarget) : d2ChartSymm U ∈ d2ChartSource := by
  refine ⟨⟨d2ChartZ U, ?_, rfl⟩, Set.mem_univ _⟩
  rw [E_z, Metric.mem_ball, dist_zero_right, d2ChartZ_norm]
  exact d2ChartRadius_lt_pi_div_four hU

private theorem d2ChartRadius_forward {z : ℂ} (hz : z ∈ E_z) (s : DiagonalPhase 2) :
    d2ChartRadius (d2ChartForward (offdiagComplexLinearEquiv.symm z, s)) = ‖z‖ := by
  have hr : ‖z‖ < Real.pi / 4 := by
    simpa [E_z, Metric.mem_ball, dist_zero_right] using hz
  have hcos : 1 / Real.sqrt 2 < Real.cos ‖z‖ := by
    rw [d2_one_div_sqrt_two, ← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (norm_nonneg z)
      (by nlinarith [Real.pi_pos]) hr
  have hcpos : 0 < Real.cos ‖z‖ := lt_trans (by positivity) hcos
  rw [d2ChartRadius, d2ChartForward_apply_zero, norm_mul,
    mem_sphere_zero_iff_norm.mp (s 0).property, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hcpos,
    Real.arccos_cos (norm_nonneg z) (by nlinarith [Real.pi_pos])]

private theorem d2Phase_forward {z : ℂ} (hz : z ∈ E_z) (s : DiagonalPhase 2) :
    d2Phase ((d2ChartForward (offdiagComplexLinearEquiv.symm z, s) : CMatrix 2) 0 0) = s 0 := by
  have hr : ‖z‖ < Real.pi / 4 := by
    simpa [E_z, Metric.mem_ball, dist_zero_right] using hz
  have hcos : 1 / Real.sqrt 2 < Real.cos ‖z‖ := by
    rw [d2_one_div_sqrt_two, ← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (norm_nonneg z)
      (by nlinarith [Real.pi_pos]) hr
  have hcpos : 0 < Real.cos ‖z‖ := lt_trans (by positivity) hcos
  rw [d2ChartForward_apply_zero]
  exact d2Phase_mul_ofReal_pos (s 0) hcpos

private theorem d2_sinc_norm_of_mem_E_z {z : ℂ} (hz : z ∈ E_z) : Real.sinc ‖z‖ ≠ 0 := by
  have hr : ‖z‖ < Real.pi / 4 := by
    simpa [E_z, Metric.mem_ball, dist_zero_right] using hz
  apply ne_of_gt (Real.sinc_pos _)
  rw [abs_of_nonneg (norm_nonneg z)]
  exact lt_trans hr (by nlinarith [Real.pi_pos])

private theorem d2ChartZ_forward {z : ℂ} (hz : z ∈ E_z) (s : DiagonalPhase 2) :
    d2ChartZ (d2ChartForward (offdiagComplexLinearEquiv.symm z, s)) = z := by
  have hsinc := d2_sinc_norm_of_mem_E_z hz
  have hs0 := d2Circle_conj_mul_self (s 0)
  rw [d2ChartZ, d2Phase_forward hz, d2ChartRadius_forward hz, d2ChartForward_apply_one_zero]
  simp only [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal]
  calc
    _ = ((s 0 : ℂ) * (starRingEnd ℂ) (s 0 : ℂ)) *
        ((Real.sinc ‖z‖ : ℂ) * (d2InvSinc ‖z‖ : ℂ)) * z := by ring
    _ = z := by
      have hs0' : (s 0 : ℂ) * (starRingEnd ℂ) (s 0 : ℂ) = 1 := by
        rw [mul_comm]
        exact hs0
      rw [hs0', ← Complex.ofReal_mul, d2InvSinc, mul_inv_cancel₀ hsinc]
      simp

theorem d2ChartSymm_forward {p : OffDiagonalCoords 2 × DiagonalPhase 2}
    (hp : p ∈ d2ChartSource) : d2ChartSymm (d2ChartForward p) = p := by
  rcases p with ⟨A, s⟩
  obtain ⟨hA, _⟩ := hp
  obtain ⟨z, hz, rfl⟩ := hA
  apply Prod.ext
  · change offdiagComplexLinearEquiv.symm
      (d2ChartZ (d2ChartForward (offdiagComplexLinearEquiv.symm z, s))) =
        offdiagComplexLinearEquiv.symm z
    rw [d2ChartZ_forward hz]
  · funext i
    fin_cases i
    · exact d2Phase_forward hz s
    · change (d2Phase ((d2ChartForward (offdiagComplexLinearEquiv.symm z, s) :
          CMatrix 2) 0 0))⁻¹ * d2Det (d2ChartForward (offdiagComplexLinearEquiv.symm z, s)) = s 1
      rw [d2Phase_forward hz, d2ChartForward_det]
      simp

private theorem d2PhaseSphere_exp_chartZ (U : MatrixUnitary 2) :
    d2PhaseSphere (d2Phase ((U : CMatrix 2) 0 0)) (d2ExpSphere (d2ChartZ U)) =
      d2FirstColumn U := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change (d2Phase ((U : CMatrix 2) 0 0) : ℂ) * (Real.cos ‖d2ChartZ U‖ : ℂ) =
      (U : CMatrix 2) 0 0
    by_cases ha : (U : CMatrix 2) 0 0 = 0
    · rw [d2ChartZ_norm, d2_cos_chartRadius, ha]
      simp
    · rw [d2ChartZ_norm, d2_cos_chartRadius, d2Phase_coe_of_ne_zero ha]
      field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)]
  · change (d2Phase ((U : CMatrix 2) 0 0) : ℂ) *
      (-(Real.sinc ‖d2ChartZ U‖ : ℂ) * (starRingEnd ℂ) (d2ChartZ U)) =
        (U : CMatrix 2) 1 0
    rw [d2ChartZ_norm, d2ChartZ]
    simp only [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal]
    have hsinc := d2_sinc_chartRadius_ne_zero U
    have hs0 := d2Circle_conj_mul_self (d2Phase ((U : CMatrix 2) 0 0))
    calc
      _ = ((d2Phase ((U : CMatrix 2) 0 0) : ℂ) *
          (starRingEnd ℂ) (d2Phase ((U : CMatrix 2) 0 0) : ℂ)) *
          ((Real.sinc (d2ChartRadius U) : ℂ) * (d2InvSinc (d2ChartRadius U) : ℂ)) *
            (U : CMatrix 2) 1 0 := by ring
      _ = (U : CMatrix 2) 1 0 := by
        have hs0' : (d2Phase ((U : CMatrix 2) 0 0) : ℂ) *
            (starRingEnd ℂ) (d2Phase ((U : CMatrix 2) 0 0) : ℂ) = 1 := by
          rw [mul_comm]
          exact hs0
        rw [hs0', ← Complex.ofReal_mul, d2InvSinc, mul_inv_cancel₀ hsinc]
        simp

theorem d2ChartForward_symm (U : MatrixUnitary 2) :
    d2ChartForward (d2ChartSymm U) = U := by
  have hfirst := d2PhaseSphere_exp_chartZ U
  have hdet : d2Phase ((U : CMatrix 2) 0 0) *
      ((d2Phase ((U : CMatrix 2) 0 0))⁻¹ * d2Det U) = d2Det U := by group
  simp only [d2ChartForward, d2ChartSymm, offdiagComplexLinearEquiv.apply_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change d2UnitaryTriv
    (d2PhaseSphere (d2Phase ((U : CMatrix 2) 0 0)) (d2ExpSphere (d2ChartZ U)),
      d2Phase ((U : CMatrix 2) 0 0) * ((d2Phase ((U : CMatrix 2) 0 0))⁻¹ * d2Det U)) = U
  rw [hfirst, hdet, d2UnitaryTriv_firstColumn_det]

private theorem continuous_d2ChartRadius : Continuous d2ChartRadius :=
  Real.continuous_arccos.comp (continuous_norm.comp (continuous_d2UnitaryEntry 0 0))

private theorem continuousOn_d2ChartZ : ContinuousOn d2ChartZ d2UnitaryTarget := by
  have hphase : ContinuousOn (fun U : MatrixUnitary 2 => d2Phase ((U : CMatrix 2) 0 0))
      d2UnitaryTarget := by
    apply continuousOn_d2Phase.comp (continuous_d2UnitaryEntry 0 0).continuousOn
    intro U hU
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    apply norm_ne_zero_iff.mp
    exact ne_of_gt (lt_trans (by positivity) hU)
  have hphaseCoe : ContinuousOn
      (fun U : MatrixUnitary 2 => (d2Phase ((U : CMatrix 2) 0 0) : ℂ)) d2UnitaryTarget :=
    continuous_subtype_val.continuousOn.comp hphase (fun _ _ => Set.mem_univ _)
  have hconj : ContinuousOn
      (fun U : MatrixUnitary 2 => (starRingEnd ℂ) ((U : CMatrix 2) 1 0)) d2UnitaryTarget :=
    continuous_star.continuousOn.comp (continuous_d2UnitaryEntry 1 0).continuousOn
      (fun _ _ => Set.mem_univ _)
  have hinv : ContinuousOn (fun U : MatrixUnitary 2 => d2InvSinc (d2ChartRadius U))
      d2UnitaryTarget := by
    intro U hU
    change ContinuousWithinAt (fun U : MatrixUnitary 2 =>
      (Real.sinc (d2ChartRadius U))⁻¹) d2UnitaryTarget U
    exact (Real.continuous_sinc.continuousAt.inv₀
      (d2_sinc_chartRadius_ne_zero U)).comp_continuousWithinAt
        continuous_d2ChartRadius.continuousWithinAt
  have hinvC : ContinuousOn (fun U : MatrixUnitary 2 => (d2InvSinc (d2ChartRadius U) : ℂ))
      d2UnitaryTarget :=
    Complex.continuous_ofReal.continuousOn.comp hinv (fun _ _ => Set.mem_univ _)
  apply ContinuousOn.congr ((hphaseCoe.neg.mul hconj).mul hinvC)
  intro U _
  rfl

theorem continuousOn_d2ChartSymm : ContinuousOn d2ChartSymm d2UnitaryTarget := by
  have hphase : ContinuousOn (fun U : MatrixUnitary 2 => d2Phase ((U : CMatrix 2) 0 0))
      d2UnitaryTarget := by
    apply continuousOn_d2Phase.comp (continuous_d2UnitaryEntry 0 0).continuousOn
    intro U hU
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    apply norm_ne_zero_iff.mp
    exact ne_of_gt (lt_trans (by positivity) hU)
  have hz : ContinuousOn (fun U : MatrixUnitary 2 =>
      offdiagComplexLinearEquiv.symm (d2ChartZ U)) d2UnitaryTarget :=
    offdiagComplexLinearEquiv.symm.continuous.continuousOn.comp continuousOn_d2ChartZ
      (fun _ _ => Set.mem_univ _)
  have hsecond : ContinuousOn (fun U : MatrixUnitary 2 =>
      (d2Phase ((U : CMatrix 2) 0 0))⁻¹ * d2Det U) d2UnitaryTarget :=
    hphase.inv.mul continuous_d2Det.continuousOn
  have hphases : ContinuousOn (fun U : MatrixUnitary 2 =>
      ![d2Phase ((U : CMatrix 2) 0 0),
        (d2Phase ((U : CMatrix 2) 0 0))⁻¹ * d2Det U]) d2UnitaryTarget := by
    apply continuousOn_pi.2
    intro i
    fin_cases i
    · simpa using hphase
    · simpa using hsecond
  exact hz.prodMk hphases

noncomputable def d2SpectralOrbitChart :
    OpenPartialHomeomorph (OffDiagonalCoords 2 × DiagonalPhase 2) (MatrixUnitary 2) where
  toPartialEquiv :=
    { toFun := d2ChartForward
      invFun := d2ChartSymm
      source := d2ChartSource
      target := d2UnitaryTarget
      map_source' := fun _ hp => d2ChartForward_mem_target hp
      map_target' := fun _ hU => d2ChartSymm_mem_source hU
      left_inv' := fun _ hp => d2ChartSymm_forward hp
      right_inv' := fun U _ => d2ChartForward_symm U }
  continuousOn_toFun := continuous_d2ChartForward.continuousOn
  continuousOn_invFun := continuousOn_d2ChartSymm
  open_source := isOpen_O_z.prod isOpen_univ
  open_target := isOpen_d2UnitaryTarget

theorem d2SpectralOrbitChart_forward (p : OffDiagonalCoords 2 × DiagonalPhase 2) :
    d2SpectralOrbitChart p = offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2 :=
  d2ChartForward_eq_section p

noncomputable def emptySpectralOrbitChart {D : ℕ} :
    OpenPartialHomeomorph (OffDiagonalCoords (D + 1) × DiagonalPhase (D + 1))
      (MatrixUnitary (D + 1)) where
  toPartialEquiv :=
    { toFun := fun _ => 1
      invFun := fun _ => (0, 1)
      source := ∅
      target := ∅
      map_source' := by simp
      map_target' := by simp
      left_inv' := by simp
      right_inv' := by simp }
  continuousOn_toFun := by simp
  continuousOn_invFun := by simp
  open_source := isOpen_empty
  open_target := isOpen_empty

theorem d2SpectralOrbitChart_source_restrict :
    ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).prod (diagonalPhaseHaar 2) =
      ((volume : Measure (OffDiagonalCoords 2)).prod (diagonalPhaseHaar 2)).restrict
        d2SpectralOrbitChart.source := by
  rw [show d2SpectralOrbitChart.source = O_z ×ˢ Set.univ from rfl,
    Measure.restrict_prod_eq_prod_univ]

theorem d2SpectralOrbitChart_aemeasurable_prod :
    AEMeasurable d2SpectralOrbitChart
      (((volume : Measure (OffDiagonalCoords 2)).restrict O_z).prod (diagonalPhaseHaar 2)) := by
  rw [d2SpectralOrbitChart_source_restrict]
  exact d2SpectralOrbitChart.continuousOn.aemeasurable
    d2SpectralOrbitChart.open_source.measurableSet

theorem d2SpectralOrbitChart_aemeasurable_weighted_prod :
    AEMeasurable d2SpectralOrbitChart
      ((((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
        (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))).prod
          (diagonalPhaseHaar 2)) := by
  have hf : Measurable (fun A : OffDiagonalCoords 2 =>
      ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖)) :=
    (ENNReal.continuous_ofReal.comp (continuous_sinc₂.comp
      (continuous_norm.comp offdiagComplexLinearEquiv.continuous))).measurable
  rw [prod_withDensity_left hf]
  exact d2SpectralOrbitChart_aemeasurable_prod.mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem abs_sinc_sub_one_le (r : ℝ) : |Real.sinc r - 1| ≤ r ^ 2 / 6 := by
  by_cases hr : r = 0
  · subst r
    simp
  have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
  have heq : Real.sin r / r - 1 = -(r - Real.sin r) / r := by
    field_simp [hr]
    ring
  rw [Real.sinc_of_ne_zero hr, heq, abs_div]
  simp only [abs_neg]
  calc
    |r - Real.sin r| / |r| ≤ (|r| ^ 3 / 6) / |r| := by
      gcongr
      exact Real.abs_sub_sin_le r
    _ = r ^ 2 / 6 := by
      field_simp [habs]
      rw [sq_abs]

private def d2CosNorm (z : ℂ) : ℝ := Real.cos ‖z‖

def d2SincConj (z : ℂ) : ℂ := (Real.sinc ‖z‖ : ℂ) * (starRingEnd ℂ) z

private theorem hasFDerivAt_d2CosNorm_zero :
    HasFDerivAt d2CosNorm (0 : ℂ →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℂ => d2CosNorm (0 + h) - d2CosNorm 0 - (0 : ℂ →L[ℝ] ℝ) h) =O[𝓝 0]
      fun h => ‖h‖ ^ 2 := by
    apply IsBigO.of_bound (1 / 2 : ℝ)
    filter_upwards [] with h
    have hlo := Real.one_sub_sq_div_two_le_cos (x := ‖h‖)
    have hhi := Real.cos_le_one ‖h‖
    simp only [zero_add, d2CosNorm, norm_zero, Real.cos_zero,
      zero_apply, sub_zero, Real.norm_eq_abs, norm_pow,
      Real.norm_of_nonneg (norm_nonneg h)]
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  exact hO.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

private theorem hasFDerivAt_d2SincConj_zero :
    HasFDerivAt d2SincConj (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℂ => d2SincConj (0 + h) - d2SincConj 0 -
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) h) =O[𝓝 0] fun h => ‖h‖ ^ 3 := by
    apply IsBigO.of_bound (1 / 6 : ℝ)
    filter_upwards [] with h
    have hs := abs_sinc_sub_one_le ‖h‖
    simp only [zero_add, d2SincConj, norm_zero, Real.sinc_zero, map_zero, mul_zero,
      sub_zero, norm_pow, Real.norm_of_nonneg (norm_nonneg h)]
    have heq : (Real.sinc ‖h‖ : ℂ) * (starRingEnd ℂ) h -
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) h =
          ((Real.sinc ‖h‖ - 1 : ℝ) : ℂ) * (starRingEnd ℂ) h := by
      change (Real.sinc ‖h‖ : ℂ) * (starRingEnd ℂ) h - (starRingEnd ℂ) h = _
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    calc
      |Real.sinc ‖h‖ - 1| * ‖h‖ ≤ (‖h‖ ^ 2 / 6) * ‖h‖ := by
        exact mul_le_mul_of_nonneg_right hs (norm_nonneg h)
      _ = 1 / 6 * ‖h‖ ^ 3 := by ring
  exact hO.trans_isLittleO (isLittleO_norm_pow_id (by norm_num : 1 < 3))

private theorem differentiable_d2CosNorm : Differentiable ℝ d2CosNorm := by
  intro z
  by_cases hz : z = 0
  · subst z
    exact hasFDerivAt_d2CosNorm_zero.differentiableAt
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z :=
    (contDiffAt_norm ℝ (E := ℂ) (n := 1) hz).differentiableAt (by norm_num)
  exact hn.cos

private theorem differentiable_d2SincConj : Differentiable ℝ d2SincConj := by
  intro z
  by_cases hz : z = 0
  · subst z
    exact hasFDerivAt_d2SincConj_zero.differentiableAt
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z :=
    (contDiffAt_norm ℝ (E := ℂ) (n := 1) hz).differentiableAt (by norm_num)
  have hs : DifferentiableAt ℝ (fun w : ℂ => Real.sinc ‖w‖) z := by
    have hsin : DifferentiableAt ℝ (fun w : ℂ => Real.sin ‖w‖) z :=
      Real.differentiable_sin.differentiableAt.comp z hn
    have hd : DifferentiableAt ℝ (fun w : ℂ => Real.sin ‖w‖ / ‖w‖) z := by
      convert! hsin.mul (hn.inv (norm_ne_zero_iff.mpr hz)) using 1
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact Real.sinc_of_ne_zero (norm_ne_zero_iff.mpr hw)
  exact (Complex.ofRealCLM.differentiableAt.comp z hs).mul
    (Complex.differentiable_conj z)

def d2ConeMap (x : CVector 2) : CVector 2 :=
  (x 1) • (d2ExpSphere (x 0) : CVector 2)

def d2ConeSource : Set (CVector 2) :=
  {x | ‖x 0‖ < Real.pi / 4 ∧ 0 < ‖x 1‖ ∧ ‖x 1‖ < 1}

@[simp] theorem d2ConeMap_apply_zero (x : CVector 2) :
    d2ConeMap x 0 = x 1 * (Real.cos ‖x 0‖ : ℂ) := rfl

@[simp] theorem d2ConeMap_apply_one (x : CVector 2) :
    d2ConeMap x 1 = -(x 1 * d2SincConj (x 0)) := by
  simp [d2ConeMap, d2ExpSphere, d2SincConj, mul_neg]

theorem differentiable_d2ConeMap : Differentiable ℝ d2ConeMap := by
  intro x
  rw [differentiableAt_piLp]
  intro i
  have hz : DifferentiableAt ℝ (fun y : CVector 2 => y 0) x :=
    (PiLp.hasFDerivAt_apply 2 x 0).differentiableAt
  have hu : DifferentiableAt ℝ (fun y : CVector 2 => y 1) x :=
    (PiLp.hasFDerivAt_apply 2 x 1).differentiableAt
  have hc : DifferentiableAt ℝ (fun y : CVector 2 => (d2CosNorm (y 0) : ℂ)) x := by
    convert! Complex.ofRealCLM.differentiableAt.comp x
      ((differentiable_d2CosNorm (x 0)).comp x hz) using 1
  have hg : DifferentiableAt ℝ (fun y : CVector 2 => d2SincConj (y 0)) x := by
    convert! (differentiable_d2SincConj (x 0)).comp x hz using 1
  fin_cases i
  · change DifferentiableAt ℝ (fun y : CVector 2 => y 1 * (d2CosNorm (y 0) : ℂ)) x
    exact hu.mul hc
  · convert! (hu.mul hg).neg using 1
    funext y
    change d2ConeMap y 1 = -(y 1 * d2SincConj (y 0))
    exact d2ConeMap_apply_one y

theorem hasFDerivAt_d2ConeMap (x : CVector 2) :
    HasFDerivAt d2ConeMap (fderiv ℝ d2ConeMap x) x :=
  (differentiable_d2ConeMap x).hasFDerivAt

theorem isOpen_d2ConeSource : IsOpen d2ConeSource := by
  rw [show d2ConeSource = {x : CVector 2 | ‖x 0‖ < Real.pi / 4} ∩
    ({x : CVector 2 | 0 < ‖x 1‖} ∩ {x : CVector 2 | ‖x 1‖ < 1}) by
      ext x
      rfl]
  exact (isOpen_lt (continuous_norm.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_norm.comp (PiLp.continuous_apply 2 _ 1))).inter
      (isOpen_lt (continuous_norm.comp (PiLp.continuous_apply 2 _ 1)) continuous_const))

def d2Pair (z u : ℂ) : CVector 2 := WithLp.toLp 2 ![z, u]

@[simp] theorem d2Pair_apply_zero (z u : ℂ) : d2Pair z u 0 = z := rfl
@[simp] theorem d2Pair_apply_one (z u : ℂ) : d2Pair z u 1 = u := rfl

private theorem hasDerivAt_add_smul (x v : ℂ) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  convert! (hasDerivAt_const (0 : ℝ) x).add
    ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
  simp

private theorem hasDerivAt_complexOfReal {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) : HasDerivAt (fun t => (f t : ℂ)) (f' : ℂ) 0 := by
  convert! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hf using 1

private theorem hasLineDerivAt_d2ConeMap_of_entries {x v out : CVector 2}
    (h : ∀ i, HasDerivAt (fun t : ℝ => d2ConeMap (x + t • v) i) (out i) 0) :
    HasLineDerivAt ℝ d2ConeMap out x v := by
  change HasDerivAt (fun t : ℝ => d2ConeMap (x + t • v)) out 0
  have hraw : HasDerivAt (fun t : ℝ => WithLp.ofLp (d2ConeMap (x + t • v)))
      (WithLp.ofLp out) 0 := hasDerivAt_pi.2 h
  convert! (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
    (WithLp.ofLp (d2ConeMap (x + 0 • v)))).comp_hasDerivAt 0 hraw using 1

private theorem fderiv_d2ConeMap_eq_of_line {x v out : CVector 2}
    (h : HasLineDerivAt ℝ d2ConeMap out x v) : fderiv ℝ d2ConeMap x v = out :=
  ((differentiable_d2ConeMap x).hasFDerivAt.hasLineDerivAt v).unique h

private theorem hasLineDerivAt_d2ConeMap_zero (u : ℂ) (v : CVector 2) :
    HasLineDerivAt ℝ d2ConeMap
      (d2Pair (v 1) (-(u * (starRingEnd ℂ) (v 0)))) (d2Pair 0 u) v := by
  apply hasLineDerivAt_d2ConeMap_of_entries
  intro i
  have hu := hasDerivAt_add_smul u (v 1)
  have hc : HasDerivAt (fun t : ℝ => (d2CosNorm ((0 : ℂ) + t • v 0) : ℂ)) 0 0 := by
    have h := hasFDerivAt_d2CosNorm_zero.hasLineDerivAt (v 0)
    convert! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h using 1
  have hg : HasDerivAt (fun t : ℝ => d2SincConj ((0 : ℂ) + t • v 0))
      ((starRingEnd ℂ) (v 0)) 0 := hasFDerivAt_d2SincConj_zero.hasLineDerivAt (v 0)
  fin_cases i
  · change HasDerivAt (fun t : ℝ => (u + t • v 1) * (d2CosNorm (0 + t • v 0) : ℂ))
      (v 1) 0
    convert! hu.mul hc using 1; simp [d2CosNorm]
  · convert! (hu.mul hg).neg using 1 <;> simp [d2Pair, d2ConeMap, d2SincConj]
    funext t
    simp only [Pi.neg_apply, Pi.mul_apply]

private theorem fderiv_d2ConeMap_zero (u : ℂ) (v : CVector 2) :
    fderiv ℝ d2ConeMap (d2Pair 0 u) v =
      d2Pair (v 1) (-(u * (starRingEnd ℂ) (v 0))) :=
  fderiv_d2ConeMap_eq_of_line (hasLineDerivAt_d2ConeMap_zero u v)

private theorem d2CosNorm_ofReal (r : ℝ) : d2CosNorm (r : ℂ) = Real.cos r := by
  simp only [d2CosNorm, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr, Real.cos_neg]

private theorem d2SincConj_ofReal (r : ℝ) : d2SincConj (r : ℂ) = (Real.sin r : ℂ) := by
  have habs : Real.sinc ‖(r : ℂ)‖ = Real.sinc r := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_nonpos hr, Real.sinc_neg]
  rw [d2SincConj, habs, Complex.conj_ofReal]
  by_cases hr : r = 0
  · subst r
    simp
  rw [Real.sinc_of_ne_zero hr]
  push_cast
  field_simp [hr]

private theorem hasLineDerivAt_d2CosNorm_real (r : ℝ) :
    HasLineDerivAt ℝ d2CosNorm (-Real.sin r) (r : ℂ) 1 := by
  change HasDerivAt (fun t : ℝ => d2CosNorm ((r : ℂ) + t • (1 : ℂ))) (-Real.sin r) 0
  have h : HasDerivAt (fun t : ℝ => Real.cos (r + t)) (-Real.sin r) 0 := by
    have hc := (Real.hasDerivAt_cos (r + 0)).comp_const_add r 0
    simpa only [add_zero] using hc
  apply h.congr_of_eventuallyEq
  filter_upwards [] with t
  rw [show (r : ℂ) + t • (1 : ℂ) = ((r + t : ℝ) : ℂ) by
    simp [Complex.real_smul]]
  exact d2CosNorm_ofReal (r + t)

private theorem hasLineDerivAt_d2SincConj_real (r : ℝ) :
    HasLineDerivAt ℝ d2SincConj (Real.cos r : ℂ) (r : ℂ) 1 := by
  change HasDerivAt (fun t : ℝ => d2SincConj ((r : ℂ) + t • (1 : ℂ))) (Real.cos r : ℂ) 0
  have h : HasDerivAt (fun t : ℝ => (Real.sin (r + t) : ℂ)) (Real.cos r : ℂ) 0 := by
    apply hasDerivAt_complexOfReal
    have hs := (Real.hasDerivAt_sin (r + 0)).comp_const_add r 0
    simpa only [add_zero] using hs
  apply h.congr_of_eventuallyEq
  filter_upwards [] with t
  rw [show (r : ℂ) + t • (1 : ℂ) = ((r + t : ℝ) : ℂ) by
    simp [Complex.real_smul]]
  exact d2SincConj_ofReal (r + t)

private theorem hasLineDerivAt_d2CosNorm_real_I {r : ℝ} (hr : 0 < r) :
    HasLineDerivAt ℝ d2CosNorm 0 (r : ℂ) Complex.I := by
  let ρ : ℝ → ℝ := fun t => Real.sqrt (r ^ 2 + t ^ 2)
  have hρ0 : ρ 0 = r := by simp [ρ, Real.sqrt_sq hr.le]
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hq : HasDerivAt (fun t : ℝ => r ^ 2 + t ^ 2) 0 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (r ^ 2)).add (hid.pow 2) using 1; simp
  have hρ : HasDerivAt ρ 0 0 := by
    simpa [ρ] using hq.sqrt (by positivity : r ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
  change HasDerivAt (fun t : ℝ => d2CosNorm ((r : ℂ) + t • Complex.I)) 0 0
  have hnorm : (fun t : ℝ => ‖(r : ℂ) + t • Complex.I‖) = ρ := by
    funext t
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one, zero_add, ρ]
    congr 2; ring
  have h : HasDerivAt (fun t => Real.cos (ρ t)) 0 0 := by
    simpa using hρ.cos
  apply h.congr_of_eventuallyEq
  filter_upwards [] with t
  exact congrArg Real.cos (congrFun hnorm t)

private theorem hasLineDerivAt_d2SincConj_real_I {r : ℝ} (hr : 0 < r) :
    HasLineDerivAt ℝ d2SincConj (-(Complex.I * (Real.sinc r : ℂ))) (r : ℂ) Complex.I := by
  let ρ : ℝ → ℝ := fun t => Real.sqrt (r ^ 2 + t ^ 2)
  have hρ0 : ρ 0 = r := by simp [ρ, Real.sqrt_sq hr.le]
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hq : HasDerivAt (fun t : ℝ => r ^ 2 + t ^ 2) 0 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (r ^ 2)).add (hid.pow 2) using 1; simp
  have hρ : HasDerivAt ρ 0 0 := by
    simpa [ρ] using hq.sqrt (by positivity : r ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
  have hnorm : (fun t : ℝ => ‖(r : ℂ) + t • Complex.I‖) = ρ := by
    funext t
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one, zero_add, ρ]
    congr 2; ring
  have houter := d2_hasDerivAt_sin_div (ρ 0) (by rw [hρ0]; exact hr.ne')
  have hquot : HasDerivAt (fun t => Real.sin (ρ t) / ρ t) 0 0 := by
    convert! houter.comp 0 hρ using 1; simp
  have hs : HasDerivAt (fun t => Real.sinc (ρ t)) 0 0 := by
    apply hquot.congr_of_eventuallyEq
    filter_upwards [] with t
    apply Real.sinc_of_ne_zero
    exact (Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos hr] : 0 < r ^ 2 + t ^ 2)).ne'
  have hsC : HasDerivAt (fun t => (Real.sinc (ρ t) : ℂ)) 0 0 :=
    hasDerivAt_complexOfReal hs
  have hconj : HasDerivAt (fun t : ℝ => (starRingEnd ℂ) ((r : ℂ) + t • Complex.I))
      (-Complex.I) 0 := by
    convert! Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_add_smul (r : ℂ) Complex.I) using 1
    simp
  change HasDerivAt (fun t : ℝ => d2SincConj ((r : ℂ) + t • Complex.I))
    (-(Complex.I * (Real.sinc r : ℂ))) 0
  have hprod := hsC.mul hconj
  have hprod' : HasDerivAt ((fun t => (Real.sinc (ρ t) : ℂ)) *
      (fun t => (starRingEnd ℂ) ((r : ℂ) + t • Complex.I)))
      (-(Complex.I * (Real.sinc r : ℂ))) 0 := by
    convert! hprod using 1; simp [hρ0]; ring
  apply hprod'.congr_of_eventuallyEq
  filter_upwards [] with t
  simp only [Pi.mul_apply, d2SincConj]
  rw [congrFun hnorm t]

private theorem hasLineDerivAt_d2ConeMap_aligned_real (r : ℝ) (u : ℂ) :
    HasLineDerivAt ℝ d2ConeMap
      (d2Pair (-(u * (Real.sin r : ℂ))) (-(u * (Real.cos r : ℂ))))
      (d2Pair (r : ℂ) u) (d2Pair 1 0) := by
  apply hasLineDerivAt_d2ConeMap_of_entries
  intro i
  have hu := hasDerivAt_add_smul u 0
  have hc : HasDerivAt (fun t : ℝ => (d2CosNorm ((r : ℂ) + t • (1 : ℂ)) : ℂ))
      (-(Real.sin r : ℂ)) 0 := by
    convert! hasDerivAt_complexOfReal (hasLineDerivAt_d2CosNorm_real r) using 1; simp
  have hg := hasLineDerivAt_d2SincConj_real r
  fin_cases i
  · convert! hu.mul hc using 1; simp [d2Pair, d2CosNorm]
  · convert! (hu.mul hg).neg using 1 <;> simp [d2Pair, d2ConeMap, d2SincConj]
    funext t
    simp only [Pi.neg_apply, Pi.mul_apply]

private theorem hasLineDerivAt_d2ConeMap_aligned_I {r : ℝ} (hr : 0 < r) (u : ℂ) :
    HasLineDerivAt ℝ d2ConeMap
      (d2Pair 0 (Complex.I * u * (Real.sinc r : ℂ)))
      (d2Pair (r : ℂ) u) (d2Pair Complex.I 0) := by
  apply hasLineDerivAt_d2ConeMap_of_entries
  intro i
  have hu := hasDerivAt_add_smul u 0
  have hc : HasDerivAt (fun t : ℝ => (d2CosNorm ((r : ℂ) + t • Complex.I) : ℂ)) 0 0 :=
    hasDerivAt_complexOfReal (hasLineDerivAt_d2CosNorm_real_I hr)
  have hg := hasLineDerivAt_d2SincConj_real_I hr
  fin_cases i
  · convert! hu.mul hc using 1; simp [d2Pair, d2CosNorm]
  · convert! (hu.mul hg).neg using 1 <;> simp [d2Pair, d2ConeMap, d2SincConj]
    funext t
    simp only [Pi.neg_apply, Pi.mul_apply]
    ring

private theorem hasLineDerivAt_d2ConeMap_aligned_u (r : ℝ) (u w : ℂ) :
    HasLineDerivAt ℝ d2ConeMap
      (d2Pair (w * (Real.cos r : ℂ)) (-(w * (Real.sin r : ℂ))))
      (d2Pair (r : ℂ) u) (d2Pair 0 w) := by
  apply hasLineDerivAt_d2ConeMap_of_entries
  intro i
  have hu := hasDerivAt_add_smul u w
  have hc : HasDerivAt (fun t : ℝ => (d2CosNorm ((r : ℂ) + t • (0 : ℂ)) : ℂ)) 0 0 := by
    convert! hasDerivAt_const (0 : ℝ) (d2CosNorm (r : ℂ) : ℂ) using 1; simp
  have hg : HasDerivAt (fun t : ℝ => d2SincConj ((r : ℂ) + t • (0 : ℂ))) 0 0 := by
    convert! hasDerivAt_const (0 : ℝ) (d2SincConj (r : ℂ)) using 1; simp
  fin_cases i
  · convert! hu.mul hc using 1; simp [d2Pair, d2CosNorm]
  · convert! (hu.mul hg).neg using 1 <;>
      simp [d2Pair, d2ConeMap, d2SincConj_ofReal]
    funext t
    simp only [Pi.neg_apply, Pi.mul_apply]
    rw [← Complex.ofReal_sin, ← d2SincConj_ofReal r, d2SincConj,
      Complex.norm_real, Real.norm_eq_abs, Complex.conj_ofReal]

private theorem fderiv_d2ConeMap_aligned_real (r : ℝ) (u : ℂ) :
    fderiv ℝ d2ConeMap (d2Pair (r : ℂ) u) (d2Pair 1 0) =
      d2Pair (-(u * (Real.sin r : ℂ))) (-(u * (Real.cos r : ℂ))) :=
  fderiv_d2ConeMap_eq_of_line (hasLineDerivAt_d2ConeMap_aligned_real r u)

private theorem fderiv_d2ConeMap_aligned_I {r : ℝ} (hr : 0 < r) (u : ℂ) :
    fderiv ℝ d2ConeMap (d2Pair (r : ℂ) u) (d2Pair Complex.I 0) =
      d2Pair 0 (Complex.I * u * (Real.sinc r : ℂ)) :=
  fderiv_d2ConeMap_eq_of_line (hasLineDerivAt_d2ConeMap_aligned_I hr u)

private theorem fderiv_d2ConeMap_aligned_u (r : ℝ) (u w : ℂ) :
    fderiv ℝ d2ConeMap (d2Pair (r : ℂ) u) (d2Pair 0 w) =
      d2Pair (w * (Real.cos r : ℂ)) (-(w * (Real.sin r : ℂ))) :=
  fderiv_d2ConeMap_eq_of_line (hasLineDerivAt_d2ConeMap_aligned_u r u w)

private noncomputable def d2RealBasis : Module.Basis (Fin 4) ℝ (CVector 2) :=
  (complexCoordinateBasis 2).toBasis.reindex finProdFinEquiv

private theorem d2RealBasis_repr (x : CVector 2) (k : Fin 4) :
    d2RealBasis.repr x k =
      if ((@finProdFinEquiv 2 2).symm k).2 = 0 then (x ((@finProdFinEquiv 2 2).symm k).1).re
      else (x ((@finProdFinEquiv 2 2).symm k).1).im := by
  rw [d2RealBasis, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply]
  rcases h : (@finProdFinEquiv 2 2).symm k with ⟨i, j⟩
  simp only
  fin_cases j <;> simp [complexCoordinateBasis_repr_apply,
    Complex.orthonormalBasisOneI_repr_apply]

private theorem d2RealBasis_apply (k : Fin 4) :
    d2RealBasis k = d2Pair
      (if ((@finProdFinEquiv 2 2).symm k).1 = 0 then
        if ((@finProdFinEquiv 2 2).symm k).2 = 0 then 1 else Complex.I else 0)
      (if ((@finProdFinEquiv 2 2).symm k).1 = 0 then 0 else
        if ((@finProdFinEquiv 2 2).symm k).2 = 0 then 1 else Complex.I) := by
  rw [d2RealBasis, Module.Basis.reindex_apply]
  rcases h : (@finProdFinEquiv 2 2).symm k with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [complexCoordinateBasis, d2Pair, Complex.orthonormalBasisOneI]
  all_goals
    ext i
    fin_cases i <;> simp

private theorem d2RealBasis_zero : d2RealBasis 0 = d2Pair 1 0 := by
  rw [d2RealBasis_apply, show (@finProdFinEquiv 2 2).symm 0 = (0, 0) by decide]
  rfl

private theorem d2RealBasis_one : d2RealBasis 1 = d2Pair Complex.I 0 := by
  rw [d2RealBasis_apply, show (@finProdFinEquiv 2 2).symm 1 = (0, 1) by decide]
  rfl

private theorem d2RealBasis_two : d2RealBasis 2 = d2Pair 0 1 := by
  rw [d2RealBasis_apply, show (@finProdFinEquiv 2 2).symm 2 = (1, 0) by decide]
  rfl

private theorem d2RealBasis_three : d2RealBasis 3 = d2Pair 0 Complex.I := by
  rw [d2RealBasis_apply, show (@finProdFinEquiv 2 2).symm 3 = (1, 1) by decide]
  rfl

private theorem d2RealBasis_repr_zero (x : CVector 2) :
    d2RealBasis.repr x 0 = (x 0).re := by
  rw [d2RealBasis_repr, show (@finProdFinEquiv 2 2).symm 0 = (0, 0) by decide]
  rfl

private theorem d2RealBasis_repr_one (x : CVector 2) :
    d2RealBasis.repr x 1 = (x 0).im := by
  rw [d2RealBasis_repr, show (@finProdFinEquiv 2 2).symm 1 = (0, 1) by decide]
  rfl

private theorem d2RealBasis_repr_two (x : CVector 2) :
    d2RealBasis.repr x 2 = (x 1).re := by
  rw [d2RealBasis_repr, show (@finProdFinEquiv 2 2).symm 2 = (1, 0) by decide]
  rfl

private theorem d2RealBasis_repr_three (x : CVector 2) :
    d2RealBasis.repr x 3 = (x 1).im := by
  rw [d2RealBasis_repr, show (@finProdFinEquiv 2 2).symm 3 = (1, 1) by decide]
  rfl

private theorem sinc₂_eq_cos_mul_sinc (r : ℝ) : sinc₂ r = Real.cos r * Real.sinc r := by
  by_cases hr : r = 0
  · subst r
    simp
  rw [sinc₂_of_ne_zero hr, Real.sinc_of_ne_zero hr, Real.sin_two_mul]
  field_simp [hr]

private theorem det_fderiv_d2ConeMap_aligned {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    (fderiv ℝ d2ConeMap (d2Pair (r : ℂ) (ρ : ℂ))).det =
      -(ρ ^ 2 * Real.cos r * Real.sinc r) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix d2RealBasis]
  have hM : LinearMap.toMatrix d2RealBasis d2RealBasis
      (fderiv ℝ d2ConeMap (d2Pair (r : ℂ) (ρ : ℂ))) =
        !![-(ρ * Real.sin r), 0, Real.cos r, 0;
          0, 0, 0, Real.cos r;
          -(ρ * Real.cos r), 0, -Real.sin r, 0;
          0, ρ * Real.sinc r, 0, -Real.sin r] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, d2RealBasis_zero, d2RealBasis_one,
        d2RealBasis_two, d2RealBasis_three, d2RealBasis_repr_zero,
        d2RealBasis_repr_one, d2RealBasis_repr_two, d2RealBasis_repr_three,
        fderiv_d2ConeMap_aligned_real, fderiv_d2ConeMap_aligned_I hr,
        fderiv_d2ConeMap_aligned_u, Complex.mul_re, Complex.mul_im,
        - Complex.ofReal_sin, - Complex.ofReal_cos]
  rw [hM]
  simp only [norm_det]
  linear_combination (-(ρ ^ 2 * Real.sinc r * Real.cos r)) * Real.sin_sq_add_cos_sq r

private theorem det_fderiv_d2ConeMap_zero (ρ : ℝ) :
    (fderiv ℝ d2ConeMap (d2Pair 0 (ρ : ℂ))).det = -(ρ ^ 2) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix d2RealBasis]
  have hM : LinearMap.toMatrix d2RealBasis d2RealBasis
      (fderiv ℝ d2ConeMap (d2Pair 0 (ρ : ℂ))) =
        !![0, 0, 1, 0;
          0, 0, 0, 1;
          -ρ, 0, 0, 0;
          0, ρ, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, d2RealBasis_zero, d2RealBasis_one,
        d2RealBasis_two, d2RealBasis_three, d2RealBasis_repr_zero,
        d2RealBasis_repr_one, d2RealBasis_repr_two, d2RealBasis_repr_three,
        fderiv_d2ConeMap_zero, Complex.mul_re, Complex.mul_im]
  rw [hM]
  simp only [norm_det]

private theorem det_fderiv_d2ConeMap_zero_any (u : ℂ) :
    (fderiv ℝ d2ConeMap (d2Pair 0 u)).det = -(‖u‖ ^ 2) := by
  have huSq : Complex.normSq u = ‖u‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
  have huR : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [← huSq, Complex.normSq_apply]
    ring
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix d2RealBasis]
  have hM : LinearMap.toMatrix d2RealBasis d2RealBasis
      (fderiv ℝ d2ConeMap (d2Pair 0 u)) =
        !![0, 0, 1, 0;
          0, 0, 0, 1;
          -u.re, -u.im, 0, 0;
          -u.im, u.re, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, d2RealBasis_zero, d2RealBasis_one,
        d2RealBasis_two, d2RealBasis_three, d2RealBasis_repr_zero,
        d2RealBasis_repr_one, d2RealBasis_repr_two, d2RealBasis_repr_three,
        fderiv_d2ConeMap_zero, Complex.mul_re, Complex.mul_im]
  rw [hM]
  simp only [norm_det]
  linear_combination -huR

private noncomputable def d2PhasePairCLM (a b : ℂ) : CVector 2 →L[ℝ] CVector 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => d2Pair (a * x 0) (b * x 1)
      map_add' := by
        intro x y
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp [d2Pair, mul_add]
      map_smul' := by
        intro r x
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp [d2Pair, Complex.real_smul] <;> ring }

@[simp] private theorem d2PhasePairCLM_apply (a b : ℂ) (x : CVector 2) :
    d2PhasePairCLM a b x = d2Pair (a * x 0) (b * x 1) := rfl

private theorem det_d2PhasePairCLM {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (d2PhasePairCLM a b).det = 1 := by
  have haSq : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha]; norm_num
  have hbSq : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb]; norm_num
  have haR : a.re ^ 2 + a.im ^ 2 = 1 := by
    simp only [Complex.normSq_apply] at haSq
    nlinarith
  have hbR : b.re ^ 2 + b.im ^ 2 = 1 := by
    simp only [Complex.normSq_apply] at hbSq
    nlinarith
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix d2RealBasis]
  have hM : LinearMap.toMatrix d2RealBasis d2RealBasis (d2PhasePairCLM a b) =
      !![a.re, -a.im, 0, 0;
        a.im, a.re, 0, 0;
        0, 0, b.re, -b.im;
        0, 0, b.im, b.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, d2RealBasis_zero, d2RealBasis_one,
        d2RealBasis_two, d2RealBasis_three, d2RealBasis_repr_zero,
        d2RealBasis_repr_one, d2RealBasis_repr_two, d2RealBasis_repr_three,
        d2PhasePairCLM_apply, Complex.mul_re, Complex.mul_im]
  rw [hM]
  simp only [norm_det]
  linear_combination (b.re ^ 2 + b.im ^ 2) * haR + hbR

private theorem d2ConeMap_phasePair (a b : ℂ) (ha : ‖a‖ = 1) (_hb : ‖b‖ = 1)
    (x : CVector 2) :
    d2ConeMap (d2PhasePairCLM a b x) =
      d2PhasePairCLM b (b * (starRingEnd ℂ) a) (d2ConeMap x) := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change b * x 1 * (Real.cos ‖a * x 0‖ : ℂ) = b * (x 1 * (Real.cos ‖x 0‖ : ℂ))
    rw [norm_mul, ha, one_mul]
    ring
  · change b * x 1 * (-(Real.sinc ‖a * x 0‖ : ℂ) * (starRingEnd ℂ) (a * x 0)) =
      b * (starRingEnd ℂ) a * (x 1 * (-(Real.sinc ‖x 0‖ : ℂ) * (starRingEnd ℂ) (x 0)))
    rw [norm_mul, ha, one_mul, map_mul]
    ring

private theorem det_fderiv_d2ConeMap_of_ne_zero {z u : ℂ} (hz : z ≠ 0) (hu : u ≠ 0) :
    (fderiv ℝ d2ConeMap (d2Pair z u)).det =
      (fderiv ℝ d2ConeMap (d2Pair (‖z‖ : ℂ) (‖u‖ : ℂ))).det := by
  let a : Circle := d2PhaseOf z hz
  let b : Circle := d2PhaseOf u hu
  have ha : ‖(a : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  have hb : ‖(b : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp b.property
  have hbc : ‖(b : ℂ) * (starRingEnd ℂ) (a : ℂ)‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, ha, hb, one_mul]
  let T := d2PhasePairCLM (a : ℂ) (b : ℂ)
  let S := d2PhasePairCLM (b : ℂ) ((b : ℂ) * (starRingEnd ℂ) (a : ℂ))
  have hT : T (d2Pair (‖z‖ : ℂ) (‖u‖ : ℂ)) = d2Pair z u := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · change (a : ℂ) * (‖z‖ : ℂ) = z
      rw [mul_comm]
      exact d2PhaseOf_mul_norm z hz
    · change (b : ℂ) * (‖u‖ : ℂ) = u
      rw [mul_comm]
      exact d2PhaseOf_mul_norm u hu
  have hleft₀ := (differentiable_d2ConeMap (T (d2Pair (‖z‖ : ℂ) (‖u‖ : ℂ)))).hasFDerivAt.comp
    (d2Pair (‖z‖ : ℂ) (‖u‖ : ℂ)) T.hasFDerivAt
  rw [hT] at hleft₀
  have hleft : HasFDerivAt (fun y => S (d2ConeMap y))
      ((fderiv ℝ d2ConeMap (d2Pair z u)).comp T)
      (d2Pair (‖z‖ : ℂ) (‖u‖ : ℂ)) := by
    apply hleft₀.congr_of_eventuallyEq
    filter_upwards [] with y
    change S (d2ConeMap y) = d2ConeMap (T y)
    exact (d2ConeMap_phasePair (a : ℂ) (b : ℂ) ha hb y).symm
  have hright := S.hasFDerivAt.comp (d2Pair (‖z‖ : ℂ) (‖u‖ : ℂ))
    (differentiable_d2ConeMap (d2Pair (‖z‖ : ℂ) (‖u‖ : ℂ))).hasFDerivAt
  have heq := hleft.unique hright
  have hd := congrArg (fun L : CVector 2 →L[ℝ] CVector 2 => L.det) heq
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, T, S, det_d2PhasePairCLM ha hb, det_d2PhasePairCLM hb hbc] at hd
  simpa using hd

private theorem d2_cos_pos_of_lt_pi_div_four {r : ℝ} (hr : 0 ≤ r)
    (hπ : r < Real.pi / 4) : 0 < Real.cos r := by
  have hcos : 1 / Real.sqrt 2 < Real.cos r := by
    rw [d2_one_div_sqrt_two, ← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hr (by nlinarith [Real.pi_pos]) hπ
  exact lt_trans (by positivity) hcos

theorem abs_det_fderiv_d2ConeMap {x : CVector 2} (hx : x ∈ d2ConeSource) :
    |(fderiv ℝ d2ConeMap x).det| = ‖x 1‖ ^ 2 * sinc₂ ‖x 0‖ := by
  have hxpair : d2Pair (x 0) (x 1) = x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  rw [← hxpair]
  by_cases hz : x 0 = 0
  · rw [hz, det_fderiv_d2ConeMap_zero_any]
    simp [abs_neg, abs_of_nonneg (sq_nonneg ‖x 1‖)]
  have hu : x 1 ≠ 0 := norm_ne_zero_iff.mp hx.2.1.ne'
  have hr : 0 < ‖x 0‖ := norm_pos_iff.mpr hz
  rw [det_fderiv_d2ConeMap_of_ne_zero hz hu, det_fderiv_d2ConeMap_aligned hr,
    show ‖x 1‖ ^ 2 * Real.cos ‖x 0‖ * Real.sinc ‖x 0‖ =
      ‖x 1‖ ^ 2 * (Real.cos ‖x 0‖ * Real.sinc ‖x 0‖) by ring,
    ← sinc₂_eq_cos_mul_sinc]
  have hzE : x 0 ∈ E_z := by
    simpa [E_z, Metric.mem_ball, dist_zero_right] using hx.1
  have hs : 0 < sinc₂ ‖x 0‖ := by
    have h := sinc₂_pos_of_mem_O_z (A := offdiagComplexLinearEquiv.symm (x 0))
      ⟨x 0, hzE, rfl⟩
    simpa using h
  rw [abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg ‖x 1‖) hs.le)]
  rfl

private theorem d2ExpSphere_norm (z : ℂ) : ‖(d2ExpSphere z : CVector 2)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (d2ExpSphere z).property

theorem d2ConeMap_injOn : Set.InjOn d2ConeMap d2ConeSource := by
  intro x hx y hy h
  have hux : x 1 ≠ 0 := norm_ne_zero_iff.mp hx.2.1.ne'
  have huy : y 1 ≠ 0 := norm_ne_zero_iff.mp hy.2.1.ne'
  have hnorm : ‖x 1‖ = ‖y 1‖ := by
    have hn := congrArg norm h
    simpa only [d2ConeMap, norm_smul, d2ExpSphere_norm, mul_one] using hn
  have hcx := d2_cos_pos_of_lt_pi_div_four (norm_nonneg (x 0)) hx.1
  have hcy := d2_cos_pos_of_lt_pi_div_four (norm_nonneg (y 0)) hy.1
  have h00 := congrArg (fun w : CVector 2 => w 0) h
  simp only [d2ConeMap_apply_zero] at h00
  have hnorm00 := congrArg norm h00
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hcx, abs_of_pos hcy] at hnorm00
  have hcos : Real.cos ‖x 0‖ = Real.cos ‖y 0‖ := by
    rw [hnorm] at hnorm00
    exact mul_left_cancel₀ (norm_pos_iff.mpr huy).ne' hnorm00
  have hr : ‖x 0‖ = ‖y 0‖ := by
    have ha := congrArg Real.arccos hcos
    rw [Real.arccos_cos (norm_nonneg (x 0)) (by nlinarith [hx.1, Real.pi_pos]),
      Real.arccos_cos (norm_nonneg (y 0)) (by nlinarith [hy.1, Real.pi_pos])] at ha
    exact ha
  have huv : x 1 = y 1 := by
    rw [hcos] at h00
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hcy.ne') h00
  have hq : (d2ExpSphere (x 0) : CVector 2) = d2ExpSphere (y 0) := by
    have hh := congrArg (fun w : CVector 2 => (x 1 : ℂ)⁻¹ • w) h
    simp only [d2ConeMap, smul_smul] at hh
    simpa only [huv, inv_mul_cancel₀ huy, one_smul] using hh
  have h11 := congrArg (fun w : CVector 2 => w 1) hq
  simp only [d2ExpSphere_apply_one] at h11
  rw [hr] at h11
  have hsinc : Real.sinc ‖y 0‖ ≠ 0 := by
    apply ne_of_gt (Real.sinc_pos _)
    rw [abs_of_nonneg (norm_nonneg (y 0))]
    exact lt_trans hy.1 (by nlinarith [Real.pi_pos])
  have hconj : (starRingEnd ℂ) (x 0) = (starRingEnd ℂ) (y 0) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hsinc)
    linear_combination -h11
  have hz : x 0 = y 0 := (starRingEnd ℂ).injective hconj
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact hz
  · exact huv

theorem d2ConeMap_image :
    d2ConeMap '' d2ConeSource =
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hu : x 1 ≠ 0 := norm_ne_zero_iff.mp hx.2.1.ne'
    let a : Circle := d2PhaseOf (x 1) hu
    have ha : ‖(a : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
    have hc : 1 / Real.sqrt 2 < Real.cos ‖x 0‖ := by
      rw [d2_one_div_sqrt_two, ← Real.cos_pi_div_four]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (norm_nonneg (x 0))
        (by nlinarith [Real.pi_pos]) hx.1
    have hcpos := d2_cos_pos_of_lt_pi_div_four (norm_nonneg (x 0)) hx.1
    refine ⟨‖x 1‖, ⟨hx.2.1, hx.2.2⟩,
      (d2PhaseSphere a (d2ExpSphere (x 0)) : CVector 2),
      ⟨d2PhaseSphere a (d2ExpSphere (x 0)), ?_, rfl⟩, ?_⟩
    · change 1 / Real.sqrt 2 < ‖(d2PhaseSphere a (d2ExpSphere (x 0))).1 0‖
      rw [d2PhaseSphere_apply, d2ExpSphere_apply_zero, norm_mul, ha, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
      exact hc
    · change (‖x 1‖ : ℝ) • ((a : ℂ) • (d2ExpSphere (x 0) : CVector 2)) =
        (x 1 : ℂ) • (d2ExpSphere (x 0) : CVector 2)
      rw [← smul_assoc]
      change ((‖x 1‖ : ℂ) * (a : ℂ)) • (d2ExpSphere (x 0) : CVector 2) = _
      rw [d2PhaseOf_mul_norm (x 1) hu]
  · rintro ⟨ρ, hρ, q, ⟨q0, hq0, rfl⟩, rfl⟩
    let U : MatrixUnitary 2 := d2UnitaryTriv (q0, 1)
    have hU : U ∈ d2UnitaryTarget := by
      rw [d2UnitaryTarget_eq_triv_image]
      exact ⟨(q0, 1), ⟨hq0, Set.mem_univ _⟩, rfl⟩
    let z : ℂ := d2ChartZ U
    let s : Circle := d2Phase ((U : CMatrix 2) 0 0)
    let u : ℂ := (ρ : ℂ) * (s : ℂ)
    have hs : ‖(s : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
    have hzE : z ∈ E_z := by
      rw [E_z, Metric.mem_ball, dist_zero_right, d2ChartZ_norm]
      exact d2ChartRadius_lt_pi_div_four hU
    have hu : ‖u‖ = ρ := by
      simp [u, hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
    have hq : (s : ℂ) • (d2ExpSphere z : CVector 2) = (q0 : CVector 2) := by
      have h := d2PhaseSphere_exp_chartZ U
      have hfirst : d2FirstColumn U = q0 := by simp [U]
      rw [hfirst] at h
      exact congrArg Subtype.val h
    refine ⟨d2Pair z u, ⟨?_, ?_, ?_⟩, ?_⟩
    · change ‖z‖ < Real.pi / 4
      simpa [E_z, Metric.mem_ball, dist_zero_right] using hzE
    · change 0 < ‖u‖
      rw [hu]
      exact hρ.1
    · change ‖u‖ < 1
      rw [hu]
      exact hρ.2
    · change ((ρ : ℂ) * (s : ℂ)) • (d2ExpSphere z : CVector 2) =
        (ρ : ℂ) • (q0 : CVector 2)
      rw [mul_smul, hq]

private noncomputable def d2PairL2Equiv : CVector 2 ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun p := d2Pair (WithLp.ofLp p).1 (WithLp.ofLp p).2
  left_inv x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl rfl
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl rfl
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, x 1)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (x 0, x 1)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 (x 0, x 1)), norm_nonneg x]

private noncomputable def d2PairMeasureEquiv : CVector 2 ≃ᵐ ℂ × ℂ :=
  d2PairL2Equiv.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (ℂ × ℂ)).symm

@[simp] private theorem d2PairMeasureEquiv_apply (x : CVector 2) :
    d2PairMeasureEquiv x = (x 0, x 1) := rfl

@[simp] private theorem d2PairMeasureEquiv_symm_apply (z u : ℂ) :
    d2PairMeasureEquiv.symm (z, u) = d2Pair z u := rfl

private theorem measurePreserving_d2PairMeasureEquiv :
    MeasurePreserving d2PairMeasureEquiv volume volume := by
  exact (WithLp.volume_preserving_ofLp ℂ ℂ).comp
    (LinearIsometryEquiv.measurePreserving d2PairL2Equiv)

def d2RadialSource : Set ℂ := {u | 0 < ‖u‖ ∧ ‖u‖ < 1}

private theorem d2PairMeasureEquiv_preimage :
    d2PairMeasureEquiv ⁻¹' (E_z ×ˢ d2RadialSource) = d2ConeSource := by
  ext x
  simp [d2PairMeasureEquiv_apply, d2ConeSource, d2RadialSource, E_z,
    Metric.mem_ball, dist_zero_right]

private theorem map_d2ConeMap_withDensity_abs_det :
    Measure.map d2ConeMap
      (((volume : Measure (CVector 2)).restrict d2ConeSource).withDensity
        (fun x => ENNReal.ofReal |(fderiv ℝ d2ConeMap x).det|)) =
      (volume : Measure (CVector 2)).restrict
        (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget)) := by
  rw [← d2ConeMap_image]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume
    isOpen_d2ConeSource.measurableSet.nullMeasurableSet
    (fun x _ => (hasFDerivAt_d2ConeMap x).hasFDerivWithinAt) d2ConeMap_injOn

private theorem d2ConeSource_density_simp :
    (((volume : Measure (CVector 2)).restrict d2ConeSource).withDensity
        (fun x => ENNReal.ofReal |(fderiv ℝ d2ConeMap x).det|)) =
      (((volume : Measure (CVector 2)).restrict d2ConeSource).withDensity
        (fun x => ENNReal.ofReal (‖x 1‖ ^ 2 * sinc₂ ‖x 0‖))) := by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem isOpen_d2ConeSource.measurableSet] with x hx
  rw [abs_det_fderiv_d2ConeMap hx]

private noncomputable def d2ZMeasure : Measure ℂ :=
  ((volume : Measure ℂ).restrict E_z).withDensity (fun z => ENNReal.ofReal (sinc₂ ‖z‖))

private noncomputable def d2UMeasure : Measure ℂ :=
  ((volume : Measure ℂ).restrict d2RadialSource).withDensity
    (fun u => ENNReal.ofReal (‖u‖ ^ 2))

private theorem map_d2PairMeasureEquiv_coneSource :
    Measure.map d2PairMeasureEquiv
      (((volume : Measure (CVector 2)).restrict d2ConeSource).withDensity
        (fun x => ENNReal.ofReal (‖x 1‖ ^ 2 * sinc₂ ‖x 0‖))) =
      d2ZMeasure.prod d2UMeasure := by
  have hRopen : IsOpen d2RadialSource :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmp := measurePreserving_d2PairMeasureEquiv.restrict_preimage
    (isOpen_E_z.measurableSet.prod hRopen.measurableSet)
  rw [d2PairMeasureEquiv_preimage] at hmp
  have hzmeas : Measurable (fun z : ℂ => ENNReal.ofReal (sinc₂ ‖z‖)) :=
    (ENNReal.continuous_ofReal.comp (continuous_sinc₂.comp continuous_norm)).measurable
  have humeas : Measurable (fun u : ℂ => ENNReal.ofReal (‖u‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  rw [d2ZMeasure, d2UMeasure, prod_withDensity hzmeas humeas,
    Measure.prod_restrict, ← Measure.volume_eq_prod ℂ ℂ]
  have hsource : Measurable (fun x : CVector 2 =>
      ENNReal.ofReal (‖x 1‖ ^ 2 * sinc₂ ‖x 0‖)) :=
    (ENNReal.continuous_ofReal.comp
      (((continuous_norm.comp (PiLp.continuous_apply 2 _ 1)).pow 2).mul
        (continuous_sinc₂.comp (continuous_norm.comp (PiLp.continuous_apply 2 _ 0))))).measurable
  rw [map_withDensity_of_measurePreserving d2PairMeasureEquiv hmp _ hsource]
  congr 1
  funext p
  rcases p with ⟨z, u⟩
  simp only [d2PairMeasureEquiv_symm_apply, d2Pair_apply_zero, d2Pair_apply_one]
  rw [ENNReal.ofReal_mul (sq_nonneg ‖u‖), mul_comm]

abbrev D2RadialPoint := {u : ({0}ᶜ : Set ℂ) // ‖u.1‖ < 1}

private noncomputable def d2RadialPolarMap (u : D2RadialPoint) :
    Metric.sphere (0 : ℂ) 1 × Set.Ioi (0 : ℝ) := homeomorphUnitSphereProd ℂ u.1

private theorem measurable_d2RadialPolarMap : Measurable d2RadialPolarMap :=
  (homeomorphUnitSphereProd ℂ).measurable.comp measurable_subtype_coe

private noncomputable def d2RadialMeasure : Measure D2RadialPoint :=
  (((volume : Measure ℂ).comap Subtype.val).withDensity
    (fun u : ({0}ᶜ : Set ℂ) => ENNReal.ofReal (‖u.1‖ ^ 2))).comap Subtype.val

private theorem volumeIoiPow_one_withDensity_sq :
    (Measure.volumeIoiPow 1).withDensity (fun r => ENNReal.ofReal (r.1 ^ 2)) =
      Measure.volumeIoiPow 3 := by
  rw [Measure.volumeIoiPow, Measure.volumeIoiPow,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext r
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (pow_nonneg r.2.le 1)]
  congr 1
  ring

private theorem map_d2PolarWeighted_unrestricted :
    Measure.map (homeomorphUnitSphereProd ℂ)
      (((volume : Measure ℂ).comap Subtype.val).withDensity
        (fun u : ({0}ᶜ : Set ℂ) => ENNReal.ofReal (‖u.1‖ ^ 2))) =
      (sphereSurface ℂ).prod (Measure.volumeIoiPow 3) := by
  have hp : MeasurePreserving (homeomorphUnitSphereProd ℂ)
      ((volume : Measure ℂ).comap Subtype.val)
      ((sphereSurface ℂ).prod (Measure.volumeIoiPow 1)) := by
    simpa [sphereSurface, finrank_real_of_complex] using
      (volume : Measure ℂ).measurePreserving_homeomorphUnitSphereProd
  have h := map_withDensity_of_measurePreserving
    (homeomorphUnitSphereProd ℂ).toMeasurableEquiv hp
    (fun u : ({0}ᶜ : Set ℂ) => ENNReal.ofReal (‖u.1‖ ^ 2)) (by fun_prop)
  change Measure.map (homeomorphUnitSphereProd ℂ).toMeasurableEquiv
    (((volume : Measure ℂ).comap Subtype.val).withDensity
      (fun u : ({0}ᶜ : Set ℂ) => ENNReal.ofReal (‖u.1‖ ^ 2))) = _
  rw [h]
  simp only [Homeomorph.toMeasurableEquiv_symm_coe, homeomorphUnitSphereProd_symm_apply_coe,
    norm_smul]
  have hd : (fun p : Metric.sphere (0 : ℂ) 1 × Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal ((‖(p.2.1 : ℝ)‖ * ‖(p.1 : ℂ)‖) ^ 2)) =
      (fun p => ENNReal.ofReal (p.2.1 ^ 2)) := by
    funext p
    rw [mem_sphere_zero_iff_norm.mp p.1.property, mul_one,
      Real.norm_of_nonneg p.2.2.le]
  rw [hd, ← prod_withDensity_right (by fun_prop : Measurable
    (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2))),
    volumeIoiPow_one_withDensity_sq]

private theorem map_d2RadialPolarMap :
    Measure.map d2RadialPolarMap d2RadialMeasure =
      (sphereSurface ℂ).prod ((Measure.volumeIoiPow 3).restrict
        (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) := by
  let R : Set ({0}ᶜ : Set ℂ) := {u | ‖u.1‖ < 1}
  let T : Set (Metric.sphere (0 : ℂ) 1 × Set.Ioi (0 : ℝ)) :=
    Set.univ ×ˢ Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ))
  have hR : MeasurableSet R := by
    exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const |>.measurableSet
  have hT : MeasurableSet T := MeasurableSet.univ.prod measurableSet_Iio
  have hpre : (homeomorphUnitSphereProd ℂ) ⁻¹' T = R := by
    ext u
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_Iio, R, T]
    change (homeomorphUnitSphereProd ℂ u).2.1 < (1 : ℝ) ↔ ‖u.1‖ < 1
    rw [homeomorphUnitSphereProd_apply_snd_coe]
  have hval : Measure.map (Subtype.val : D2RadialPoint → ({0}ᶜ : Set ℂ)) d2RadialMeasure =
      (((volume : Measure ℂ).comap Subtype.val).withDensity
        (fun u : ({0}ᶜ : Set ℂ) => ENNReal.ofReal (‖u.1‖ ^ 2))).restrict R := by
    exact map_comap_subtype_coe hR _
  change Measure.map ((homeomorphUnitSphereProd ℂ) ∘
    (Subtype.val : D2RadialPoint → ({0}ᶜ : Set ℂ))) d2RadialMeasure =
      (sphereSurface ℂ).prod ((Measure.volumeIoiPow 3).restrict
        (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ))))
  rw [← Measure.map_map (homeomorphUnitSphereProd ℂ).measurable measurable_subtype_coe,
    hval, ← hpre, ← Measure.restrict_map (homeomorphUnitSphereProd ℂ).measurable hT,
    map_d2PolarWeighted_unrestricted]
  let : IsFiniteMeasure (sphereSurface ℂ) := by
    unfold sphereSurface
    infer_instance
  let : SFinite (sphereSurface ℂ) := inferInstance
  simpa only [Measure.restrict_univ] using
    (Measure.prod_restrict (μ := sphereSurface ℂ) (ν := Measure.volumeIoiPow 3)
      Set.univ (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))).symm

private noncomputable def d2CircleRepack : Metric.sphere (0 : ℂ) 1 ≃ᵐ Circle where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := continuous_subtype_val.measurable.subtype_mk
  measurable_invFun := continuous_subtype_val.measurable.subtype_mk

private noncomputable def d2CircleSurfaceMeasure : Measure Circle :=
  Measure.map d2CircleRepack (sphereSurface ℂ)

private theorem d2CircleSurfaceMeasure_univ :
    d2CircleSurfaceMeasure Set.univ = sphereSurface ℂ Set.univ := by
  rw [d2CircleSurfaceMeasure, Measure.map_apply d2CircleRepack.measurable MeasurableSet.univ,
    Set.preimage_univ]

private theorem d2RadialMass :
    ((Measure.volumeIoiPow 3).restrict
      (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) Set.univ =
      ENNReal.ofReal (1 / 4 : ℝ) := by
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.volumeIoiPow_apply_Iio]
  norm_num

private noncomputable def d2RadialPack (u : ℂ) : D2RadialPoint :=
  if h : 0 < ‖u‖ ∧ ‖u‖ < 1 then ⟨⟨u, norm_ne_zero_iff.mp h.1.ne'⟩, h.2⟩ else
    ⟨⟨1 / 2, by norm_num⟩, by norm_num [Complex.norm_eq_sqrt_sq_add_sq]⟩

private theorem d2RadialPack_of_mem {u : ℂ} (hu : u ∈ d2RadialSource) :
    d2RadialPack u = ⟨⟨u, norm_ne_zero_iff.mp hu.1.ne'⟩, hu.2⟩ := by
  have hu' : 0 < ‖u‖ ∧ ‖u‖ < 1 := hu
  rw [d2RadialPack, dite_eq_left hu']

private theorem measurable_d2RadialPack : Measurable d2RadialPack := by
  unfold d2RadialPack
  have hR : MeasurableSet {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm |>.inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have h := Measurable.dite (s := {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1})
    (f := fun u : {u : ℂ // 0 < ‖u‖ ∧ ‖u‖ < 1} =>
      (⟨⟨u.1, norm_ne_zero_iff.mp u.2.1.ne'⟩, u.2.2⟩ : D2RadialPoint))
    (g := fun _ : {u : ℂ // ¬(0 < ‖u‖ ∧ ‖u‖ < 1)} =>
      (⟨⟨1 / 2, by norm_num⟩, by norm_num [Complex.norm_eq_sqrt_sq_add_sq]⟩ : D2RadialPoint))
    (by
      apply Measurable.subtype_mk
      exact continuous_subtype_val.measurable.subtype_mk)
    measurable_const hR
  exact h

private noncomputable def d2RadialVal (u : D2RadialPoint) : ℂ := u.1.1

private theorem measurable_d2RadialVal : Measurable d2RadialVal :=
  measurable_subtype_coe.comp measurable_subtype_coe

private theorem map_d2RadialVal : Measure.map d2RadialVal d2RadialMeasure = d2UMeasure := by
  let R : Set ({0}ᶜ : Set ℂ) := {u | ‖u.1‖ < 1}
  have hR : MeasurableSet R := by
    exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const |>.measurableSet
  change MeasurableSet {u : ({0}ᶜ : Set ℂ) | ‖u.1‖ < 1} at hR
  ext B hB
  rw [d2RadialMeasure, Measure.map_apply measurable_d2RadialVal hB]
  refine ((MeasurableEmbedding.subtype_coe hR).comap_apply _ _).trans ?_
  rw [withDensity_apply _ (hR.subtype_image (measurable_d2RadialVal hB))]
  change (∫⁻ a : ({0}ᶜ : Set ℂ) in Subtype.val '' d2RadialVal ⁻¹' B,
    (fun u : ℂ => ENNReal.ofReal (‖u‖ ^ 2)) a.1 ∂(volume.comap Subtype.val)) = d2UMeasure B
  rw [setLIntegral_subtype (measurableSet_singleton 0).compl
    (Subtype.val '' d2RadialVal ⁻¹' B) (fun u : ℂ => ENNReal.ofReal (‖u‖ ^ 2))]
  rw [d2UMeasure, withDensity_apply _ hB, Measure.restrict_restrict hB]
  have hset : Subtype.val '' Subtype.val '' d2RadialVal ⁻¹' B = B ∩ d2RadialSource := by
    ext u
    simp [d2RadialVal, d2RadialSource, and_comm]
  rw [hset]

private theorem d2ZMeasure_univ_lt_top : d2ZMeasure Set.univ < ∞ := by
  have hbound : d2ZMeasure Set.univ ≤ (volume : Measure ℂ) E_z := by
    rw [d2ZMeasure, withDensity_apply _ MeasurableSet.univ]
    calc
      (∫⁻ z in Set.univ, ENNReal.ofReal (sinc₂ ‖z‖) ∂(volume : Measure ℂ).restrict E_z) ≤
          ∫⁻ _ in Set.univ, 1 ∂(volume : Measure ℂ).restrict E_z := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal (sinc₂ ‖z‖) ≤ 1
        rw [sinc₂_eq_real_sinc]
        simpa using ENNReal.ofReal_le_ofReal (Real.sinc_le_one (2 * ‖z‖))
      _ = (volume : Measure ℂ).restrict E_z Set.univ := by simp
      _ = (volume : Measure ℂ) E_z := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  apply hbound.trans_lt
  simpa [E_z] using (measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := (0 : ℂ))
    (r := Real.pi / 4))

private theorem d2UMeasure_univ_lt_top : d2UMeasure Set.univ < ∞ := by
  have hRopen : IsOpen d2RadialSource :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hvol : (volume : Measure ℂ) d2RadialSource < ∞ := by
    apply (measure_mono (show d2RadialSource ⊆ Metric.ball 0 1 by
      intro u hu
      simpa [Metric.mem_ball, dist_zero_right] using hu.2)).trans_lt
    exact measure_ball_lt_top
  have hbound : d2UMeasure Set.univ ≤ (volume : Measure ℂ) d2RadialSource := by
    rw [d2UMeasure, withDensity_apply _ MeasurableSet.univ]
    calc
      (∫⁻ u in Set.univ, ENNReal.ofReal (‖u‖ ^ 2) ∂(volume : Measure ℂ).restrict d2RadialSource) ≤
          ∫⁻ _ in Set.univ, 1 ∂(volume : Measure ℂ).restrict d2RadialSource := by
        apply lintegral_mono_ae
        rw [Measure.restrict_univ]
        apply ae_restrict_of_forall_mem hRopen.measurableSet
        intro u hu
        change 0 < ‖u‖ ∧ ‖u‖ < 1 at hu
        have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖u‖, hu.2]
        simpa using ENNReal.ofReal_le_ofReal hsq
      _ = (volume : Measure ℂ).restrict d2RadialSource Set.univ := by simp
      _ = (volume : Measure ℂ) d2RadialSource := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact hbound.trans_lt hvol

private theorem d2RadialMeasure_univ_lt_top : d2RadialMeasure Set.univ < ∞ := by
  have h := d2UMeasure_univ_lt_top
  rw [← map_d2RadialVal] at h
  rwa [Measure.map_apply measurable_d2RadialVal MeasurableSet.univ, Set.preimage_univ] at h

noncomputable def d2SurfaceChart (p : ℂ × Circle) : CSphere 2 :=
  d2PhaseSphere p.2 (d2ExpSphere p.1)

private theorem measurable_d2SurfaceChart : Measurable d2SurfaceChart := by
  change Measurable (fun p : ℂ × Circle => d2PhaseSphere p.2 (d2ExpSphere p.1))
  exact continuous_d2PhaseSphere.measurable.comp
    (measurable_snd.prodMk (continuous_d2ExpSphere.measurable.comp measurable_fst))

private noncomputable def d2SurfacePolarMap (p : ℂ × D2RadialPoint) :
    CSphere 2 × Set.Ioi (0 : ℝ) :=
  (d2SurfaceChart (p.1, d2CircleRepack (d2RadialPolarMap p.2).1),
    (d2RadialPolarMap p.2).2)

private theorem measurable_d2SurfacePolarMap : Measurable d2SurfacePolarMap := by
  have hp : Measurable (fun p : ℂ × D2RadialPoint => d2RadialPolarMap p.2) :=
    measurable_d2RadialPolarMap.comp measurable_snd
  exact (measurable_d2SurfaceChart.comp (measurable_fst.prodMk
    (d2CircleRepack.measurable.comp (measurable_fst.comp hp)))).prodMk
      (measurable_snd.comp hp)

private noncomputable def d2SurfacePolarAmbient (p : ℂ × ℂ) :
    CSphere 2 × Set.Ioi (0 : ℝ) := d2SurfacePolarMap (p.1, d2RadialPack p.2)

private theorem measurable_d2SurfacePolarAmbient : Measurable d2SurfacePolarAmbient :=
  measurable_d2SurfacePolarMap.comp (measurable_fst.prodMk
    (measurable_d2RadialPack.comp measurable_snd))

private theorem d2CircleSurfaceMeasure_univ_lt_top : d2CircleSurfaceMeasure Set.univ < ∞ := by
  rw [d2CircleSurfaceMeasure_univ]
  exact sphereSurface_univ_lt_top ℂ

private theorem map_d2SurfacePolarMap :
    Measure.map d2SurfacePolarMap (d2ZMeasure.prod d2RadialMeasure) =
      (Measure.map d2SurfaceChart (d2ZMeasure.prod d2CircleSurfaceMeasure)).prod
        ((Measure.volumeIoiPow 3).restrict
          (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) := by
  let : IsFiniteMeasure d2RadialMeasure := ⟨d2RadialMeasure_univ_lt_top⟩
  let : SFinite d2RadialMeasure := inferInstance
  let : IsFiniteMeasure d2ZMeasure := ⟨d2ZMeasure_univ_lt_top⟩
  let : SFinite d2ZMeasure := inferInstance
  let : IsFiniteMeasure (sphereSurface ℂ) := by
    unfold sphereSurface
    infer_instance
  let : SFinite (sphereSurface ℂ) := inferInstance
  let : IsFiniteMeasure d2CircleSurfaceMeasure := ⟨d2CircleSurfaceMeasure_univ_lt_top⟩
  let : SFinite d2CircleSurfaceMeasure := inferInstance
  have hfun : (d2SurfacePolarMap : ℂ × D2RadialPoint → CSphere 2 × Set.Ioi (0 : ℝ)) =
      ((Prod.map d2SurfaceChart (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))) ∘
        (@MeasurableEquiv.prodAssoc ℂ Circle (Set.Ioi (0 : ℝ))).symm) ∘
          ((Prod.map (id : ℂ → ℂ)
            (Prod.map d2CircleRepack (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)))) ∘
            (Prod.map (id : ℂ → ℂ) d2RadialPolarMap)) := by
    funext p
    rfl
  let R : Measure (Set.Ioi (0 : ℝ)) := (Measure.volumeIoiPow 3).restrict
    (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))
  let : IsFiniteMeasure R := ⟨by
    dsimp [R]
    rw [d2RadialMass]
    simp⟩
  let : SFinite R := inferInstance
  have hpolar : MeasurePreserving (Prod.map (id : ℂ → ℂ) d2RadialPolarMap)
      (d2ZMeasure.prod d2RadialMeasure) (d2ZMeasure.prod ((sphereSurface ℂ).prod R)) := by
    have hp : MeasurePreserving d2RadialPolarMap d2RadialMeasure
        ((sphereSurface ℂ).prod R) := by
      dsimp [R]
      exact ⟨measurable_d2RadialPolarMap, map_d2RadialPolarMap⟩
    simpa using (MeasurePreserving.id d2ZMeasure).prod hp
  have hrepack : MeasurePreserving (Prod.map (id : ℂ → ℂ)
      (Prod.map d2CircleRepack (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))))
      (d2ZMeasure.prod ((sphereSurface ℂ).prod R))
      (d2ZMeasure.prod (d2CircleSurfaceMeasure.prod R)) := by
    have hp : MeasurePreserving (Prod.map d2CircleRepack (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)))
        ((sphereSurface ℂ).prod R) (d2CircleSurfaceMeasure.prod R) := by
      refine ⟨d2CircleRepack.measurable.prodMap measurable_id, ?_⟩
      rw [← Measure.map_prod_map _ _ d2CircleRepack.measurable measurable_id,
        d2CircleSurfaceMeasure, Measure.map_id]
    simpa using (MeasurePreserving.id d2ZMeasure).prod hp
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc.symm)
      (d2ZMeasure.prod (d2CircleSurfaceMeasure.prod R))
      ((d2ZMeasure.prod d2CircleSurfaceMeasure).prod R) :=
    (MeasureTheory.measurePreserving_prodAssoc d2ZMeasure d2CircleSurfaceMeasure R).symm
  have hchart : MeasurePreserving (Prod.map d2SurfaceChart (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)))
      ((d2ZMeasure.prod d2CircleSurfaceMeasure).prod R)
      ((Measure.map d2SurfaceChart (d2ZMeasure.prod d2CircleSurfaceMeasure)).prod R) := by
    refine ⟨measurable_d2SurfaceChart.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_d2SurfaceChart measurable_id, Measure.map_id]
  have hcomp := hchart.comp (hassoc.comp (hrepack.comp hpolar))
  rw [hfun]
  exact hcomp.map_eq

private theorem d2ConePolarSource_image :
    (Subtype.val '' ((homeomorphUnitSphereProd (CVector 2)) ⁻¹'
      (d2SphericalTarget ×ˢ Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ))))) =
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyS, hyR⟩, rfl⟩
    refine ⟨(homeomorphUnitSphereProd (CVector 2) y).2.1,
      ⟨(homeomorphUnitSphereProd (CVector 2) y).2.2, hyR⟩,
      (homeomorphUnitSphereProd (CVector 2) y).1,
      ⟨(homeomorphUnitSphereProd (CVector 2) y).1, hyS, rfl⟩, ?_⟩
    rw [← (homeomorphUnitSphereProd (CVector 2)).symm_apply_apply y,
      homeomorphUnitSphereProd_symm_apply_coe,
      (homeomorphUnitSphereProd (CVector 2)).apply_symm_apply]
  · rintro ⟨ρ, hρ, q, ⟨q0, hq0, rfl⟩, rfl⟩
    let y := (homeomorphUnitSphereProd (CVector 2)).symm
      (q0, (⟨ρ, hρ.1⟩ : Set.Ioi (0 : ℝ)))
    have hy : (homeomorphUnitSphereProd (CVector 2)) y = (q0, ⟨ρ, hρ.1⟩) :=
      (homeomorphUnitSphereProd (CVector 2)).apply_symm_apply _
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · change (homeomorphUnitSphereProd (CVector 2) y).1 ∈ d2SphericalTarget
      rw [hy]
      exact hq0
    · change (homeomorphUnitSphereProd (CVector 2) y).2 ∈
        Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ))
      rw [hy]
      exact hρ.2
    · change y.1 = ρ • (q0 : CVector 2)
      dsimp [y]
      rw [homeomorphUnitSphereProd_symm_apply_coe]

private theorem map_d2ConeTargetPolar :
    Measure.map (homeomorphUnitSphereProd (CVector 2))
      (((volume : Measure (CVector 2)).comap Subtype.val).restrict
        ((homeomorphUnitSphereProd (CVector 2)) ⁻¹'
          (d2SphericalTarget ×ˢ Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ))))) =
      ((sphereSurface (CVector 2)).restrict d2SphericalTarget).prod
        ((Measure.volumeIoiPow 3).restrict
          (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) := by
  have hT : MeasurableSet (d2SphericalTarget ×ˢ
    Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ))) :=
    isOpen_d2SphericalTarget.measurableSet.prod measurableSet_Iio
  have hp := (volume : Measure (CVector 2)).measurePreserving_homeomorphUnitSphereProd
  have hr := hp.restrict_preimage hT
  let : IsFiniteMeasure (sphereSurface (CVector 2)) := by
    unfold sphereSurface
    infer_instance
  let : SFinite (sphereSurface (CVector 2)) := inferInstance
  rw [Measure.prod_restrict]
  norm_num [finrank_real_CVector] at hr
  exact hr.map_eq

private theorem d2ConeMap_polar {x : CVector 2} (hx : x ∈ d2ConeSource)
    (hn : d2ConeMap x ≠ 0) :
    (homeomorphUnitSphereProd (CVector 2)) ⟨d2ConeMap x, hn⟩ =
      d2SurfacePolarAmbient (d2PairMeasureEquiv x) := by
  have hu : x 1 ∈ d2RadialSource := ⟨hx.2.1, hx.2.2⟩
  have hrad : (d2RadialPolarMap (d2RadialPack (x 1))).2.1 •
      ((d2RadialPolarMap (d2RadialPack (x 1))).1 : ℂ) = x 1 := by
    have h := congrArg Subtype.val
      ((homeomorphUnitSphereProd ℂ).symm_apply_apply (d2RadialPack (x 1)).1)
    simpa only [d2RadialPolarMap, homeomorphUnitSphereProd_symm_apply_coe,
      d2RadialPack_of_mem hu] using h
  have hinv : (homeomorphUnitSphereProd (CVector 2)).symm
      (d2SurfacePolarAmbient (d2PairMeasureEquiv x)) = ⟨d2ConeMap x, hn⟩ := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    change (d2RadialPolarMap (d2RadialPack (x 1))).2.1 •
      ((d2CircleRepack (d2RadialPolarMap (d2RadialPack (x 1))).1 : ℂ) •
        (d2ExpSphere (x 0) : CVector 2)) = (x 1 : ℂ) • (d2ExpSphere (x 0) : CVector 2)
    rw [← smul_assoc]
    exact congrArg (fun u : ℂ => u • (d2ExpSphere (x 0) : CVector 2)) hrad
  rw [← hinv]
  exact (homeomorphUnitSphereProd (CVector 2)).apply_symm_apply _

private theorem map_d2ConePolarAmbient :
    Measure.map d2SurfacePolarAmbient (d2ZMeasure.prod d2UMeasure) =
      ((sphereSurface (CVector 2)).restrict d2SphericalTarget).prod
        ((Measure.volumeIoiPow 3).restrict
          (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) := by
  let R : Set ({0}ᶜ : Set (CVector 2)) :=
    (homeomorphUnitSphereProd (CVector 2)) ⁻¹'
      (d2SphericalTarget ×ˢ Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))
  have hR : MeasurableSet R :=
    (homeomorphUnitSphereProd (CVector 2)).measurable
      (isOpen_d2SphericalTarget.measurableSet.prod measurableSet_Iio)
  have hpre : R = Subtype.val ⁻¹'
      (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget)) := by
    rw [← d2ConePolarSource_image, preimage_image_eq _ Subtype.val_injective]
  have hcone : MeasurableSet
      (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget)) := by
    rw [← d2ConePolarSource_image]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).measurableSet_image' hR
  have hnonzero : Set.Ioo (0 : ℝ) 1 •
      ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget) ⊆ {0}ᶜ := by
    rintro x ⟨ρ, hρ, q, ⟨q0, hq0, rfl⟩, rfl⟩
    change ρ • (q0 : CVector 2) ≠ 0
    apply smul_ne_zero hρ.1.ne'
    apply norm_ne_zero_iff.mp
    rw [mem_sphere_zero_iff_norm.mp q0.property]
    norm_num
  have hval : Measure.map (Subtype.val : ({0}ᶜ : Set (CVector 2)) → CVector 2)
      (((volume : Measure (CVector 2)).comap Subtype.val).restrict R) =
      (volume : Measure (CVector 2)).restrict
        (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget)) := by
    rw [hpre, ← Measure.restrict_map measurable_subtype_coe hcone,
      map_comap_subtype_coe (measurableSet_singleton 0).compl,
      Measure.restrict_restrict_of_subset hnonzero]
  classical
  let W : Measure (CVector 2) :=
    ((volume : Measure (CVector 2)).restrict d2ConeSource).withDensity
      (fun x => ENNReal.ofReal |(fderiv ℝ d2ConeMap x).det|)
  let N : Measure ({0}ᶜ : Set (CVector 2)) :=
    ((volume : Measure (CVector 2)).comap Subtype.val).restrict R
  have hW : Measure.map d2PairMeasureEquiv W = d2ZMeasure.prod d2UMeasure := by
    dsimp [W]
    rw [d2ConeSource_density_simp]
    exact map_d2PairMeasureEquiv_coneSource
  have hconeMap : Measure.map d2ConeMap W =
      (volume : Measure (CVector 2)).restrict
        (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget)) := by
    exact map_d2ConeMap_withDensity_abs_det
  have hN : Measure.map (Subtype.val : ({0}ᶜ : Set (CVector 2)) → CVector 2) N =
      (volume : Measure (CVector 2)).restrict
        (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget)) := hval
  have hpolar : Measure.map (homeomorphUnitSphereProd (CVector 2)) N =
      ((sphereSurface (CVector 2)).restrict d2SphericalTarget).prod
        ((Measure.volumeIoiPow 3).restrict
          (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) :=
    map_d2ConeTargetPolar
  rw [← hW, Measure.map_map measurable_d2SurfacePolarAmbient d2PairMeasureEquiv.measurable]
  apply Measure.ext
  intro T hT
  let A : Set (CVector 2) := Subtype.val ''
    ((homeomorphUnitSphereProd (CVector 2)) ⁻¹' T)
  have hA : MeasurableSet A :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).measurableSet_image'
      ((homeomorphUnitSphereProd (CVector 2)).measurable hT)
  have hpreA : Subtype.val ⁻¹' A = (homeomorphUnitSphereProd (CVector 2)) ⁻¹' T := by
    exact preimage_image_eq _ Subtype.val_injective
  have hmem : ∀ᵐ x ∂W, x ∈ d2ConeSource := by
    dsimp [W]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem isOpen_d2ConeSource.measurableSet)
  have hset : (d2SurfacePolarAmbient ∘ d2PairMeasureEquiv) ⁻¹' T =ᵐ[W]
      d2ConeMap ⁻¹' A := by
    filter_upwards [hmem] with x hx
    have hn : d2ConeMap x ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [d2ConeMap, norm_smul, d2ExpSphere_norm, mul_one]
      exact hx.2.1.ne'
    have hp := d2ConeMap_polar hx hn
    change (d2SurfacePolarAmbient (d2PairMeasureEquiv x) ∈ T) ↔ (d2ConeMap x ∈ A)
    constructor
    · intro hs
      refine ⟨⟨d2ConeMap x, hn⟩, ?_, rfl⟩
      change (homeomorphUnitSphereProd (CVector 2)) ⟨d2ConeMap x, hn⟩ ∈ T
      rwa [hp]
    · rintro ⟨y, hy, hyx⟩
      have hy' : y = ⟨d2ConeMap x, hn⟩ := Subtype.ext hyx
      change (homeomorphUnitSphereProd (CVector 2)) y ∈ T at hy
      rw [hy', hp] at hy
      exact hy
  calc
    Measure.map (d2SurfacePolarAmbient ∘ d2PairMeasureEquiv) W T =
        W ((d2SurfacePolarAmbient ∘ d2PairMeasureEquiv) ⁻¹' T) :=
      Measure.map_apply (measurable_d2SurfacePolarAmbient.comp d2PairMeasureEquiv.measurable) hT
    _ = W (d2ConeMap ⁻¹' A) := measure_congr hset
    _ = Measure.map d2ConeMap W A :=
      (Measure.map_apply differentiable_d2ConeMap.continuous.measurable hA).symm
    _ = (volume : Measure (CVector 2)).restrict
        (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSphere 2 → CVector 2) '' d2SphericalTarget)) A := by
      rw [hconeMap]
    _ = Measure.map (Subtype.val : ({0}ᶜ : Set (CVector 2)) → CVector 2) N A := by rw [hN]
    _ = N (Subtype.val ⁻¹' A) := Measure.map_apply measurable_subtype_coe hA
    _ = N ((homeomorphUnitSphereProd (CVector 2)) ⁻¹' T) := by rw [hpreA]
    _ = Measure.map (homeomorphUnitSphereProd (CVector 2)) N T :=
      (Measure.map_apply (homeomorphUnitSphereProd (CVector 2)).measurable hT).symm
    _ = (((sphereSurface (CVector 2)).restrict d2SphericalTarget).prod
        ((Measure.volumeIoiPow 3).restrict
          (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ))))) T := by rw [hpolar]

private theorem d2RadialPack_radialVal (u : D2RadialPoint) :
    d2RadialPack (d2RadialVal u) = u := by
  have hu : d2RadialVal u ∈ d2RadialSource := by
    change 0 < ‖u.1.1‖ ∧ ‖u.1.1‖ < 1
    have hu0 : u.1.1 ≠ 0 := u.1.2
    exact ⟨norm_pos_iff.mpr hu0, u.2⟩
  rw [d2RadialPack_of_mem hu]
  apply Subtype.ext
  apply Subtype.ext
  rfl

private theorem map_d2SurfacePolarAmbient_chart :
    Measure.map d2SurfacePolarAmbient (d2ZMeasure.prod d2UMeasure) =
      (Measure.map d2SurfaceChart (d2ZMeasure.prod d2CircleSurfaceMeasure)).prod
        ((Measure.volumeIoiPow 3).restrict
          (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) := by
  let : IsFiniteMeasure d2ZMeasure := ⟨d2ZMeasure_univ_lt_top⟩
  let : SFinite d2ZMeasure := inferInstance
  let : IsFiniteMeasure d2RadialMeasure := ⟨d2RadialMeasure_univ_lt_top⟩
  let : SFinite d2RadialMeasure := inferInstance
  have hprod : Measure.map (Prod.map (id : ℂ → ℂ) d2RadialVal)
      (d2ZMeasure.prod d2RadialMeasure) = d2ZMeasure.prod d2UMeasure := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_d2RadialVal,
      Measure.map_id, map_d2RadialVal]
  have hfun : d2SurfacePolarAmbient ∘ Prod.map (id : ℂ → ℂ) d2RadialVal =
      d2SurfacePolarMap := by
    funext p
    rcases p with ⟨z, u⟩
    exact congrArg (fun v => d2SurfacePolarMap (z, v)) (d2RadialPack_radialVal u)
  calc
    Measure.map d2SurfacePolarAmbient (d2ZMeasure.prod d2UMeasure) =
        Measure.map d2SurfacePolarAmbient
          (Measure.map (Prod.map (id : ℂ → ℂ) d2RadialVal)
            (d2ZMeasure.prod d2RadialMeasure)) := by rw [hprod]
    _ = Measure.map (d2SurfacePolarAmbient ∘ Prod.map (id : ℂ → ℂ) d2RadialVal)
        (d2ZMeasure.prod d2RadialMeasure) :=
      Measure.map_map measurable_d2SurfacePolarAmbient
        (measurable_id.prodMap measurable_d2RadialVal)
    _ = Measure.map d2SurfacePolarMap (d2ZMeasure.prod d2RadialMeasure) := by rw [hfun]
    _ = (Measure.map d2SurfaceChart (d2ZMeasure.prod d2CircleSurfaceMeasure)).prod
        ((Measure.volumeIoiPow 3).restrict
          (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) :=
      map_d2SurfacePolarMap

private theorem map_d2SurfaceChart :
    Measure.map d2SurfaceChart (d2ZMeasure.prod d2CircleSurfaceMeasure) =
      (sphereSurface (CVector 2)).restrict d2SphericalTarget := by
  let : IsFiniteMeasure d2ZMeasure := ⟨d2ZMeasure_univ_lt_top⟩
  let : SFinite d2ZMeasure := inferInstance
  let : IsFiniteMeasure d2CircleSurfaceMeasure := ⟨d2CircleSurfaceMeasure_univ_lt_top⟩
  let : SFinite d2CircleSurfaceMeasure := inferInstance
  let : IsFiniteMeasure (sphereSurface (CVector 2)) := by
    unfold sphereSurface
    infer_instance
  let : SFinite (sphereSurface (CVector 2)) := inferInstance
  have hprod := map_d2SurfacePolarAmbient_chart.symm.trans map_d2ConePolarAmbient
  apply Measure.ext
  intro B hB
  have h := congrArg (fun μ : Measure (CSphere 2 × Set.Ioi (0 : ℝ)) =>
    μ (B ×ˢ Set.univ)) hprod
  simp only [Measure.prod_prod, d2RadialMass] at h
  exact (ENNReal.mul_left_inj
    (by norm_num : ENNReal.ofReal (1 / 4 : ℝ) ≠ 0)
    (by simp : ENNReal.ofReal (1 / 4 : ℝ) ≠ ∞)).mp h

private theorem diagonalPhaseHaar_two_eq_pi :
    diagonalPhaseHaar 2 = Measure.pi (fun _ : Fin 2 => circleHaar) := by
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

noncomputable def d2PhaseReparam (p : DiagonalPhase 2) : DiagonalPhase 2 :=
  ![p 0, p 0 * p 1]

theorem measurePreserving_d2PhaseReparam :
    MeasurePreserving d2PhaseReparam (diagonalPhaseHaar 2) (diagonalPhaseHaar 2) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Circle)
  let F := fun p : Circle × Circle => (p.1, p.1 * p.2)
  have he : MeasurePreserving e (diagonalPhaseHaar 2) (circleHaar.prod circleHaar) := by
    rw [diagonalPhaseHaar_two_eq_pi]
    exact measurePreserving_piFinTwo _
  have hF : MeasurePreserving F (circleHaar.prod circleHaar) (circleHaar.prod circleHaar) :=
    measurePreserving_prod_mul _ _
  have h := (MeasurePreserving.symm e he).comp (hF.comp he)
  have hfun : e.symm ∘ F ∘ e = d2PhaseReparam := by
    funext p
    rfl
  rw [← hfun]
  exact h

private noncomputable def d2CircleRepackMulEquiv : Metric.sphere (0 : ℂ) 1 ≃* Circle where
  toFun := d2CircleRepack
  invFun := d2CircleRepack.symm
  left_inv := d2CircleRepack.left_inv
  right_inv := d2CircleRepack.right_inv
  map_mul' _ _ := rfl

private theorem continuous_d2CircleRepack : Continuous d2CircleRepack := by
  exact continuous_induced_rng.2 continuous_subtype_val

private theorem continuous_d2CircleRepack_symm : Continuous d2CircleRepack.symm := by
  exact continuous_induced_rng.2 continuous_subtype_val

private theorem sphereProbability_circle_map_mul_left (a : Metric.sphere (0 : ℂ) 1) :
    Measure.map (a * ·) (sphereProbability ℂ) = sphereProbability ℂ := by
  have hfun : (a * ·) = linearIsometrySphereEquiv (rotation (d2CircleRepack a)) := by
    funext z
    apply Subtype.ext
    rfl
  rw [hfun]
  exact (measurePreserving_sphereProbability_equiv (rotation (d2CircleRepack a))).map_eq

private theorem measurePreserving_d2CircleRepack_probability :
    MeasurePreserving d2CircleRepack (sphereProbability ℂ) circleHaar := by
  let : Measure.IsMulLeftInvariant (sphereProbability ℂ) :=
    ⟨sphereProbability_circle_map_mul_left⟩
  let : Measure.IsHaarMeasure (sphereProbability ℂ) := {
    toIsMulLeftInvariant := inferInstance
    toIsFiniteMeasureOnCompacts := inferInstance
    toIsOpenPosMeasure := inferInstance }
  let e := d2CircleRepackMulEquiv
  let : IsProbabilityMeasure (Measure.map e (sphereProbability ℂ)) := ⟨by
    change Measure.map d2CircleRepack (sphereProbability ℂ) Set.univ = 1
    rw [Measure.map_apply continuous_d2CircleRepack.measurable MeasurableSet.univ,
      Set.preimage_univ, sphereProbability_univ]⟩
  let : Measure.IsHaarMeasure (Measure.map e (sphereProbability ℂ)) :=
    e.isHaarMeasure_map _ continuous_d2CircleRepack continuous_d2CircleRepack_symm
  refine ⟨d2CircleRepack.measurable, ?_⟩
  change Measure.map e (sphereProbability ℂ) = circleHaar
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

private theorem d2CircleSurfaceMeasure_eq_smul :
    d2CircleSurfaceMeasure = sphereSurface ℂ Set.univ • circleHaar := by
  have hmass : sphereSurface ℂ = sphereSurface ℂ Set.univ • sphereProbability ℂ := by
    rw [sphereProbability, smul_smul,
      ENNReal.mul_inv_cancel (sphereSurface_ne_zero ℂ)
        (ne_of_lt (sphereSurface_univ_lt_top ℂ)), one_smul]
  calc
    d2CircleSurfaceMeasure = Measure.map d2CircleRepack
        (sphereSurface ℂ Set.univ • sphereProbability ℂ) := by
      rw [d2CircleSurfaceMeasure]
      exact congrArg _ hmass
    _ = sphereSurface ℂ Set.univ • Measure.map d2CircleRepack (sphereProbability ℂ) :=
      Measure.map_smul _ d2CircleRepack.measurable.aemeasurable
    _ = sphereSurface ℂ Set.univ • circleHaar := by
      rw [measurePreserving_d2CircleRepack_probability.map_eq]

private theorem map_d2SurfaceChart_normalized :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map d2SurfaceChart (d2ZMeasure.prod circleHaar) =
        c • (complexSphereMeasure 2).restrict d2SphericalTarget := by
  let : IsFiniteMeasure d2ZMeasure := ⟨d2ZMeasure_univ_lt_top⟩
  let : SFinite d2ZMeasure := inferInstance
  let mC : ℝ≥0∞ := sphereSurface ℂ Set.univ
  let mS : ℝ≥0∞ := sphereSurface (CVector 2) Set.univ
  have hC0 : mC ≠ 0 := sphereSurface_ne_zero ℂ
  have hCtop : mC ≠ ∞ := ne_of_lt (sphereSurface_univ_lt_top ℂ)
  have hS0 : mS ≠ 0 := sphereSurface_ne_zero (CVector 2)
  have hStop : mS < ∞ := sphereSurface_univ_lt_top (CVector 2)
  have h := map_d2SurfaceChart
  rw [d2CircleSurfaceMeasure_eq_smul, Measure.prod_smul_right,
    Measure.map_smul _ measurable_d2SurfaceChart.aemeasurable] at h
  change mC • Measure.map d2SurfaceChart (d2ZMeasure.prod circleHaar) =
    (sphereSurface (CVector 2)).restrict d2SphericalTarget at h
  have hnorm : Measure.map d2SurfaceChart (d2ZMeasure.prod circleHaar) =
      mC⁻¹ • (sphereSurface (CVector 2)).restrict d2SphericalTarget := by
    calc
      Measure.map d2SurfaceChart (d2ZMeasure.prod circleHaar) =
          1 • Measure.map d2SurfaceChart (d2ZMeasure.prod circleHaar) := by
        simp only [one_smul]
      _ = (mC⁻¹ * mC) • Measure.map d2SurfaceChart (d2ZMeasure.prod circleHaar) := by
        rw [ENNReal.inv_mul_cancel hC0 hCtop]
        simp only [one_smul]
      _ = mC⁻¹ • (mC • Measure.map d2SurfaceChart (d2ZMeasure.prod circleHaar)) := by
        rw [smul_smul]
      _ = mC⁻¹ • (sphereSurface (CVector 2)).restrict d2SphericalTarget := by rw [h]
  have hsphere := congrArg (fun μ : Measure (CSphere 2) => μ.restrict d2SphericalTarget)
    (sphereSurface_smul_complexSphereMeasure (N := 2) (by norm_num))
  rw [Measure.restrict_smul] at hsphere
  refine ⟨mC⁻¹ * mS, ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hCtop) hS0,
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hC0)) hStop, ?_⟩
  calc
    Measure.map d2SurfaceChart (d2ZMeasure.prod circleHaar) =
        mC⁻¹ • (sphereSurface (CVector 2)).restrict d2SphericalTarget := hnorm
    _ = mC⁻¹ • (mS • (complexSphereMeasure 2).restrict d2SphericalTarget) := by
      rw [← hsphere]
    _ = (mC⁻¹ * mS) • (complexSphereMeasure 2).restrict d2SphericalTarget := by
      rw [smul_smul]

noncomputable def d2SphericalChart (p : ℂ × DiagonalPhase 2) : CSphere 2 × Circle :=
  (d2SurfaceChart (p.1, p.2 0), p.2 0 * p.2 1)

noncomputable def d2SphericalSincMeasure : Measure (CSphere 2 × Circle) :=
  Measure.map d2SphericalChart
    ((((volume : Measure ℂ).restrict E_z).withDensity
      (fun z => ENNReal.ofReal (sinc₂ ‖z‖))).prod (diagonalPhaseHaar 2))

private theorem measurable_d2SphericalChart : Measurable d2SphericalChart := by
  change Measurable (fun p : ℂ × DiagonalPhase 2 =>
    (d2SurfaceChart (p.1, p.2 0), p.2 0 * p.2 1))
  have hs0 : Measurable (fun p : ℂ × DiagonalPhase 2 => p.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have hs1 : Measurable (fun p : ℂ × DiagonalPhase 2 => p.2 1) :=
    (measurable_pi_apply 1).comp measurable_snd
  exact (measurable_d2SurfaceChart.comp (measurable_fst.prodMk hs0)).prodMk (hs0.mul hs1)

theorem d2SphericalSincLaw :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map d2SphericalChart
        ((((volume : Measure ℂ).restrict E_z).withDensity
          (fun z => ENNReal.ofReal (sinc₂ ‖z‖))).prod (diagonalPhaseHaar 2)) =
        c • ((complexSphereMeasure 2).restrict d2SphericalTarget).prod circleHaar := by
  let : IsFiniteMeasure d2ZMeasure := ⟨d2ZMeasure_univ_lt_top⟩
  let : SFinite d2ZMeasure := inferInstance
  obtain ⟨c, hc, hctop, hchart⟩ := map_d2SurfaceChart_normalized
  refine ⟨c, hc, hctop, ?_⟩
  change Measure.map d2SphericalChart (d2ZMeasure.prod (diagonalPhaseHaar 2)) = _
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Circle)
  have he : MeasurePreserving e (diagonalPhaseHaar 2) (circleHaar.prod circleHaar) := by
    rw [diagonalPhaseHaar_two_eq_pi]
    exact measurePreserving_piFinTwo _
  have hp : MeasurePreserving (e ∘ d2PhaseReparam)
      (diagonalPhaseHaar 2) (circleHaar.prod circleHaar) :=
    he.comp measurePreserving_d2PhaseReparam
  let Φ := (@MeasurableEquiv.prodAssoc ℂ Circle Circle).symm ∘
    Prod.map (id : ℂ → ℂ) (e ∘ d2PhaseReparam)
  have hprod : MeasurePreserving (Prod.map (id : ℂ → ℂ) (e ∘ d2PhaseReparam))
      (d2ZMeasure.prod (diagonalPhaseHaar 2))
      (d2ZMeasure.prod (circleHaar.prod circleHaar)) :=
    (MeasurePreserving.id d2ZMeasure).prod hp
  have hassoc : MeasurePreserving (@MeasurableEquiv.prodAssoc ℂ Circle Circle).symm
      (d2ZMeasure.prod (circleHaar.prod circleHaar))
      ((d2ZMeasure.prod circleHaar).prod circleHaar) :=
    (MeasureTheory.measurePreserving_prodAssoc d2ZMeasure circleHaar circleHaar).symm
  have hΦ : MeasurePreserving Φ (d2ZMeasure.prod (diagonalPhaseHaar 2))
      ((d2ZMeasure.prod circleHaar).prod circleHaar) := hassoc.comp hprod
  have hfun : Prod.map d2SurfaceChart (id : Circle → Circle) ∘ Φ = d2SphericalChart := by
    funext p
    rcases p with ⟨z, s⟩
    simp [Φ, e, d2SphericalChart, d2PhaseReparam, Function.comp_def]
    rfl
  rw [← hfun, ← Measure.map_map
    (measurable_d2SurfaceChart.prodMap measurable_id) hΦ.measurable, hΦ.map_eq,
    ← Measure.map_prod_map _ _ measurable_d2SurfaceChart measurable_id,
    Measure.map_id, hchart, Measure.prod_smul_left]

private noncomputable def d2OffdiagSincMeasure : Measure (OffDiagonalCoords 2) :=
  ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
    (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))

private theorem measurable_d2SincDensity :
    Measurable (fun A : OffDiagonalCoords 2 =>
      ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖)) :=
  (ENNReal.continuous_ofReal.comp (continuous_sinc₂.comp
    (continuous_norm.comp offdiagComplexLinearEquiv.continuous))).measurable

private theorem map_d2OffdiagSincMeasure :
    Measure.map offdiagComplexLinearEquiv d2OffdiagSincMeasure = d2ZMeasure := by
  have hpre : offdiagComplexLinearEquiv ⁻¹' E_z = O_z := by
    ext A
    constructor
    · intro hA
      exact ⟨offdiagComplexLinearEquiv A, hA, offdiagComplexLinearEquiv.symm_apply_apply A⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  have hmp := measurePreserving_offdiagComplexLinearEquiv.restrict_preimage
    isOpen_E_z.measurableSet
  rw [hpre] at hmp
  have h := map_withDensity_of_measurePreserving
    offdiagComplexLinearEquiv.toMeasurableEquiv hmp
    (fun A : OffDiagonalCoords 2 => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))
    measurable_d2SincDensity
  change Measure.map offdiagComplexLinearEquiv.toMeasurableEquiv d2OffdiagSincMeasure = d2ZMeasure
  simpa only [d2ZMeasure, d2OffdiagSincMeasure,
    LinearIsometryEquiv.coe_symm_toMeasurableEquiv,
    offdiagComplexLinearEquiv.apply_symm_apply] using h

theorem d2WeightedMass_pos :
    0 < (((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
      (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))) Set.univ := by
  change 0 < d2OffdiagSincMeasure Set.univ
  rw [d2OffdiagSincMeasure, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_pos_iff measurable_d2SincDensity]
  have hOz : 0 < ((volume : Measure (OffDiagonalCoords 2)).restrict O_z) O_z := by
    rw [Measure.restrict_apply_self]
    exact IsOpen.measure_pos volume isOpen_O_z O_z_nonempty
  apply hOz.trans_le
  apply measure_mono
  intro A hA
  refine ⟨?_, Set.mem_univ A⟩
  exact (ENNReal.ofReal_pos.mpr (sinc₂_pos_of_mem_O_z hA)).ne'

theorem d2WeightedMass_lt_top :
    (((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
      (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))) Set.univ < ∞ := by
  have h := d2ZMeasure_univ_lt_top
  rw [← map_d2OffdiagSincMeasure, Measure.map_apply
    offdiagComplexLinearEquiv.continuous.measurable MeasurableSet.univ, Set.preimage_univ] at h
  exact h

private noncomputable instance instIsFiniteMeasureD2OffdiagSincMeasure :
    IsFiniteMeasure d2OffdiagSincMeasure := ⟨d2WeightedMass_lt_top⟩

private noncomputable instance instSFiniteD2OffdiagSincMeasure :
    SFinite d2OffdiagSincMeasure := inferInstance

private theorem map_d2OffdiagSincMeasure_prod :
    Measure.map (Prod.map offdiagComplexLinearEquiv (id : DiagonalPhase 2 → DiagonalPhase 2))
      (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2)) =
      d2ZMeasure.prod (diagonalPhaseHaar 2) := by
  rw [← Measure.map_prod_map _ _ offdiagComplexLinearEquiv.continuous.measurable measurable_id,
    map_d2OffdiagSincMeasure, Measure.map_id]

theorem d2WeightedMeasure_open_pos {s : Set (OffDiagonalCoords 2)}
    (hs : IsOpen s) (hsO : s ⊆ O_z) (hsne : s.Nonempty) :
    0 < (((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
      (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))) s := by
  change 0 < d2OffdiagSincMeasure s
  rw [d2OffdiagSincMeasure, withDensity_apply _ hs.measurableSet,
    setLIntegral_pos_iff measurable_d2SincDensity]
  have hsupp : Function.support (fun A : OffDiagonalCoords 2 =>
      ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖)) ∩ s = s := by
    apply Set.inter_eq_right.mpr
    intro A hA
    exact (ENNReal.ofReal_pos.mpr (sinc₂_pos_of_mem_O_z (hsO hA))).ne'
  rw [hsupp, Measure.restrict_eq_self _ hsO]
  exact IsOpen.measure_pos volume hs hsne

private theorem map_d2UnitaryTriv_restrict :
    Measure.map d2UnitaryTriv ((complexSphereMeasure 2).restrict d2SphericalTarget |>.prod circleHaar) =
      (unitaryHaar 2).restrict d2UnitaryTarget := by
  have hpre : d2UnitaryTrivEquiv ⁻¹' d2UnitaryTarget = d2SphericalTarget ×ˢ Set.univ := by
    change d2UnitaryTriv ⁻¹' d2UnitaryTarget = d2SphericalTarget ×ˢ Set.univ
    rw [d2UnitaryTarget_eq_triv_image, preimage_image_eq _ d2UnitaryTriv_injective]
  calc
    Measure.map d2UnitaryTriv ((complexSphereMeasure 2).restrict d2SphericalTarget |>.prod circleHaar) =
        Measure.map d2UnitaryTrivEquiv
          (((complexSphereMeasure 2).prod circleHaar).restrict
            (d2SphericalTarget ×ˢ Set.univ)) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      rfl
    _ = Measure.map d2UnitaryTrivEquiv
        (((complexSphereMeasure 2).prod circleHaar).restrict
          (d2UnitaryTrivEquiv ⁻¹' d2UnitaryTarget)) := by rw [hpre]
    _ = (Measure.map d2UnitaryTrivEquiv
        ((complexSphereMeasure 2).prod circleHaar)).restrict d2UnitaryTarget :=
      (d2UnitaryTrivEquiv.restrict_map _ _).symm
    _ = d2UnitaryVolume.restrict d2UnitaryTarget := rfl
    _ = (unitaryHaar 2).restrict d2UnitaryTarget := by rw [d2UnitaryVolume_eq_haar]

theorem d2SpectralOrbitChart_sectionPhase_eq_withDensity
    (_hO_zne : O_z.Nonempty) (_hO_zopen : IsOpen O_z)
    (_hO_zfinite : (volume : Measure (OffDiagonalCoords 2)) O_z < ∞)
    (_hsource : (d2SpectralOrbitChart).source = O_z ×ˢ Set.univ)
    (_hforward : ∀ p ∈ (d2SpectralOrbitChart).source,
      d2SpectralOrbitChart p =
        offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map (d2SpectralOrbitChart)
        ((((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
          (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖))).prod
          (diagonalPhaseHaar 2)) =
        c • (unitaryHaar 2).restrict (d2SpectralOrbitChart).target := by
  obtain ⟨c, hc, hctop, hspherical⟩ := d2SphericalSincLaw
  change Measure.map d2SphericalChart (d2ZMeasure.prod (diagonalPhaseHaar 2)) = _ at hspherical
  refine ⟨c, hc, hctop, ?_⟩
  change Measure.map (d2SpectralOrbitChart)
    (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2)) = _
  have hfun : d2SpectralOrbitChart = d2UnitaryTriv ∘ (d2SphericalChart ∘
      Prod.map offdiagComplexLinearEquiv (id : DiagonalPhase 2 → DiagonalPhase 2)) := by
    funext p
    rfl
  rw [hfun, ← Measure.map_map continuous_d2UnitaryTriv.measurable
      (measurable_d2SphericalChart.comp
        (offdiagComplexLinearEquiv.continuous.measurable.prodMap measurable_id)),
    ← Measure.map_map measurable_d2SphericalChart
      (offdiagComplexLinearEquiv.continuous.measurable.prodMap measurable_id),
    map_d2OffdiagSincMeasure_prod, hspherical,
    Measure.map_smul _ continuous_d2UnitaryTriv.measurable.aemeasurable,
    map_d2UnitaryTriv_restrict]
  rfl

theorem d2SpectralOrbitChart_local_haar_restrict_sinc
    (hO_zne : O_z.Nonempty) (hO_zopen : IsOpen O_z)
    (hO_zfinite : (volume : Measure (OffDiagonalCoords 2)) O_z < ∞)
    (hsource : (d2SpectralOrbitChart).source = O_z ×ˢ Set.univ)
    (hforward : ∀ p ∈ (d2SpectralOrbitChart).source,
      d2SpectralOrbitChart p =
        offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
        ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target) =
        c • ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
          (fun A => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv A‖)) := by
  obtain ⟨c, hc, hctop, hfwd⟩ := d2SpectralOrbitChart_sectionPhase_eq_withDensity
    hO_zne hO_zopen hO_zfinite hsource hforward
  change Measure.map (d2SpectralOrbitChart)
    (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2)) = _ at hfwd
  have hWrestrict : d2OffdiagSincMeasure.restrict O_z = d2OffdiagSincMeasure := by
    rw [d2OffdiagSincMeasure, restrict_withDensity isOpen_O_z.measurableSet,
      Measure.restrict_restrict_of_subset (Subset.rfl : O_z ⊆ O_z)]
  have hμrestrict : (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2)).restrict
      (d2SpectralOrbitChart).source =
      d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2) := by
    rw [hsource, ← Measure.restrict_prod_eq_prod_univ, hWrestrict]
  have hmem : ∀ᵐ p ∂(d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2)),
      p ∈ (d2SpectralOrbitChart).source := by
    have h := ae_restrict_mem (μ := d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2))
      d2SpectralOrbitChart.open_source.measurableSet
    rw [hμrestrict] at h
    exact h
  have hchart : AEMeasurable (d2SpectralOrbitChart)
      (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2)) :=
    d2SpectralOrbitChart_aemeasurable_weighted_prod
  have hFstSymm : AEMeasurable (Prod.fst ∘ (d2SpectralOrbitChart).symm)
      ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target) := by
    simpa only [Function.comp_def] using
      (d2SpectralOrbitChart.continuousOn_symm.aemeasurable
       d2SpectralOrbitChart.open_target.measurableSet).fst
  have hFstSymmMap : AEMeasurable (Prod.fst ∘ (d2SpectralOrbitChart).symm)
      (Measure.map (d2SpectralOrbitChart)
        (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2))) := by
    rw [hfwd]
    exact (aemeasurable_smul_measure_iff hc.ne').2 hFstSymm
  have hInv : c • Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
      ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target) =
      d2OffdiagSincMeasure := by
    calc
      c • Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
          ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target) =
          Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
            (c • (unitaryHaar 2).restrict
              (d2SpectralOrbitChart).target) :=
        (Measure.map_smul _ hFstSymm).symm
      _ = Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
          (Measure.map (d2SpectralOrbitChart)
            (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2))) := by rw [hfwd]
      _ = Measure.map ((Prod.fst ∘ (d2SpectralOrbitChart).symm) ∘
          d2SpectralOrbitChart)
          (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2)) :=
        hFstSymmMap.map_map_of_aemeasurable hchart
      _ = Measure.map Prod.fst (d2OffdiagSincMeasure.prod (diagonalPhaseHaar 2)) := by
        apply Measure.map_congr
        filter_upwards [hmem] with p hp
        exact congrArg Prod.fst (d2SpectralOrbitChart.left_inv hp)
      _ = d2OffdiagSincMeasure := by
        rw [Measure.map_fst_prod, diagonalPhaseHaar_univ, one_smul]
  refine ⟨c⁻¹, ENNReal.inv_pos.mpr hctop.ne, ENNReal.inv_lt_top.mpr hc, ?_⟩
  change Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
    ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target) =
    c⁻¹ • d2OffdiagSincMeasure
  calc
    Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
        ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target) =
        1 • Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
          ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target) := by
      simp only [one_smul]
    _ = (c⁻¹ * c) • Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
        ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target) := by
      rw [ENNReal.inv_mul_cancel hc.ne' hctop.ne]
      simp only [one_smul]
    _ = c⁻¹ • (c • Measure.map (Prod.fst ∘ (d2SpectralOrbitChart).symm)
        ((unitaryHaar 2).restrict (d2SpectralOrbitChart).target)) := by
      rw [smul_smul]
    _ = c⁻¹ • d2OffdiagSincMeasure := by rw [hInv]

private noncomputable def d2RaySplit :
    SpectralRayDomain 1 ≃L[ℝ] OffDiagonalCoords 2 × EuclideanSpace ℝ (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.sumCongr (Equiv.refl (OffDiagRealIndex 2))
      (finSuccEquivLast (n := 1)).symm)).toContinuousLinearEquiv.trans
      EuclideanSpace.sumEquivProd

private noncomputable def d2HermitianSplit :
    HermitianCoords 2 ≃L[ℝ] OffDiagonalCoords 2 × EuclideanSpace ℝ (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.sumComm (Fin 2) (OffDiagRealIndex 2))).toContinuousLinearEquiv.trans
      EuclideanSpace.sumEquivProd

@[simp] private theorem d2RaySplit_fst_apply (δ : SpectralRayDomain 1)
    (p : OffDiagRealIndex 2) : (d2RaySplit δ).1 p = δ (Sum.inl p) := rfl

@[simp] private theorem d2RaySplit_snd_apply (δ : SpectralRayDomain 1) (i : Fin 2) :
    (d2RaySplit δ).2 i = δ (Sum.inr (finSuccEquivLast (n := 1) i)) := rfl

@[simp] private theorem d2HermitianSplit_fst_apply (q : HermitianCoords 2)
    (p : OffDiagRealIndex 2) : (d2HermitianSplit q).1 p = q (Sum.inr p) := rfl

@[simp] private theorem d2HermitianSplit_snd_apply (q : HermitianCoords 2) (i : Fin 2) :
    (d2HermitianSplit q).2 i = q (Sum.inl i) := rfl

private def d2SpectralInputIndexEquiv : HermitianIndex 2 ≃ HermitianIndex 2 where
  toFun q := match q with
    | Sum.inl i => Sum.inl ((finSuccEquivLast (n := 1)).symm (finSuccEquiv 1 i))
    | Sum.inr p => Sum.inr p
  invFun q := match q with
    | Sum.inl i => Sum.inl ((finSuccEquiv 1).symm (finSuccEquivLast (n := 1) i))
    | Sum.inr p => Sum.inr p
  left_inv q := by
    rcases q with i | p
    · simp
    · rfl
  right_inv q := by
    rcases q with i | p
    · simp
    · rfl

private noncomputable def d2SpectralInputLinearIsometry :
    HermitianCoords 2 ≃ₗᵢ[ℝ] HermitianCoords 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ d2SpectralInputIndexEquiv

@[simp] private theorem d2SpectralInput_apply_off (q : HermitianCoords 2)
    (p : OffDiagRealIndex 2) :
    d2SpectralInputLinearIsometry q (Sum.inr p) = q (Sum.inr p) := rfl

@[simp] private theorem d2SpectralInput_apply_diag (q : HermitianCoords 2) (i : Fin 2) :
    d2SpectralInputLinearIsometry q (Sum.inl i) =
      q (Sum.inl ((finSuccEquiv 1).symm (finSuccEquivLast (n := 1) i))) := rfl

@[simp] private theorem d2SpectralInput_domain_castSucc (δ : SpectralRayDomain 1) :
    d2SpectralInputLinearIsometry (spectralDomainLinearIsometry 1 δ)
      (Sum.inl (0 : Fin 1).castSucc) = rayY δ 0 := by
  simp only [d2SpectralInput_apply_diag, spectralDomainLinearIsometry,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', spectralIndexEquiv,
    finSuccEquivLast_castSucc, finSuccEquiv_symm_some]
  rfl

@[simp] private theorem d2SpectralInput_domain_last (δ : SpectralRayDomain 1) :
    d2SpectralInputLinearIsometry (spectralDomainLinearIsometry 1 δ)
      (Sum.inl (Fin.last 1)) = rayT δ := by
  simp only [d2SpectralInput_apply_diag, spectralDomainLinearIsometry,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', spectralIndexEquiv,
    finSuccEquivLast_last]
  rfl

private noncomputable def d2ConeLinear (y t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let E := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  E.symm.toLinearMap.comp ((coneDeriv (Fin.snoc ![y] t)).toLinearMap.comp E.toLinearMap)

private theorem d2_det_coneLinear (y t : ℝ) : (d2ConeLinear y t).det = t := by
  let E := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have hconj := LinearMap.det_conj (coneDeriv (Fin.snoc ![y] t)).toLinearMap E.symm
  simp only [LinearEquiv.symm_symm] at hconj
  rw [d2ConeLinear, hconj]
  simpa using det_coneDeriv (Fin.snoc ![y] t)

private noncomputable def d2OffdiagCommutator (A : OffDiagonalCoords 2) (y t : ℝ) :
    OffDiagonalCoords 2 →ₗ[ℝ] OffDiagonalCoords 2 :=
  (t * (1 - 2 * y)) • (offdiagDexpT A).toLinearMap

private theorem d2_finrank_offdiag : Module.finrank ℝ (OffDiagonalCoords 2) = 2 := by
  rw [offdiagComplexLinearEquiv.toLinearEquiv.finrank_eq]
  simp

private theorem d2_det_offdiagCommutator (A : OffDiagonalCoords 2) (y t : ℝ) :
    (d2OffdiagCommutator A y t).det =
      (t * (1 - 2 * y)) ^ 2 * (offdiagDexpT A).det := by
  rw [d2OffdiagCommutator, LinearMap.det_smul, d2_finrank_offdiag]

private noncomputable def d2VariableBlock (A : OffDiagonalCoords 2) (y t : ℝ) :
    OffDiagonalCoords 2 × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      OffDiagonalCoords 2 × EuclideanSpace ℝ (Fin 2) :=
  LinearMap.prodMap (d2OffdiagCommutator A y t) (d2ConeLinear y t)

private theorem d2_det_variableBlock (A : OffDiagonalCoords 2) (y t : ℝ) :
    (d2VariableBlock A y t).det =
      (offdiagDexpT A).det * t ^ 3 * (2 * y - 1) ^ 2 := by
  rw [d2VariableBlock, LinearMap.det_prodMap, d2_det_offdiagCommutator,
    d2_det_coneLinear]
  ring

private noncomputable def d2RaySkewCLM : SpectralRayDomain 1 →L[ℝ] CMatrix 2 :=
  offdiagInputCLM.comp ((ContinuousLinearMap.fst ℝ (OffDiagonalCoords 2)
    (EuclideanSpace ℝ (Fin 2))).comp d2RaySplit.toContinuousLinearMap)

private noncomputable def d2RayConeInputCLM : SpectralRayDomain 1 →L[ℝ] (Fin 2 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ (OffDiagonalCoords 2) (EuclideanSpace ℝ (Fin 2))).comp
      d2RaySplit.toContinuousLinearMap)

@[simp] private theorem d2RayConeInputCLM_apply (q : SpectralRayDomain 1) :
    d2RayConeInputCLM q = Fin.snoc (rayY q) (rayT q) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change q (Sum.inr (finSuccEquivLast (n := 1) (Fin.last 1))) = rayT q
    rw [finSuccEquivLast_last (n := 1)]
    rfl
  · fin_cases j
    change q (Sum.inr (finSuccEquivLast (n := 1) (Fin.castSucc 0))) = rayY q 0
    rw [finSuccEquivLast_castSucc (n := 1) 0]
    rfl

private noncomputable def d2DiagonalCLM : (Fin 2 → ℝ) →L[ℝ] CMatrix 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Matrix.diagonal (fun i => (w i : ℂ))
      map_add' := by
        intro u v
        ext i j
        by_cases hij : i = j <;> simp [hij]
      map_smul' := by
        intro c u
        ext i j
        by_cases hij : i = j <;> simp [hij, Complex.real_smul] }

@[simp] private theorem d2DiagonalCLM_apply (w : Fin 2 → ℝ) :
    d2DiagonalCLM w = Matrix.diagonal (fun i => (w i : ℂ)) := rfl

private noncomputable def d2RayDiagonal (q : SpectralRayDomain 1) : CMatrix 2 :=
  d2DiagonalCLM (coneMap (d2RayConeInputCLM q))

@[simp] private theorem d2RaySkewCLM_apply (q : SpectralRayDomain 1) :
    d2RaySkewCLM q = skewOffDiagonal q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2RaySkewCLM, skewOffDiagonal, offdiagInputCLM_apply,
      rayOffRe, rayOffIm]

private theorem d2_coneMap_simplex (q : SpectralRayDomain 1) :
    coneMap (Fin.snoc (rayY q) (rayT q)) =
      fun i => rayT q * simplexComplete (rayY q) i := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coneMap_last, simplexComplete_last, Fin.snoc_last, Fin.snoc_castSucc]
  · simp only [coneMap_castSucc, simplexComplete_castSucc, Fin.snoc_last, Fin.snoc_castSucc]

private theorem d2_spectralRayMatrix_eq_diagonal (V : MatrixUnitary 2)
    (q : SpectralRayDomain 1) :
    spectralRayMatrix V q =
      (V : CMatrix 2) * NormedSpace.exp (d2RaySkewCLM q) * d2RayDiagonal q *
        NormedSpace.exp (-d2RaySkewCLM q) * star (V : CMatrix 2) := by
  have hdiag : (rayT q : ℂ) •
      Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) = d2RayDiagonal q := by
    rw [d2RayDiagonal, d2RayConeInputCLM_apply, d2DiagonalCLM_apply]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      change (rayT q : ℂ) * (simplexComplete (rayY q) i : ℂ) =
        (coneMap (Fin.snoc (rayY q) (rayT q)) i : ℂ)
      rw [← Complex.ofReal_mul, d2_coneMap_simplex]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [spectralRayMatrix, d2RaySkewCLM_apply]
  simp only [d2RayDiagonal, d2RayConeInputCLM_apply] at hdiag ⊢
  rw [← hdiag]
  simp only [Matrix.smul_mul, Matrix.mul_smul]

private theorem d2_hasFDerivAt_rayDiagonal (q : SpectralRayDomain 1) :
    HasFDerivAt d2RayDiagonal
      (d2DiagonalCLM.comp ((coneDeriv (d2RayConeInputCLM q)).comp d2RayConeInputCLM)) q := by
  exact d2DiagonalCLM.hasFDerivAt.comp q
    ((hasFDerivAt_coneMap (d2RayConeInputCLM q)).comp q d2RayConeInputCLM.hasFDerivAt)

private theorem d2_offdiagInput_skew (A : OffDiagonalCoords 2) :
    star (offdiagInputCLM A) = -offdiagInputCLM A := by
  rw [offdiagInputCLM_two]
  exact d2A_conjTranspose _

private theorem d2_fderiv_exp_neg_apply (A B : CMatrix 2) :
    fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B) =
      -NormedSpace.exp (-A) * fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B *
        NormedSpace.exp (-A) := by
  have hexp := ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero A).hasFDerivAt
  have hneg := ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero (-A)).hasFDerivAt.comp A
    (hasFDerivAt_id A).neg
  have hnegline : HasLineDerivAt ℝ (fun M : CMatrix 2 => NormedSpace.exp (-M))
      (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B)) A B := by
    convert hneg.hasLineDerivAt B using 1
    · funext M
      rfl
    · rfl
  have hprod := (hexp.hasLineDerivAt B).mul hnegline
  change HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • B) *
    NormedSpace.exp (-(A + s • B))) _ 0 at hprod
  have hfun : (fun s : ℝ => NormedSpace.exp (A + s • B) *
      NormedSpace.exp (-(A + s • B))) = (fun _ => (1 : CMatrix 2)) := by
    funext s
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (A + s • B)).neg_right]
    simp
  rw [hfun] at hprod
  have hzero := hprod.unique (hasDerivAt_const (0 : ℝ) (1 : CMatrix 2))
  simp only [zero_smul, add_zero] at hzero
  have h : fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B * NormedSpace.exp (-A) +
      NormedSpace.exp A * fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B) = 0 :=
    hzero
  have hmul : NormedSpace.exp A *
      fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B) =
        -(fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B * NormedSpace.exp (-A)) := by
    calc
      _ = (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B * NormedSpace.exp (-A) +
          NormedSpace.exp A * fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B)) -
            fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B * NormedSpace.exp (-A) := by abel
      _ = _ := by rw [h]; simp
  have hleft : NormedSpace.exp (-A) * NormedSpace.exp A = (1 : CMatrix 2) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left]
    simp
  calc
    fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B) =
        (1 : CMatrix 2) * fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B) := by simp
    _ = (NormedSpace.exp (-A) * NormedSpace.exp A) *
        fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B) := by rw [hleft]
    _ = NormedSpace.exp (-A) * (NormedSpace.exp A *
        fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-A) (-B)) := by rw [Matrix.mul_assoc]
    _ = _ := by rw [hmul]; noncomm_ring

private theorem d2_fderiv_exp_eq_exp_dexpLeft (A B : CMatrix 2) :
    fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A B =
      NormedSpace.exp A * dexpLeftCLM A B := by
  rw [dexpLeftCLM_apply, ← Matrix.mul_assoc]
  have hright : NormedSpace.exp A * NormedSpace.exp (-A) = (1 : CMatrix 2) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right]
    simp
  rw [hright, Matrix.one_mul]

private theorem d2_dexpLeft_skew (A B : OffDiagonalCoords 2) :
    star (dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B)) =
      -dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) := by
  let A₀ := offdiagInputCLM A
  let B₀ := offdiagInputCLM B
  have hline : HasDerivAt (fun s : ℝ => NormedSpace.exp (A₀ + s • B₀))
      (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A₀ B₀) 0 :=
    ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero A₀).hasFDerivAt.hasLineDerivAt B₀
  have hstar : HasDerivAt (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)))
      (star (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A₀ B₀)) 0 := by
    convert! (starL' ℝ : CMatrix 2 ≃L[ℝ] CMatrix 2).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hline using 1
  have hprod := hstar.mul hline
  have hfun : (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)) *
      NormedSpace.exp (A₀ + s • B₀)) = (fun _ => (1 : CMatrix 2)) := by
    funext s
    have hM : A₀ + s • B₀ = offdiagInputCLM (A + s • B) := by
      simp only [A₀, B₀, map_add, map_smul]
    have hu : NormedSpace.exp (A₀ + s • B₀) ∈ unitary (CMatrix 2) := by
      apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      rw [skewAdjoint.mem_iff, hM, d2_offdiagInput_skew]
    exact Unitary.coe_star_mul_self ⟨NormedSpace.exp (A₀ + s • B₀), hu⟩
  change HasDerivAt (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)) *
    NormedSpace.exp (A₀ + s • B₀)) _ 0 at hprod
  rw [hfun] at hprod
  have hzero := hprod.unique (hasDerivAt_const (0 : ℝ) (1 : CMatrix 2))
  simp only [zero_smul, add_zero] at hzero
  have hExpNeg : NormedSpace.exp (-A₀) = star (NormedSpace.exp A₀) := by
    have hskew : star A₀ = -A₀ := d2_offdiagInput_skew A
    change NormedSpace.exp (-A₀) = (NormedSpace.exp A₀)ᴴ
    calc
      NormedSpace.exp (-A₀) = NormedSpace.exp (star A₀) := congrArg _ hskew.symm
      _ = (NormedSpace.exp A₀)ᴴ := Matrix.exp_conjTranspose A₀
  rw [dexpLeftCLM_apply, hExpNeg, star_mul, star_star]
  change star (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A₀ B₀) * NormedSpace.exp A₀ =
    -(star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A₀ B₀)
  calc
    _ = (star (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A₀ B₀) * NormedSpace.exp A₀ +
        star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A₀ B₀) -
          star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) A₀ B₀ := by abel
    _ = _ := by rw [hzero]; simp

private theorem d2_offdiag_decompose {L : CMatrix 2} (hL : star L = -L) :
    L = offdiagInputCLM (offdiagProjectionCLM L) + Matrix.diagonal (fun i => L i i) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [d2A]
  · simp [offdiagProjectionCLM_apply, d2UpperPair, d2A]
  · have hentry := congrFun (congrFun hL 1) 0
    simp [offdiagProjectionCLM_apply, d2UpperPair, d2A, RCLike.star_def] at hentry ⊢
    linear_combination hentry
  · simp [d2A]

private theorem d2_dexpLeft_commutator (A B : OffDiagonalCoords 2) (w : Fin 2 → ℝ) :
    dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) *
        Matrix.diagonal (fun i => (w i : ℂ)) -
      Matrix.diagonal (fun i => (w i : ℂ)) *
        dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) =
    offdiagInputCLM (offdiagDexpT A B) * Matrix.diagonal (fun i => (w i : ℂ)) -
      Matrix.diagonal (fun i => (w i : ℂ)) * offdiagInputCLM (offdiagDexpT A B) := by
  let L := dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B)
  let D := Matrix.diagonal (fun i => (w i : ℂ))
  have hdecomp : L = offdiagInputCLM (offdiagDexpT A B) + Matrix.diagonal (fun i => L i i) := by
    rw [offdiagDexpT_apply]
    exact d2_offdiag_decompose (d2_dexpLeft_skew A B)
  have hcomm : Matrix.diagonal (fun i => L i i) * D = D * Matrix.diagonal (fun i => L i i) := by
    simp only [D, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  change L * D - D * L = _
  rw [hdecomp]
  simp only [add_mul, mul_add, hcomm]
  abel

private theorem d2_factor_exp_derivative (V E N L D C W : CMatrix 2) (hNE : N * E = 1) :
    (V * (E * L) * D * N * W + V * E * C * N * W) +
      V * E * D * (-N * (E * L) * N) * W =
        V * E * (L * D - D * L + C) * N * W := by
  calc
    _ = V * E * (L * D) * N * W + V * E * C * N * W -
        V * E * D * (N * E) * L * N * W := by noncomm_ring
    _ = _ := by rw [hNE]; noncomm_ring

private abbrev d2SpectralRayMatrixFderiv (V : MatrixUnitary 2)
    (q : SpectralRayDomain 1) : SpectralRayDomain 1 →L[ℝ] CMatrix 2 :=
  @fderiv ℝ _ (SpectralRayDomain 1) _ _ _ (CMatrix 2)
    Matrix.addCommGroup Matrix.module instTopologicalSpaceMatrix (spectralRayMatrix V) q

private theorem d2_fderiv_spectralRayMatrix_apply (V : MatrixUnitary 2)
    (q δ : SpectralRayDomain 1) :
    d2SpectralRayMatrixFderiv V q δ =
      (V : CMatrix 2) * NormedSpace.exp (d2RaySkewCLM q) *
        (dexpLeftCLM (d2RaySkewCLM q) (d2RaySkewCLM δ) * d2RayDiagonal q -
          d2RayDiagonal q * dexpLeftCLM (d2RaySkewCLM q) (d2RaySkewCLM δ) +
            d2DiagonalCLM (coneDeriv (d2RayConeInputCLM q) (d2RayConeInputCLM δ))) *
        NormedSpace.exp (-d2RaySkewCLM q) * star (V : CMatrix 2) := by
  have hE : HasLineDerivAt ℝ (fun x : SpectralRayDomain 1 => NormedSpace.exp (d2RaySkewCLM x))
      (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (d2RaySkewCLM q) (d2RaySkewCLM δ)) q δ := by
    exact (((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (d2RaySkewCLM q)).hasFDerivAt.comp q d2RaySkewCLM.hasFDerivAt).hasLineDerivAt δ
  have hNeg : HasLineDerivAt ℝ (fun x : SpectralRayDomain 1 => NormedSpace.exp (-d2RaySkewCLM x))
      (fderiv ℝ (fun M : CMatrix 2 => NormedSpace.exp M) (-d2RaySkewCLM q) (-d2RaySkewCLM δ)) q δ := by
    convert (((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (-d2RaySkewCLM q)).hasFDerivAt.comp q d2RaySkewCLM.hasFDerivAt.neg).hasLineDerivAt δ using 1
    · funext x
      rfl
    · rfl
  have hD : HasLineDerivAt ℝ d2RayDiagonal
      (d2DiagonalCLM (coneDeriv (d2RayConeInputCLM q) (d2RayConeInputCLM δ))) q δ := by
    convert (d2_hasFDerivAt_rayDiagonal q).hasLineDerivAt δ using 1
    simp only
    rfl
  have hleft := (hasDerivAt_const (0 : ℝ) (V : CMatrix 2)).mul hE
  have hmiddle := hleft.mul hD
  have hprod := hmiddle.mul hNeg
  have hfull := hprod.mul_const (star (V : CMatrix 2))
  have hEdiff : DifferentiableAt ℝ (fun x : SpectralRayDomain 1 => NormedSpace.exp (d2RaySkewCLM x)) q :=
    ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (d2RaySkewCLM q)).comp q d2RaySkewCLM.differentiableAt
  have hNegdiff : DifferentiableAt ℝ (fun x : SpectralRayDomain 1 => NormedSpace.exp (-d2RaySkewCLM x)) q :=
    ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (-d2RaySkewCLM q)).comp q d2RaySkewCLM.differentiableAt.neg
  have hdiff : DifferentiableAt ℝ (spectralRayMatrix V) q := by
    rw [show spectralRayMatrix V = (fun x : SpectralRayDomain 1 =>
      (V : CMatrix 2) * NormedSpace.exp (d2RaySkewCLM x) * d2RayDiagonal x *
        NormedSpace.exp (-d2RaySkewCLM x) * star (V : CMatrix 2)) from
      funext (d2_spectralRayMatrix_eq_diagonal V)]
    exact ((((differentiableAt_const (V : CMatrix 2)).mul hEdiff).mul
      (d2_hasFDerivAt_rayDiagonal q).differentiableAt).mul hNegdiff).mul_const _
  have heq := hdiff.hasFDerivAt.hasLineDerivAt δ |>.unique (hfull.congr_of_eventuallyEq (by
      filter_upwards [] with s
      rw [d2_spectralRayMatrix_eq_diagonal]
      simp only [map_add, map_smul, Pi.mul_apply]))
  simp only [Pi.mul_apply, zero_smul, add_zero, zero_mul, zero_add] at heq
  rw [d2_fderiv_exp_neg_apply] at heq
  simp only [d2_fderiv_exp_eq_exp_dexpLeft] at heq
  have hNE : NormedSpace.exp (-d2RaySkewCLM q) * NormedSpace.exp (d2RaySkewCLM q) =
      (1 : CMatrix 2) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (d2RaySkewCLM q)).neg_left]
    simp
  calc
    _ = ((V : CMatrix 2) * (NormedSpace.exp (d2RaySkewCLM q) *
          dexpLeftCLM (d2RaySkewCLM q) (d2RaySkewCLM δ)) * d2RayDiagonal q *
            NormedSpace.exp (-d2RaySkewCLM q) * star (V : CMatrix 2) +
        (V : CMatrix 2) * NormedSpace.exp (d2RaySkewCLM q) *
          d2DiagonalCLM (coneDeriv (d2RayConeInputCLM q) (d2RayConeInputCLM δ)) *
            NormedSpace.exp (-d2RaySkewCLM q) * star (V : CMatrix 2)) +
        (V : CMatrix 2) * NormedSpace.exp (d2RaySkewCLM q) * d2RayDiagonal q *
          (-NormedSpace.exp (-d2RaySkewCLM q) *
            (NormedSpace.exp (d2RaySkewCLM q) * dexpLeftCLM (d2RaySkewCLM q) (d2RaySkewCLM δ)) *
              NormedSpace.exp (-d2RaySkewCLM q)) * star (V : CMatrix 2) := by
      convert heq using 1; noncomm_ring
    _ = _ := d2_factor_exp_derivative _ _ _ _ _ _ _ hNE

private theorem d2RaySkewCLM_offdiagRayPoint (A : OffDiagonalCoords 2) (y t : ℝ) :
    d2RaySkewCLM (offdiagRayPoint A ![y] t) = offdiagInputCLM A := by
  rw [d2RaySkewCLM_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewOffDiagonal, offdiagRayPoint, rayOffRe, rayOffIm,
      offdiagInputCLM_apply]

private theorem d2RaySkewCLM_eq_offdiagInput (δ : SpectralRayDomain 1) :
    d2RaySkewCLM δ = offdiagInputCLM (d2RaySplit δ).1 := rfl

private theorem d2RayDiagonal_eq_smul (q : SpectralRayDomain 1) :
    d2RayDiagonal q = (rayT q : ℂ) •
      Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) := by
  rw [d2RayDiagonal, d2RayConeInputCLM_apply, d2DiagonalCLM_apply]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    change (coneMap (Fin.snoc (rayY q) (rayT q)) i : ℂ) =
      (rayT q : ℂ) * (simplexComplete (rayY q) i : ℂ)
    rw [d2_coneMap_simplex]
    push_cast
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]

private theorem d2_fderiv_spectralRayMatrix_offdiag (V : MatrixUnitary 2)
    (A : OffDiagonalCoords 2) (y t : ℝ) (δ : SpectralRayDomain 1) :
    d2SpectralRayMatrixFderiv V (offdiagRayPoint A ![y] t) δ =
      (V : CMatrix 2) * NormedSpace.exp (offdiagInputCLM A) *
        ((t : ℂ) •
          (offdiagInputCLM (offdiagDexpT A (d2RaySplit δ).1) *
              Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) -
            Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) *
              offdiagInputCLM (offdiagDexpT A (d2RaySplit δ).1)) +
          d2DiagonalCLM (coneDeriv (Fin.snoc ![y] t) (d2RayConeInputCLM δ))) *
        NormedSpace.exp (-offdiagInputCLM A) * star (V : CMatrix 2) := by
  rw [d2_fderiv_spectralRayMatrix_apply, d2RaySkewCLM_offdiagRayPoint,
    d2RayDiagonal_eq_smul]
  have hy : rayY (offdiagRayPoint A ![y] t) = ![y] := by
    funext j
    exact offdiagRayPoint_y A ![y] t j
  rw [hy]
  change _ = (V : CMatrix 2) * NormedSpace.exp (offdiagInputCLM A) *
    ((t : ℂ) •
      (offdiagInputCLM (offdiagDexpT A (d2RaySplit δ).1) *
          Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) -
        Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) *
          offdiagInputCLM (offdiagDexpT A (d2RaySplit δ).1)) + _) * _ * _
  rw [← d2_dexpLeft_commutator A ((d2RaySplit δ).1) (simplexComplete ![y])]
  simp only [d2RaySkewCLM_eq_offdiagInput, offdiagRayPoint_t, hy,
    d2RayConeInputCLM_apply, smul_sub, Matrix.mul_smul, Matrix.smul_mul]

private noncomputable def d2VariableBaseCoords (A : OffDiagonalCoords 2) (y t : ℝ)
    (δ : SpectralRayDomain 1) : HermitianCoords 2 :=
  d2HermitianSplit.symm (d2VariableBlock A y t
    (d2HermitianSplit (d2SpectralInputLinearIsometry (spectralDomainLinearIsometry 1 δ))))

private theorem d2HermitianSplit_input (δ : SpectralRayDomain 1) :
    d2HermitianSplit (d2SpectralInputLinearIsometry (spectralDomainLinearIsometry 1 δ)) =
      ((d2RaySplit δ).1, WithLp.toLp 2 (d2RayConeInputCLM δ)) := by
  apply Prod.ext
  · ext p
    rfl
  · apply WithLp.ofLp_injective 2
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change d2SpectralInputLinearIsometry (spectralDomainLinearIsometry 1 δ)
        (Sum.inl (Fin.last 1)) = d2RayConeInputCLM δ (Fin.last 1)
      rw [d2SpectralInput_domain_last]
      simp only [d2RayConeInputCLM_apply, Fin.snoc_last]
    · fin_cases j
      change d2SpectralInputLinearIsometry (spectralDomainLinearIsometry 1 δ)
        (Sum.inl (0 : Fin 1).castSucc) = d2RayConeInputCLM δ (Fin.castSucc 0)
      rw [d2SpectralInput_domain_castSucc]
      simp only [d2RayConeInputCLM_apply, Fin.snoc_castSucc]

private theorem d2VariableBaseCoords_eq (A : OffDiagonalCoords 2) (y t : ℝ)
    (δ : SpectralRayDomain 1) :
    d2VariableBaseCoords A y t δ =
      d2HermitianSplit.symm
        ((t * (1 - 2 * y)) • offdiagDexpT A (d2RaySplit δ).1,
          WithLp.toLp 2 (coneDeriv (Fin.snoc ![y] t) (d2RayConeInputCLM δ))) := by
  rw [d2VariableBaseCoords, d2HermitianSplit_input]
  rfl

@[simp] private theorem d2HermitianSplit_symm_apply_inl
    (x : OffDiagonalCoords 2 × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    d2HermitianSplit.symm x (Sum.inl i) = x.2 i := by
  have h := congrArg (fun y => y.2 i) (d2HermitianSplit.apply_symm_apply x)
  exact h

@[simp] private theorem d2HermitianSplit_symm_apply_inr
    (x : OffDiagonalCoords 2 × EuclideanSpace ℝ (Fin 2)) (p : OffDiagRealIndex 2) :
    d2HermitianSplit.symm x (Sum.inr p) = x.1 p := by
  have h := congrArg (fun y => y.1 p) (d2HermitianSplit.apply_symm_apply x)
  exact h

private def d2H (z : ℂ) : CMatrix 2 := !![0, z; (starRingEnd ℂ) z, 0]

private theorem d2_offdiag_commutator_eq_d2H (B : OffDiagonalCoords 2) (y : ℝ) :
    offdiagInputCLM B * Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) -
      Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) * offdiagInputCLM B =
        d2H ((1 - 2 * y : ℝ) • offdiagComplexLinearEquiv B) := by
  rw [offdiagInputCLM_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d2A, d2H, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply,
      simplexComplete, Complex.real_smul, map_ofNat] <;> ring

private theorem d2H_real_smul (c : ℝ) (z : ℂ) : d2H (c • z) = (c : ℂ) • d2H z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d2H, Complex.real_smul]

private theorem d2_scaled_offdiag_commutator (A B : OffDiagonalCoords 2) (y t : ℝ) :
    (t : ℂ) •
      (offdiagInputCLM (offdiagDexpT A B) *
          Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) -
        Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) *
          offdiagInputCLM (offdiagDexpT A B)) =
        d2H ((t * (1 - 2 * y) : ℝ) • offdiagComplexLinearEquiv (offdiagDexpT A B)) := by
  rw [d2_offdiag_commutator_eq_d2H, d2H_real_smul, d2H_real_smul, smul_smul]
  congr 2
  push_cast
  ring

private theorem d2_matrixOfHermitianCoords_split (z : ℂ) (w : Fin 2 → ℝ) :
    matrixOfHermitianCoords
      (d2HermitianSplit.symm (offdiagComplexLinearEquiv.symm z, WithLp.toLp 2 w)) =
        d2H z + d2DiagonalCLM w := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [matrixOfHermitianCoords, hermitianDiag, d2HermitianSplit_symm_apply_inl,
      d2H, d2DiagonalCLM_apply]
  · simp [matrixOfHermitianCoords, hermitianOffRe, hermitianOffIm,
      d2HermitianSplit_symm_apply_inr, d2H, d2DiagonalCLM_apply]
  · simp [matrixOfHermitianCoords, hermitianOffRe, hermitianOffIm,
      d2HermitianSplit_symm_apply_inr, d2H, d2DiagonalCLM_apply]
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]
  · simp [matrixOfHermitianCoords, hermitianDiag, d2HermitianSplit_symm_apply_inl,
      d2H, d2DiagonalCLM_apply]

private theorem d2_matrixOfHermitianCoords_variableBase (A : OffDiagonalCoords 2)
    (y t : ℝ) (δ : SpectralRayDomain 1) :
    matrixOfHermitianCoords (d2VariableBaseCoords A y t δ) =
      (t : ℂ) •
        (offdiagInputCLM (offdiagDexpT A (d2RaySplit δ).1) *
            Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) -
          Matrix.diagonal (fun i => (simplexComplete ![y] i : ℂ)) *
            offdiagInputCLM (offdiagDexpT A (d2RaySplit δ).1)) +
        d2DiagonalCLM (coneDeriv (Fin.snoc ![y] t) (d2RayConeInputCLM δ)) := by
  rw [d2VariableBaseCoords_eq]
  have hfirst : (t * (1 - 2 * y)) • offdiagDexpT A (d2RaySplit δ).1 =
      offdiagComplexLinearEquiv.symm
        ((t * (1 - 2 * y) : ℝ) • offdiagComplexLinearEquiv (offdiagDexpT A (d2RaySplit δ).1)) := by
    rw [map_smul, offdiagComplexLinearEquiv.symm_apply_apply]
  rw [hfirst, d2_matrixOfHermitianCoords_split, d2_scaled_offdiag_commutator]

private noncomputable def d2HermitianCoordsCLM : CMatrix 2 →L[ℝ] HermitianCoords 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := hermitianCoordsOfMatrix
      map_add' := by
        intro M N
        apply WithLp.ofLp_injective 2
        funext q
        rcases q with i | ⟨ij, b⟩
        · simp [hermitianCoordsOfMatrix]
        · by_cases hb : b = 0 <;> simp [hermitianCoordsOfMatrix, hb]
      map_smul' := by
        intro c M
        apply WithLp.ofLp_injective 2
        funext q
        rcases q with i | ⟨ij, b⟩
        · simp [hermitianCoordsOfMatrix, Complex.real_smul]
        · by_cases hb : b = 0 <;>
            simp [hermitianCoordsOfMatrix, Complex.real_smul, hb] }

private theorem d2_differentiable_spectralRayMatrix (V : MatrixUnitary 2) :
    Differentiable ℝ (spectralRayMatrix V) := by
  intro q
  have hEdiff : DifferentiableAt ℝ (fun x : SpectralRayDomain 1 => NormedSpace.exp (d2RaySkewCLM x)) q :=
    ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (d2RaySkewCLM q)).comp q d2RaySkewCLM.differentiableAt
  have hNegdiff : DifferentiableAt ℝ (fun x : SpectralRayDomain 1 => NormedSpace.exp (-d2RaySkewCLM x)) q :=
    ((contDiff_matrixExp_dexp (d := 2) (k := 1)).differentiable one_ne_zero
      (-d2RaySkewCLM q)).comp q d2RaySkewCLM.differentiableAt.neg
  rw [show spectralRayMatrix V = (fun x : SpectralRayDomain 1 =>
    (V : CMatrix 2) * NormedSpace.exp (d2RaySkewCLM x) * d2RayDiagonal x *
      NormedSpace.exp (-d2RaySkewCLM x) * star (V : CMatrix 2)) from
    funext (d2_spectralRayMatrix_eq_diagonal V)]
  exact ((((differentiableAt_const (V : CMatrix 2)).mul hEdiff).mul
    (d2_hasFDerivAt_rayDiagonal q).differentiableAt).mul hNegdiff).mul_const _

private theorem d2_hermitianCongr_apply (M : CMatrix 2) (q : HermitianCoords 2) :
    hermitianCongrMatrixLinearMap M q =
      hermitianCoordsOfMatrix (Mᴴ * matrixOfHermitianCoords q * M) := rfl

private theorem d2_matrixOfHermitianCoords_congr (M : CMatrix 2) (q : HermitianCoords 2) :
    matrixOfHermitianCoords (hermitianCongrMatrixLinearMap M q) =
      Mᴴ * matrixOfHermitianCoords q * M := by
  rw [d2_hermitianCongr_apply, matrixOfHermitianCoords_hermitianCoordsOfMatrix _
    (Matrix.isHermitian_conjTranspose_mul_mul M (matrixOfHermitianCoords_isHermitian q))]

private theorem d2_exp_neg_offdiagInput (A : OffDiagonalCoords 2) :
    NormedSpace.exp (-offdiagInputCLM A) = star (NormedSpace.exp (offdiagInputCLM A)) := by
  have hskew : star (offdiagInputCLM A) = -offdiagInputCLM A := d2_offdiagInput_skew A
  change NormedSpace.exp (-offdiagInputCLM A) = (NormedSpace.exp (offdiagInputCLM A))ᴴ
  calc
    NormedSpace.exp (-offdiagInputCLM A) = NormedSpace.exp (star (offdiagInputCLM A)) :=
      congrArg _ hskew.symm
    _ = (NormedSpace.exp (offdiagInputCLM A))ᴴ := Matrix.exp_conjTranspose _

private noncomputable def d2VariableBase (A : OffDiagonalCoords 2) (y t : ℝ) :
    HermitianCoords 2 →ₗ[ℝ] HermitianCoords 2 :=
  d2HermitianSplit.symm.toLinearEquiv.toLinearMap.comp
    ((d2VariableBlock A y t).comp d2HermitianSplit.toLinearEquiv.toLinearMap)

private noncomputable def d2VariableInner (V : MatrixUnitary 2) (A : OffDiagonalCoords 2)
    (y t : ℝ) : HermitianCoords 2 →ₗ[ℝ] HermitianCoords 2 :=
  (hermitianCongrMatrixLinearMap (star (V : CMatrix 2))).comp
    ((hermitianCongrMatrixLinearMap (star (NormedSpace.exp (offdiagInputCLM A)))).comp
      ((d2VariableBase A y t).comp
        d2SpectralInputLinearIsometry.toLinearEquiv.toLinearMap))

private theorem d2VariableInner_apply (V : MatrixUnitary 2) (A : OffDiagonalCoords 2)
    (y t : ℝ) (δ : SpectralRayDomain 1) :
    d2VariableInner V A y t (spectralDomainLinearIsometry 1 δ) =
      hermitianCoordsOfMatrix ((V : CMatrix 2) * NormedSpace.exp (offdiagInputCLM A) *
        matrixOfHermitianCoords (d2VariableBaseCoords A y t δ) *
          NormedSpace.exp (-offdiagInputCLM A) * star (V : CMatrix 2)) := by
  change hermitianCongrMatrixLinearMap (star (V : CMatrix 2))
    (hermitianCongrMatrixLinearMap (star (NormedSpace.exp (offdiagInputCLM A)))
      (d2VariableBaseCoords A y t δ)) = _
  rw [d2_hermitianCongr_apply, d2_matrixOfHermitianCoords_congr]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    d2_exp_neg_offdiagInput, Matrix.mul_assoc]

private noncomputable def d2VariableDeriv (V : MatrixUnitary 2) (A : OffDiagonalCoords 2)
    (y t : ℝ) : SpectralRayDomain 1 →L[ℝ] SpectralRayDomain 1 :=
  LinearMap.toContinuousLinearMap
    ((spectralDomainLinearIsometry 1).symm.toLinearEquiv.toLinearMap.comp
      ((d2VariableInner V A y t).comp (spectralDomainLinearIsometry 1).toLinearEquiv.toLinearMap))

private theorem d2_spectralRaySelfDeriv_eq (V : MatrixUnitary 2)
    (A : OffDiagonalCoords 2) (y t : ℝ) :
    spectralRaySelfDeriv V (offdiagRayPoint A ![y] t) = d2VariableDeriv V A y t := by
  apply ContinuousLinearMap.ext
  intro δ
  have hdiff := (d2_differentiable_spectralRayMatrix V (offdiagRayPoint A ![y] t)).hasFDerivAt
  have hcomputed := ((spectralDomainLinearIsometry 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
    (offdiagRayPoint A ![y] t)
    (d2HermitianCoordsCLM.hasFDerivAt.comp
      (offdiagRayPoint A ![y] t) hdiff)).hasLineDerivAt δ
  have heq := (hasFDerivAt_spectralSelfMap V (offdiagRayPoint A ![y] t)).hasLineDerivAt δ |>.unique hcomputed
  change (spectralRayDeriv V (offdiagRayPoint A ![y] t)) δ =
    (spectralDomainLinearIsometry 1).symm
      (d2HermitianCoordsCLM (d2SpectralRayMatrixFderiv V (offdiagRayPoint A ![y] t) δ)) at heq
  rw [d2_fderiv_spectralRayMatrix_offdiag] at heq
  rw [← d2_matrixOfHermitianCoords_variableBase] at heq
  change (spectralRayDeriv V (offdiagRayPoint A ![y] t)) δ =
    (spectralDomainLinearIsometry 1).symm
      (d2VariableInner V A y t (spectralDomainLinearIsometry 1 δ))
  rw [d2VariableInner_apply]
  simpa only [d2HermitianCoordsCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk] using heq

private theorem d2_det_variableBase (A : OffDiagonalCoords 2) (y t : ℝ) :
    (d2VariableBase A y t).det = (d2VariableBlock A y t).det := by
  simpa only [d2VariableBase, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.symm_symm] using LinearMap.det_conj (d2VariableBlock A y t)
      d2HermitianSplit.symm.toLinearEquiv

private theorem d2_abs_det_variableInner (V : MatrixUnitary 2)
    (A : OffDiagonalCoords 2) (y t : ℝ) :
    |(d2VariableInner V A y t).det| = |(d2VariableBlock A y t).det| := by
  have hisom : |d2SpectralInputLinearIsometry.toLinearEquiv.toLinearMap.det| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact d2SpectralInputLinearIsometry.toLinearIsometry.normDet_eq_one
  have hnormV : ‖(V : CMatrix 2).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary V.prop)
  have hV : |(hermitianCongrMatrixLinearMap (star (V : CMatrix 2))).det| = 1 := by
    rw [abs_det_hermitianCongrMatrixLinearMap, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose, norm_star, hnormV, one_pow]
  have hEU : NormedSpace.exp (offdiagInputCLM A) ∈ unitary (CMatrix 2) := by
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, d2_offdiagInput_skew]
  have hnormE : ‖(NormedSpace.exp (offdiagInputCLM A)).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hEU)
  have hE : |(hermitianCongrMatrixLinearMap
      (star (NormedSpace.exp (offdiagInputCLM A)))).det| = 1 := by
    rw [abs_det_hermitianCongrMatrixLinearMap, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose, norm_star, hnormE, one_pow]
  simp only [d2VariableInner, LinearMap.det_comp, abs_mul, hV, hE, hisom,
    d2_det_variableBase, one_mul, mul_one]

private theorem d2_abs_det_variableDeriv (V : MatrixUnitary 2)
    (A : OffDiagonalCoords 2) (y t : ℝ) :
    |(d2VariableDeriv V A y t).det| = |(d2VariableBlock A y t).det| := by
  have hdet : (d2VariableDeriv V A y t).det = (d2VariableInner V A y t).det := by
    simpa only [d2VariableDeriv, LinearMap.det_toContinuousLinearMap,
      LinearIsometryEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm] using
      LinearMap.det_conj (d2VariableInner V A y t)
        (spectralDomainLinearIsometry 1).symm.toLinearEquiv
  rw [hdet, d2_abs_det_variableInner]

theorem d2_det_spectralRaySelfDeriv
    (V : MatrixUnitary 2) (A : OffDiagonalCoords 2)
    (hA : A ∈ O_z) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    |(spectralRaySelfDeriv V (offdiagRayPoint A ![y] t)).det| =
      sinc₂ ‖offdiagComplexLinearEquiv A‖ * t ^ 3 * (2 * y - 1) ^ 2 := by
  rw [d2_spectralRaySelfDeriv_eq, d2_abs_det_variableDeriv, d2_det_variableBlock,
    d2_det_offdiagDexpT, abs_mul, abs_mul, abs_of_pos (sinc₂_pos_of_mem_O_z hA),
    abs_of_pos (pow_pos ht _), abs_of_nonneg (sq_nonneg (2 * y - 1))]

private def spectralOffdiagPartLM {D : ℕ} :
    SpectralRayDomain D →ₗ[ℝ] OffDiagonalCoords (D + 1) where
  toFun q := WithLp.toLp 2 fun p => q (Sum.inl p)
  map_add' q r := by
    apply WithLp.ofLp_injective 2
    funext p
    rfl
  map_smul' c q := by
    apply WithLp.ofLp_injective 2
    funext p
    rfl

private noncomputable def spectralOffdiagPartCLM {D : ℕ} :
    SpectralRayDomain D →L[ℝ] OffDiagonalCoords (D + 1) :=
  LinearMap.toContinuousLinearMap spectralOffdiagPartLM

@[simp] private theorem spectralOffdiagPartCLM_apply {D : ℕ}
    (q : SpectralRayDomain D) (p : OffDiagRealIndex (D + 1)) :
    spectralOffdiagPartCLM q p = q (Sum.inl p) := rfl

private noncomputable def spectralRaySkewCLM {D : ℕ} :
    SpectralRayDomain D →L[ℝ] CMatrix (D + 1) :=
  offdiagInputCLM.comp spectralOffdiagPartCLM

private theorem spectralRaySkewCLM_apply {D : ℕ} (q : SpectralRayDomain D) :
    spectralRaySkewCLM q = skewOffDiagonal q := by
  ext i j
  by_cases h : i < j <;> by_cases h' : j < i <;>
    simp [spectralRaySkewCLM, skewOffDiagonal, offdiagInputCLM_apply,
      spectralOffdiagPartCLM, spectralOffdiagPartLM, rayOffRe, rayOffIm]

private def spectralConeInputLM {D : ℕ} :
    SpectralRayDomain D →ₗ[ℝ] (Fin (D + 1) → ℝ) where
  toFun q := Fin.snoc (rayY q) (rayT q)
  map_add' q r := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [rayT]
    · simp [rayY, rayT]
  map_smul' c q := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [rayT]
    · simp [rayY, rayT]

private noncomputable def spectralConeInputCLM {D : ℕ} :
    SpectralRayDomain D →L[ℝ] (Fin (D + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap spectralConeInputLM

@[simp] private theorem spectralConeInputCLM_apply {D : ℕ} (q : SpectralRayDomain D) :
    spectralConeInputCLM q = Fin.snoc (rayY q) (rayT q) := rfl

private def spectralDiagonalRealLM {D : ℕ} :
    (Fin (D + 1) → ℝ) →ₗ[ℝ] CMatrix (D + 1) where
  toFun w := Matrix.diagonal fun i => (w i : ℂ)
  map_add' u v := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_smul' c u := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]

private noncomputable def spectralDiagonalRealCLM {D : ℕ} :
    (Fin (D + 1) → ℝ) →L[ℝ] CMatrix (D + 1) :=
  LinearMap.toContinuousLinearMap spectralDiagonalRealLM

@[simp] private theorem spectralDiagonalRealCLM_apply {D : ℕ} (w : Fin (D + 1) → ℝ) :
    spectralDiagonalRealCLM w = Matrix.diagonal (fun i => (w i : ℂ)) := rfl

private noncomputable def spectralDiagonal {D : ℕ} (q : SpectralRayDomain D) :
    CMatrix (D + 1) :=
  spectralDiagonalRealCLM (coneMap (spectralConeInputCLM q))

private theorem spectralConeMap_simplex {D : ℕ} (q : SpectralRayDomain D) :
    coneMap (Fin.snoc (rayY q) (rayT q)) =
      fun i => rayT q * simplexComplete (rayY q) i := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coneMap_last, simplexComplete_last, Fin.snoc_last, Fin.snoc_castSucc]
  · simp only [coneMap_castSucc, simplexComplete_castSucc, Fin.snoc_last, Fin.snoc_castSucc]

private theorem spectralDiagonal_eq_smul {D : ℕ} (q : SpectralRayDomain D) :
    spectralDiagonal q = (rayT q : ℂ) •
      Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) := by
  rw [spectralDiagonal, spectralConeInputCLM_apply, spectralDiagonalRealCLM_apply]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    change (coneMap (Fin.snoc (rayY q) (rayT q)) i : ℂ) =
      (rayT q : ℂ) * (simplexComplete (rayY q) i : ℂ)
    rw [← Complex.ofReal_mul, spectralConeMap_simplex]
  · simp [Matrix.diagonal_apply_ne _ hij]

private theorem spectralRayMatrix_eq_diagonal {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    spectralRayMatrix V q =
      (V : CMatrix (D + 1)) * NormedSpace.exp (spectralRaySkewCLM q) *
        spectralDiagonal q * NormedSpace.exp (-spectralRaySkewCLM q) * star (V : CMatrix (D + 1)) := by
  rw [spectralRayMatrix, spectralRaySkewCLM_apply, spectralDiagonal_eq_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul]

private theorem hasFDerivAt_spectralDiagonal {D : ℕ} (q : SpectralRayDomain D) :
    HasFDerivAt spectralDiagonal
      (spectralDiagonalRealCLM.comp
        ((coneDeriv (spectralConeInputCLM q)).comp spectralConeInputCLM)) q := by
  exact spectralDiagonalRealCLM.hasFDerivAt.comp q
    ((hasFDerivAt_coneMap (spectralConeInputCLM q)).comp q spectralConeInputCLM.hasFDerivAt)

private noncomputable def spectralTangentDexp {D : ℕ} (A : OffDiagonalCoords (D + 1)) :
    SpectralRayDomain D →L[ℝ] SpectralRayDomain D :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.sumEquivProd (𝕜 := ℝ)
        (ι := OffDiagRealIndex (D + 1)) (κ := Option (Fin D))).symm.toLinearEquiv.toLinearMap.comp
      ((LinearMap.prodMap (offdiagDexpT A).toLinearMap
        (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Option (Fin D))))).comp
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ)
          (ι := OffDiagRealIndex (D + 1)) (κ := Option (Fin D))).toLinearEquiv.toLinearMap))

private theorem det_spectralTangentDexp {D : ℕ} (A : OffDiagonalCoords (D + 1)) :
    (spectralTangentDexp A).det = (offdiagDexpT A).det := by
  let E := EuclideanSpace.sumEquivProd (𝕜 := ℝ)
    (ι := OffDiagRealIndex (D + 1)) (κ := Option (Fin D))
  have hconj := LinearMap.det_conj
    (LinearMap.prodMap (offdiagDexpT A).toLinearMap
        (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Option (Fin D))))) E.symm.toLinearEquiv
  rw [spectralTangentDexp, LinearMap.det_toContinuousLinearMap]
  change LinearMap.det (E.symm.toLinearEquiv.toLinearMap.comp
    ((LinearMap.prodMap (offdiagDexpT A).toLinearMap
        (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Option (Fin D))))).comp
      E.toLinearEquiv.toLinearMap)) = _
  have hdet : LinearMap.det (E.symm.toLinearEquiv.toLinearMap.comp
      ((LinearMap.prodMap (offdiagDexpT A).toLinearMap
        (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Option (Fin D))))).comp
        E.toLinearEquiv.toLinearMap)) =
      LinearMap.det (LinearMap.prodMap (offdiagDexpT A).toLinearMap
        (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Option (Fin D))))) := by
    simpa only [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm] using hconj
  rw [hdet, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

@[simp] private theorem spectralOffdiagPart_tangentDexp {D : ℕ}
    (A : OffDiagonalCoords (D + 1)) (q : SpectralRayDomain D) :
    spectralOffdiagPartCLM (spectralTangentDexp A q) =
      offdiagDexpT A (spectralOffdiagPartCLM q) := rfl

@[simp] private theorem spectralConeInput_tangentDexp {D : ℕ}
    (A : OffDiagonalCoords (D + 1)) (q : SpectralRayDomain D) :
    spectralConeInputCLM (spectralTangentDexp A q) = spectralConeInputCLM q := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem spectral_offdiagInput_skew {D : ℕ} (A : OffDiagonalCoords D) :
    star (offdiagInputCLM A) = -offdiagInputCLM A := by
  ext i j
  by_cases h : i < j
  · have h' : ¬ j < i := by omega
    simp [offdiagInputCLM_apply, h, h']; ring
  · by_cases h' : j < i
    · simp [offdiagInputCLM_apply, h, h']; ring
    · have hij : i = j := by omega
      subst j
      simp [offdiagInputCLM_apply]

private theorem spectral_fderiv_exp_neg_apply {D : ℕ} (A B : CMatrix D) :
    fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B) =
      -NormedSpace.exp (-A) * fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A B *
        NormedSpace.exp (-A) := by
  have hexp := ((contDiff_matrixExp_dexp (d := D) (k := 1)).differentiable one_ne_zero A).hasFDerivAt
  have hneg := ((contDiff_matrixExp_dexp (d := D) (k := 1)).differentiable one_ne_zero (-A)).hasFDerivAt.comp A
    (hasFDerivAt_id A).neg
  have hnegline : HasLineDerivAt ℝ (fun M : CMatrix D => NormedSpace.exp (-M))
      (fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B)) A B := by
    convert hneg.hasLineDerivAt B using 1
    · funext M
      rfl
    · rfl
  have hprod := (hexp.hasLineDerivAt B).mul hnegline
  change HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • B) *
    NormedSpace.exp (-(A + s • B))) _ 0 at hprod
  have hfun : (fun s : ℝ => NormedSpace.exp (A + s • B) *
      NormedSpace.exp (-(A + s • B))) = (fun _ => (1 : CMatrix D)) := by
    funext s
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (A + s • B)).neg_right]
    simp
  rw [hfun] at hprod
  have hzero := hprod.unique (hasDerivAt_const (0 : ℝ) (1 : CMatrix D))
  simp only [zero_smul, add_zero] at hzero
  have h : fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A B * NormedSpace.exp (-A) +
      NormedSpace.exp A * fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B) = 0 :=
    hzero
  have hmul : NormedSpace.exp A *
      fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B) =
        -(fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A B * NormedSpace.exp (-A)) := by
    calc
      _ = (fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A B * NormedSpace.exp (-A) +
          NormedSpace.exp A * fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B)) -
            fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A B * NormedSpace.exp (-A) := by abel
      _ = _ := by rw [h]; noncomm_ring
  have hleft : NormedSpace.exp (-A) * NormedSpace.exp A = (1 : CMatrix D) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left]
    simp
  calc
    fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B) =
        (1 : CMatrix D) * fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B) := by simp
    _ = (NormedSpace.exp (-A) * NormedSpace.exp A) *
        fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B) := by rw [hleft]
    _ = NormedSpace.exp (-A) * (NormedSpace.exp A *
        fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) (-A) (-B)) := by rw [Matrix.mul_assoc]
    _ = _ := by rw [hmul]; noncomm_ring

private theorem spectral_fderiv_exp_eq_exp_dexpLeft {D : ℕ} (A B : CMatrix D) :
    fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A B =
      NormedSpace.exp A * dexpLeftCLM A B := by
  rw [dexpLeftCLM_apply, ← Matrix.mul_assoc]
  have hright : NormedSpace.exp A * NormedSpace.exp (-A) = (1 : CMatrix D) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right]
    simp
  rw [hright, Matrix.one_mul]

private theorem spectral_dexpLeft_skew {D : ℕ} (A B : OffDiagonalCoords D) :
    star (dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B)) =
      -dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) := by
  let A₀ := offdiagInputCLM A
  let B₀ := offdiagInputCLM B
  have hline : HasDerivAt (fun s : ℝ => NormedSpace.exp (A₀ + s • B₀))
      (fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A₀ B₀) 0 :=
    ((contDiff_matrixExp_dexp (d := D) (k := 1)).differentiable one_ne_zero A₀).hasFDerivAt.hasLineDerivAt B₀
  have hstar : HasDerivAt (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)))
      (star (fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A₀ B₀)) 0 := by
    convert! (starL' ℝ : CMatrix D ≃L[ℝ] CMatrix D).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hline using 1
  have hprod := hstar.mul hline
  have hfun : (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)) *
      NormedSpace.exp (A₀ + s • B₀)) = (fun _ => (1 : CMatrix D)) := by
    funext s
    have hM : A₀ + s • B₀ = offdiagInputCLM (A + s • B) := by
      simp only [A₀, B₀, map_add, map_smul]
    have hu : NormedSpace.exp (A₀ + s • B₀) ∈ unitary (CMatrix D) := by
      apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      rw [skewAdjoint.mem_iff, hM, spectral_offdiagInput_skew]
    exact Unitary.coe_star_mul_self ⟨NormedSpace.exp (A₀ + s • B₀), hu⟩
  change HasDerivAt (fun s : ℝ => star (NormedSpace.exp (A₀ + s • B₀)) *
    NormedSpace.exp (A₀ + s • B₀)) _ 0 at hprod
  rw [hfun] at hprod
  have hzero := hprod.unique (hasDerivAt_const (0 : ℝ) (1 : CMatrix D))
  simp only [zero_smul, add_zero] at hzero
  have hExpNeg : NormedSpace.exp (-A₀) = star (NormedSpace.exp A₀) := by
    have hskew : star A₀ = -A₀ := spectral_offdiagInput_skew A
    change NormedSpace.exp (-A₀) = (NormedSpace.exp A₀)ᴴ
    calc
      NormedSpace.exp (-A₀) = NormedSpace.exp (star A₀) := congrArg _ hskew.symm
      _ = (NormedSpace.exp A₀)ᴴ := Matrix.exp_conjTranspose A₀
  rw [dexpLeftCLM_apply, hExpNeg, star_mul, star_star]
  change star (fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A₀ B₀) * NormedSpace.exp A₀ =
    -(star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A₀ B₀)
  calc
    _ = (star (fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A₀ B₀) * NormedSpace.exp A₀ +
        star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A₀ B₀) -
          star (NormedSpace.exp A₀) * fderiv ℝ (fun M : CMatrix D => NormedSpace.exp M) A₀ B₀ := by abel
    _ = _ := by rw [hzero]; noncomm_ring

theorem spectral_offdiag_decompose {D : ℕ} {L : CMatrix D} (hL : star L = -L) :
    L = offdiagInputCLM (offdiagProjectionCLM L) + Matrix.diagonal (fun i => L i i) := by
  ext i j
  by_cases h : i < j
  · have hij : i ≠ j := by omega
    simp [offdiagInputCLM_apply, offdiagProjectionCLM_apply, h, hij]
  · by_cases h' : j < i
    · have hij : i ≠ j := by omega
      have hentry := congrFun (congrFun hL i) j
      have hre := congrArg Complex.re hentry
      have him := congrArg Complex.im hentry
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        RCLike.star_def, Matrix.neg_apply, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im] at hre him
      apply Complex.ext
      · simp [offdiagInputCLM_apply, offdiagProjectionCLM_apply, h, h', hij]
        linear_combination hre
      · simp [offdiagInputCLM_apply, offdiagProjectionCLM_apply, h, h', hij]
        linear_combination him
    · have hij : i = j := by omega
      subst j
      simp [offdiagInputCLM_apply]

private theorem spectral_dexpLeft_commutator {D : ℕ}
    (A B : OffDiagonalCoords D) (w : Fin D → ℝ) :
    dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) *
        Matrix.diagonal (fun i => (w i : ℂ)) -
      Matrix.diagonal (fun i => (w i : ℂ)) *
        dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B) =
    offdiagInputCLM (offdiagDexpT A B) * Matrix.diagonal (fun i => (w i : ℂ)) -
      Matrix.diagonal (fun i => (w i : ℂ)) * offdiagInputCLM (offdiagDexpT A B) := by
  let L := dexpLeftCLM (offdiagInputCLM A) (offdiagInputCLM B)
  let Dw := Matrix.diagonal (fun i => (w i : ℂ))
  have hdecomp : L = offdiagInputCLM (offdiagDexpT A B) + Matrix.diagonal (fun i => L i i) := by
    rw [offdiagDexpT_apply]
    exact spectral_offdiag_decompose (spectral_dexpLeft_skew A B)
  have hcomm : Matrix.diagonal (fun i => L i i) * Dw = Dw * Matrix.diagonal (fun i => L i i) := by
    simp only [Dw, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  change L * Dw - Dw * L = _
  rw [hdecomp]
  simp only [add_mul, mul_add, hcomm]
  abel

private theorem spectral_factor_exp_derivative {D : ℕ}
    (V E N L Dw C W : CMatrix D) (hNE : N * E = 1) :
    (V * (E * L) * Dw * N * W + V * E * C * N * W) +
      V * E * Dw * (-N * (E * L) * N) * W =
        V * E * (L * Dw - Dw * L + C) * N * W := by
  calc
    _ = V * E * (L * Dw) * N * W + V * E * C * N * W -
        V * E * Dw * (N * E) * L * N * W := by noncomm_ring
    _ = _ := by rw [hNE]; noncomm_ring

private abbrev spectralRayMatrixFderiv {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) : SpectralRayDomain D →L[ℝ] CMatrix (D + 1) :=
  @fderiv ℝ _ (SpectralRayDomain D) _ _ _ (CMatrix (D + 1))
    Matrix.addCommGroup Matrix.module instTopologicalSpaceMatrix (spectralRayMatrix V) q

private theorem fderiv_spectralRayMatrix_apply {D : ℕ} (V : MatrixUnitary (D + 1))
    (q δ : SpectralRayDomain D) :
    spectralRayMatrixFderiv V q δ =
      (V : CMatrix (D + 1)) * NormedSpace.exp (spectralRaySkewCLM q) *
        (dexpLeftCLM (spectralRaySkewCLM q) (spectralRaySkewCLM δ) * spectralDiagonal q -
          spectralDiagonal q * dexpLeftCLM (spectralRaySkewCLM q) (spectralRaySkewCLM δ) +
            spectralDiagonalRealCLM
              (coneDeriv (spectralConeInputCLM q) (spectralConeInputCLM δ))) *
        NormedSpace.exp (-spectralRaySkewCLM q) * star (V : CMatrix (D + 1)) := by
  have hE : HasLineDerivAt ℝ
      (fun x : SpectralRayDomain D => NormedSpace.exp (spectralRaySkewCLM x))
      (fderiv ℝ (fun M : CMatrix (D + 1) => NormedSpace.exp M)
        (spectralRaySkewCLM q) (spectralRaySkewCLM δ)) q δ := by
    exact (((contDiff_matrixExp_dexp (d := D + 1) (k := 1)).differentiable one_ne_zero
      (spectralRaySkewCLM q)).hasFDerivAt.comp q spectralRaySkewCLM.hasFDerivAt).hasLineDerivAt δ
  have hNeg : HasLineDerivAt ℝ
      (fun x : SpectralRayDomain D => NormedSpace.exp (-spectralRaySkewCLM x))
      (fderiv ℝ (fun M : CMatrix (D + 1) => NormedSpace.exp M)
        (-spectralRaySkewCLM q) (-spectralRaySkewCLM δ)) q δ := by
    convert (((contDiff_matrixExp_dexp (d := D + 1) (k := 1)).differentiable one_ne_zero
      (-spectralRaySkewCLM q)).hasFDerivAt.comp q spectralRaySkewCLM.hasFDerivAt.neg).hasLineDerivAt δ using 1
    · funext x
      rfl
    · rfl
  have hD : HasLineDerivAt ℝ spectralDiagonal
      (spectralDiagonalRealCLM (coneDeriv (spectralConeInputCLM q) (spectralConeInputCLM δ))) q δ := by
    convert (hasFDerivAt_spectralDiagonal q).hasLineDerivAt δ using 1
    simp only
    rfl
  have hleft := (hasDerivAt_const (0 : ℝ) (V : CMatrix (D + 1))).mul hE
  have hmiddle := hleft.mul hD
  have hprod := hmiddle.mul hNeg
  have hfull := hprod.mul_const (star (V : CMatrix (D + 1)))
  have hEdiff : DifferentiableAt ℝ
      (fun x : SpectralRayDomain D => NormedSpace.exp (spectralRaySkewCLM x)) q :=
    ((contDiff_matrixExp_dexp (d := D + 1) (k := 1)).differentiable one_ne_zero
      (spectralRaySkewCLM q)).comp q spectralRaySkewCLM.differentiableAt
  have hNegdiff : DifferentiableAt ℝ
      (fun x : SpectralRayDomain D => NormedSpace.exp (-spectralRaySkewCLM x)) q :=
    ((contDiff_matrixExp_dexp (d := D + 1) (k := 1)).differentiable one_ne_zero
      (-spectralRaySkewCLM q)).comp q spectralRaySkewCLM.differentiableAt.neg
  have hdiff : DifferentiableAt ℝ (spectralRayMatrix V) q := by
    rw [show spectralRayMatrix V = (fun x : SpectralRayDomain D =>
      (V : CMatrix (D + 1)) * NormedSpace.exp (spectralRaySkewCLM x) * spectralDiagonal x *
        NormedSpace.exp (-spectralRaySkewCLM x) * star (V : CMatrix (D + 1))) from
      funext (spectralRayMatrix_eq_diagonal V)]
    exact ((((differentiableAt_const (V : CMatrix (D + 1))).mul hEdiff).mul
      (hasFDerivAt_spectralDiagonal q).differentiableAt).mul hNegdiff).mul_const _
  have heq := hdiff.hasFDerivAt.hasLineDerivAt δ |>.unique (hfull.congr_of_eventuallyEq (by
    filter_upwards [] with s
    rw [spectralRayMatrix_eq_diagonal]
    simp only [map_add, map_smul, Pi.mul_apply]))
  simp only [Pi.mul_apply, zero_smul, add_zero, zero_mul, zero_add] at heq
  rw [spectral_fderiv_exp_neg_apply] at heq
  simp only [spectral_fderiv_exp_eq_exp_dexpLeft] at heq
  have hNE : NormedSpace.exp (-spectralRaySkewCLM q) * NormedSpace.exp (spectralRaySkewCLM q) =
      (1 : CMatrix (D + 1)) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (spectralRaySkewCLM q)).neg_left]
    simp
  calc
    _ = ((V : CMatrix (D + 1)) * (NormedSpace.exp (spectralRaySkewCLM q) *
          dexpLeftCLM (spectralRaySkewCLM q) (spectralRaySkewCLM δ)) * spectralDiagonal q *
            NormedSpace.exp (-spectralRaySkewCLM q) * star (V : CMatrix (D + 1)) +
        (V : CMatrix (D + 1)) * NormedSpace.exp (spectralRaySkewCLM q) *
          spectralDiagonalRealCLM (coneDeriv (spectralConeInputCLM q) (spectralConeInputCLM δ)) *
            NormedSpace.exp (-spectralRaySkewCLM q) * star (V : CMatrix (D + 1))) +
        (V : CMatrix (D + 1)) * NormedSpace.exp (spectralRaySkewCLM q) * spectralDiagonal q *
          (-NormedSpace.exp (-spectralRaySkewCLM q) *
            (NormedSpace.exp (spectralRaySkewCLM q) *
              dexpLeftCLM (spectralRaySkewCLM q) (spectralRaySkewCLM δ)) *
              NormedSpace.exp (-spectralRaySkewCLM q)) * star (V : CMatrix (D + 1)) := by
      convert heq using 1; noncomm_ring
    _ = _ := spectral_factor_exp_derivative _ _ _ _ _ _ _ hNE

private theorem spectralRaySkewCLM_offdiagRayPoint {D : ℕ}
    (A : OffDiagonalCoords (D + 1)) (y : Fin D → ℝ) (t : ℝ) :
    spectralRaySkewCLM (offdiagRayPoint A y t) = offdiagInputCLM A := by
  rw [spectralRaySkewCLM_apply]
  ext i j
  by_cases h : i < j <;> by_cases h' : j < i <;>
    simp [skewOffDiagonal, offdiagRayPoint, rayOffRe, rayOffIm,
      offdiagInputCLM_apply, h, h']

private theorem spectralRaySkewCLM_eq_offdiagInput {D : ℕ} (δ : SpectralRayDomain D) :
    spectralRaySkewCLM δ = offdiagInputCLM (spectralOffdiagPartCLM δ) := rfl

private theorem fderiv_spectralRayMatrix_offdiag {D : ℕ}
    (V : MatrixUnitary (D + 1)) (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) (t : ℝ) (δ : SpectralRayDomain D) :
    spectralRayMatrixFderiv V (offdiagRayPoint A y t) δ =
      (V : CMatrix (D + 1)) * NormedSpace.exp (offdiagInputCLM A) *
        ((t : ℂ) •
          (offdiagInputCLM (offdiagDexpT A (spectralOffdiagPartCLM δ)) *
              Matrix.diagonal (fun i => (simplexComplete y i : ℂ)) -
            Matrix.diagonal (fun i => (simplexComplete y i : ℂ)) *
              offdiagInputCLM (offdiagDexpT A (spectralOffdiagPartCLM δ))) +
          spectralDiagonalRealCLM
            (coneDeriv (Fin.snoc y t) (spectralConeInputCLM δ))) *
        NormedSpace.exp (-offdiagInputCLM A) * star (V : CMatrix (D + 1)) := by
  rw [fderiv_spectralRayMatrix_apply, spectralRaySkewCLM_offdiagRayPoint,
    spectralDiagonal_eq_smul]
  have hy : rayY (offdiagRayPoint A y t) = y := by
    funext j
    exact offdiagRayPoint_y A y t j
  rw [hy]
  change _ = (V : CMatrix (D + 1)) * NormedSpace.exp (offdiagInputCLM A) *
    ((t : ℂ) •
      (offdiagInputCLM (offdiagDexpT A (spectralOffdiagPartCLM δ)) *
          Matrix.diagonal (fun i => (simplexComplete y i : ℂ)) -
        Matrix.diagonal (fun i => (simplexComplete y i : ℂ)) *
          offdiagInputCLM (offdiagDexpT A (spectralOffdiagPartCLM δ))) + _) * _ * _
  rw [← spectral_dexpLeft_commutator A (spectralOffdiagPartCLM δ) (simplexComplete y)]
  simp only [spectralRaySkewCLM_eq_offdiagInput, offdiagRayPoint_t, hy,
    spectralConeInputCLM_apply, smul_sub, Matrix.mul_smul, Matrix.smul_mul]

private noncomputable def spectralHermitianCoordsCLM {D : ℕ} :
    CMatrix D →L[ℝ] HermitianCoords D :=
  LinearMap.toContinuousLinearMap
    { toFun := hermitianCoordsOfMatrix
      map_add' := by
        intro M N
        apply WithLp.ofLp_injective 2
        funext q
        rcases q with i | ⟨ij, b⟩
        · simp [hermitianCoordsOfMatrix]
        · by_cases hb : b = 0 <;> simp [hermitianCoordsOfMatrix, hb]
      map_smul' := by
        intro c M
        apply WithLp.ofLp_injective 2
        funext q
        rcases q with i | ⟨ij, b⟩
        · simp [hermitianCoordsOfMatrix, Complex.real_smul]
        · by_cases hb : b = 0 <;>
            simp [hermitianCoordsOfMatrix, Complex.real_smul, hb] }

private theorem differentiable_spectralRayMatrix {D : ℕ}
    (V : MatrixUnitary (D + 1)) : Differentiable ℝ (spectralRayMatrix V) := by
  intro q
  have hEdiff : DifferentiableAt ℝ
      (fun x : SpectralRayDomain D => NormedSpace.exp (spectralRaySkewCLM x)) q :=
    ((contDiff_matrixExp_dexp (d := D + 1) (k := 1)).differentiable one_ne_zero
      (spectralRaySkewCLM q)).comp q spectralRaySkewCLM.differentiableAt
  have hNegdiff : DifferentiableAt ℝ
      (fun x : SpectralRayDomain D => NormedSpace.exp (-spectralRaySkewCLM x)) q :=
    ((contDiff_matrixExp_dexp (d := D + 1) (k := 1)).differentiable one_ne_zero
      (-spectralRaySkewCLM q)).comp q spectralRaySkewCLM.differentiableAt.neg
  rw [show spectralRayMatrix V = (fun x : SpectralRayDomain D =>
    (V : CMatrix (D + 1)) * NormedSpace.exp (spectralRaySkewCLM x) * spectralDiagonal x *
      NormedSpace.exp (-spectralRaySkewCLM x) * star (V : CMatrix (D + 1))) from
    funext (spectralRayMatrix_eq_diagonal V)]
  exact ((((differentiableAt_const (V : CMatrix (D + 1))).mul hEdiff).mul
    (hasFDerivAt_spectralDiagonal q).differentiableAt).mul hNegdiff).mul_const _

private theorem spectralRaySelfDeriv_eq_matrix {D : ℕ}
    (V : MatrixUnitary (D + 1)) (q : SpectralRayDomain D) :
    spectralRaySelfDeriv V q =
      (spectralDomainLinearIsometry D).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (spectralHermitianCoordsCLM.comp (spectralRayMatrixFderiv V q)) := by
  have hmatrix := (differentiable_spectralRayMatrix V q).hasFDerivAt
  have hcomp := (spectralDomainLinearIsometry D).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt.comp q (spectralHermitianCoordsCLM.hasFDerivAt.comp q hmatrix)
  exact (hasFDerivAt_spectralSelfMap V q).unique hcomp

private theorem offdiagRayPoint_zero_eq_rayPointZero_general {D : ℕ}
    (y : Fin D → ℝ) (t : ℝ) :
    offdiagRayPoint (0 : OffDiagonalCoords (D + 1)) y t = rayPointZero y t := by
  apply WithLp.ofLp_injective 2
  funext x
  rcases x with p | j
  · simp [offdiagRayPoint, rayPointZero]
  · rcases j with _ | j <;> rfl

theorem coe_offdiagSpectralUnitary {D : ℕ} (A : OffDiagonalCoords D) :
    (offdiagSpectralUnitary A : CMatrix D) = NormedSpace.exp (offdiagInputCLM A) := by
  cases D with
  | zero =>
      have hA : A = 0 := Subsingleton.elim _ _
      subst A
      simp [offdiagSpectralUnitary, offdiagInputCLM_zero]
  | succ D =>
      change NormedSpace.exp (skewOffDiagonal (offdiagRayPoint A 0 0)) = _
      exact congrArg NormedSpace.exp
        ((spectralRaySkewCLM_apply (offdiagRayPoint A 0 0)).symm.trans
          (spectralRaySkewCLM_offdiagRayPoint A 0 0))

theorem spectral_exp_neg_offdiagInput {D : ℕ} (A : OffDiagonalCoords D) :
    NormedSpace.exp (-offdiagInputCLM A) = star (NormedSpace.exp (offdiagInputCLM A)) := by
  have hskew : star (offdiagInputCLM A) = -offdiagInputCLM A := spectral_offdiagInput_skew A
  change NormedSpace.exp (-offdiagInputCLM A) = (NormedSpace.exp (offdiagInputCLM A))ᴴ
  calc
    NormedSpace.exp (-offdiagInputCLM A) = NormedSpace.exp (star (offdiagInputCLM A)) :=
      congrArg _ hskew.symm
    _ = (NormedSpace.exp (offdiagInputCLM A))ᴴ := Matrix.exp_conjTranspose _

@[simp] private theorem spectralRaySkewCLM_tangentDexp {D : ℕ}
    (A : OffDiagonalCoords (D + 1)) (δ : SpectralRayDomain D) :
    spectralRaySkewCLM (spectralTangentDexp A δ) =
      offdiagInputCLM (offdiagDexpT A (spectralOffdiagPartCLM δ)) := by
  rw [spectralRaySkewCLM_eq_offdiagInput, spectralOffdiagPart_tangentDexp]

private theorem spectralRayMatrixFderiv_offdiag_eq_zero {D : ℕ}
    (V : MatrixUnitary (D + 1)) (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) (t : ℝ) (δ : SpectralRayDomain D) :
    spectralRayMatrixFderiv V (offdiagRayPoint A y t) δ =
      spectralRayMatrixFderiv (V * offdiagSpectralUnitary A) (rayPointZero y t)
        (spectralTangentDexp A δ) := by
  let W := V * offdiagSpectralUnitary A
  rw [fderiv_spectralRayMatrix_offdiag]
  have hzero := fderiv_spectralRayMatrix_offdiag W (0 : OffDiagonalCoords (D + 1)) y t
    (spectralTangentDexp A δ)
  rw [offdiagRayPoint_zero_eq_rayPointZero_general] at hzero
  rw [hzero]
  simp only [offdiagInputCLM_zero, offdiagDexpT_zero, one_apply_eq_self,
    spectralOffdiagPart_tangentDexp, spectralConeInput_tangentDexp,
    NormedSpace.exp_zero, neg_zero]
  simp only [W, Submonoid.coe_mul, star_mul, coe_offdiagSpectralUnitary,
    spectral_exp_neg_offdiagInput, Matrix.mul_assoc]
  noncomm_ring

private theorem spectralRaySelfDeriv_offdiag_eq_zero_comp {D : ℕ}
    (V : MatrixUnitary (D + 1)) (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) (t : ℝ) :
    spectralRaySelfDeriv V (offdiagRayPoint A y t) =
      (spectralRayDerivAtZero (V * offdiagSpectralUnitary A) y t).comp
        (spectralTangentDexp A) := by
  let W := V * offdiagSpectralUnitary A
  have hvar := spectralRaySelfDeriv_eq_matrix V (offdiagRayPoint A y t)
  have hzero := spectralRaySelfDeriv_eq_matrix W (rayPointZero y t)
  rw [spectralRaySelfDeriv, spectralRayDeriv_eq_atZero] at hzero
  apply ContinuousLinearMap.ext
  intro δ
  rw [hvar, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hzero, ContinuousLinearMap.comp_apply,
    spectralRayMatrixFderiv_offdiag_eq_zero]
  rfl

/-- The variable-point spectral Jacobian has the projected left-trivialized `dexp`
block as a factor. This is the general form of `d2_det_spectralRaySelfDeriv`;
the zero-ray determinant is used only through the proved factorization at the
translated unitary `V * offdiagSpectralUnitary A`. -/
theorem det_spectralRaySelfDeriv {D : ℕ}
    (V : MatrixUnitary (D + 1)) (A : OffDiagonalCoords (D + 1))
    (y : Fin D → ℝ) {t : ℝ} (ht : 0 < t) :
    |(spectralRaySelfDeriv V (offdiagRayPoint A y t)).det| =
      |(offdiagDexpT A).det| *
        t ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete y) := by
  let W := V * offdiagSpectralUnitary A
  rw [spectralRaySelfDeriv_offdiag_eq_zero_comp]
  change |LinearMap.det ((spectralRayDerivAtZero W y t).toLinearMap.comp
    (spectralTangentDexp A).toLinearMap)| = _
  rw [LinearMap.det_comp, abs_mul, det_spectralRayDerivAtZero W y ht]
  have hT := det_spectralTangentDexp A
  change LinearMap.det (spectralTangentDexp A).toLinearMap = (offdiagDexpT A).det at hT
  rw [hT]
  ring

/-- At zero off-diagonal coordinate, the general variable formula reduces to the
already established zero-ray Jacobian. -/
theorem det_spectralRaySelfDeriv_zero {D : ℕ}
    (V : MatrixUnitary (D + 1)) (y : Fin D → ℝ) {t : ℝ} (ht : 0 < t) :
    |(spectralRaySelfDeriv V (offdiagRayPoint (0 : OffDiagonalCoords (D + 1)) y t)).det| =
      t ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete y) := by
  have hdet : (1 : OffDiagonalCoords (D + 1) →L[ℝ]
      OffDiagonalCoords (D + 1)).det = 1 := by
    exact LinearMap.det_id
  rw [det_spectralRaySelfDeriv V 0 y ht, offdiagDexpT_zero, hdet,
    abs_one, one_mul]

noncomputable def d2OffdiagPart (q : SpectralRayDomain 1) : OffDiagonalCoords 2 :=
  WithLp.toLp 2 fun p => q (Sum.inl p)

def d2OrbitEvent : Set (SpectralRayDomain 1) :=
  {q | d2OffdiagPart q ∈ O_z ∧ (rayY q) 0 ∈ E_y ∧ rayT q ∈ E_t}

noncomputable def d2OrbitSource
    (e : OpenPartialHomeomorph (SpectralRayDomain 1) (SpectralRayDomain 1)) :
    Measure (SpectralRayDomain 1) :=
  (volume.restrict (e.source ∩ d2OrbitEvent)).withDensity
    (fun q => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖))

noncomputable def d2OrbitPoint (V : MatrixUnitary 2) (q : SpectralRayDomain 1) :
    PositiveHermitian 2 := by
  classical
  exact if h : (matrixOfHermitianCoords (spectralRayMap V q)).PosDef then
    ⟨spectralRayMap V q, h⟩
  else
    ⟨hermitianCoordsOfMatrix (1 : CMatrix 2), by
      rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ Matrix.PosDef.one.1]
      exact Matrix.PosDef.one⟩

noncomputable def d2OrbitScalar : ℝ≥0∞ :=
  (ENNReal.ofReal (hermitianFrobeniusFactor 2))⁻¹

@[simp] theorem d2OffdiagPart_offdiagRayPoint (A : OffDiagonalCoords 2)
    (y : Fin 1 → ℝ) (t : ℝ) : d2OffdiagPart (offdiagRayPoint A y t) = A := rfl

@[simp] theorem offdiagRayPoint_d2OffdiagPart (q : SpectralRayDomain 1) :
    offdiagRayPoint (d2OffdiagPart q) (rayY q) (rayT q) = q := by
  apply WithLp.ofLp_injective 2
  funext x
  rcases x with p | j
  · rfl
  · rcases j with _ | j <;> rfl

private theorem continuous_d2OffdiagPart : Continuous d2OffdiagPart := by
  unfold d2OffdiagPart
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro p
  exact PiLp.continuous_apply 2 _ (Sum.inl p)

private theorem continuous_rayY_one : Continuous (rayY (D := 1)) := by
  apply continuous_pi
  intro j
  exact PiLp.continuous_apply 2 _ (Sum.inr (some j))

private theorem continuous_rayT_one : Continuous (rayT (D := 1)) :=
  PiLp.continuous_apply 2 _ (Sum.inr none)

theorem isOpen_d2OrbitEvent : IsOpen d2OrbitEvent := by
  have hEy : IsOpen E_y := isOpen_Ioo
  have hEt : IsOpen E_t := isOpen_Ioo
  have hcontY : Continuous (fun q : SpectralRayDomain 1 => rayY q 0) :=
    (continuous_apply 0).comp continuous_rayY_one
  rw [show d2OrbitEvent = (d2OffdiagPart ⁻¹' O_z) ∩
    ((fun q : SpectralRayDomain 1 => rayY q 0) ⁻¹' E_y) ∩ (rayT ⁻¹' E_t) by
      ext q
      simp [d2OrbitEvent, and_assoc]]
  exact ((isOpen_O_z.preimage continuous_d2OffdiagPart).inter
    (hEy.preimage hcontY)).inter (hEt.preimage continuous_rayT_one)

theorem measurableSet_d2OrbitEvent : MeasurableSet d2OrbitEvent :=
  isOpen_d2OrbitEvent.measurableSet

private theorem zero_mem_O_z : (0 : OffDiagonalCoords 2) ∈ O_z := by
  refine ⟨0, ?_, by simp⟩
  exact Metric.mem_ball_self (by positivity : 0 < Real.pi / 4)

private theorem offdiagRayPoint_zero_eq_rayPointZero (y : Fin 1 → ℝ) (t : ℝ) :
    offdiagRayPoint (0 : OffDiagonalCoords 2) y t = rayPointZero y t := by
  apply WithLp.ofLp_injective 2
  funext x
  rcases x with p | j
  · simp [offdiagRayPoint, rayPointZero]
  · rcases j with _ | j <;> rfl

theorem d2_restrictedOrbit_nonempty (V : MatrixUnitary 2)
    (q₀ : SpectralRayDomain 1) (hq₀ : SpectralChartPoint q₀)
    (hy₀ : (rayY q₀) 0 ∈ E_y) (ht₀ : rayT q₀ ∈ E_t) :
    ((spectralRaySelfChartAt V hq₀).source ∩ d2OrbitEvent).Nonempty := by
  let q := offdiagRayPoint (0 : OffDiagonalCoords 2) (rayY q₀) (rayT q₀)
  have hq : q = rayPointZero (rayY q₀) (rayT q₀) := offdiagRayPoint_zero_eq_rayPointZero _ _
  refine ⟨q, ?_, ?_⟩
  · rw [hq]
    exact (hasStrictFDerivAt_spectralSelfMap_zero V (rayY q₀) hq₀.2.1
      hq₀.2.2).mem_toOpenPartialHomeomorph_source
  · refine ⟨?_, ?_, ?_⟩
    · simp [q, zero_mem_O_z]
    · simpa [q] using hy₀
    · simpa [q] using ht₀

theorem d2OrbitScalar_eq_half : d2OrbitScalar = 1 / 2 := by
  norm_num [d2OrbitScalar, hermitianFrobeniusFactor]

theorem d2OrbitScalar_pos : 0 < d2OrbitScalar := by
  rw [d2OrbitScalar_eq_half]
  norm_num

theorem d2OrbitScalar_lt_top : d2OrbitScalar < ∞ := by
  rw [d2OrbitScalar_eq_half]
  norm_num

private theorem d2_event_posDef (V : MatrixUnitary 2) {q : SpectralRayDomain 1}
    (hq : q ∈ d2OrbitEvent) : (spectralRayMatrix V q).PosDef := by
  have hy := hq.2.1
  change rayY q 0 ∈ Set.Ioo (2 / 3 : ℝ) (6 / 7) at hy
  have ht := hq.2.2
  change rayT q ∈ Set.Ioo (1 : ℝ) 2 at ht
  apply spectralRayMap_posDef
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [simplexComplete_last, Fin.sum_univ_one]
      exact sub_pos.mpr (by linarith [hy.2])
    · fin_cases j
      simp only [simplexComplete_castSucc]
      exact lt_trans (by norm_num) hy.1
  · exact lt_trans zero_lt_one ht.1

theorem d2_event_posDef_coords (V : MatrixUnitary 2) {q : SpectralRayDomain 1}
    (hq : q ∈ d2OrbitEvent) :
    (matrixOfHermitianCoords (spectralRayMap V q)).PosDef := by
  rw [spectralRayMap, matrixOfHermitianCoords_hermitianCoordsOfMatrix _
    (spectralRayMatrix_isHermitian V q)]
  exact d2_event_posDef V hq

theorem d2OrbitPoint_of_mem_event (V : MatrixUnitary 2) {q : SpectralRayDomain 1}
    (hq : q ∈ d2OrbitEvent) :
    d2OrbitPoint V q = ⟨spectralRayMap V q, d2_event_posDef_coords V hq⟩ := by
  simp [d2OrbitPoint, d2_event_posDef_coords V hq]

@[simp] theorem d2OrbitPoint_coords_of_mem_event (V : MatrixUnitary 2)
    {q : SpectralRayDomain 1} (hq : q ∈ d2OrbitEvent) :
    (d2OrbitPoint V q).1 = spectralRayMap V q := by
  rw [d2OrbitPoint_of_mem_event V hq]

theorem matrixOfHermitianCoords_d2OrbitPoint_of_mem_event (V : MatrixUnitary 2)
    {q : SpectralRayDomain 1} (hq : q ∈ d2OrbitEvent) :
    matrixOfHermitianCoords (d2OrbitPoint V q).1 = spectralRayMatrix V q := by
  rw [d2OrbitPoint_coords_of_mem_event V hq, spectralRayMap,
    matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (spectralRayMatrix_isHermitian V q)]

private theorem continuous_d2OrbitSinc :
    Continuous (fun q : SpectralRayDomain 1 =>
      sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖) :=
  continuous_sinc₂.comp (continuous_norm.comp
    (offdiagComplexLinearEquiv.continuous.comp continuous_d2OffdiagPart))

private theorem measurable_d2OrbitSinc :
    Measurable (fun q : SpectralRayDomain 1 =>
      ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖)) :=
  ENNReal.continuous_ofReal.comp continuous_d2OrbitSinc |>.measurable

private theorem W₂_pos_of_mem {y t : ℝ} (hy : y ∈ E_y) (ht : 0 < t) : 0 < W₂ y t := by
  change y ∈ Set.Ioo (2 / 3 : ℝ) (6 / 7) at hy
  have hy' : 0 < 2 * y - 1 := by linarith [hy.1]
  exact mul_pos (pow_pos ht 3) (sq_pos_of_pos hy')

private theorem d2_abs_det_spectralRaySelfDeriv_pos (V : MatrixUnitary 2)
    (A : OffDiagonalCoords 2) (hA : A ∈ O_z) {y : ℝ} (hy : y ∈ E_y) {t : ℝ}
    (ht : 0 < t) : 0 < |(spectralRaySelfDeriv V (offdiagRayPoint A ![y] t)).det| := by
  rw [d2_det_spectralRaySelfDeriv V A hA y ht]
  simpa only [W₂, mul_assoc] using
    mul_pos (sinc₂_pos_of_mem_O_z hA) (W₂_pos_of_mem hy ht)

theorem d2_sinc_div_spectralRaySelfDeriv (V : MatrixUnitary 2)
    (A : OffDiagonalCoords 2) (hA : A ∈ O_z) (y : ℝ) (hy : y ∈ E_y) {t : ℝ}
    (ht : 0 < t) :
    sinc₂ ‖offdiagComplexLinearEquiv A‖ /
      |(spectralRaySelfDeriv V (offdiagRayPoint A ![y] t)).det| = (W₂ y t)⁻¹ := by
  rw [d2_det_spectralRaySelfDeriv V A hA y ht]
  have hs := sinc₂_pos_of_mem_O_z hA
  have hW := W₂_pos_of_mem hy ht
  change sinc₂ ‖offdiagComplexLinearEquiv A‖ /
    (sinc₂ ‖offdiagComplexLinearEquiv A‖ * t ^ 3 * (2 * y - 1) ^ 2) = (W₂ y t)⁻¹
  rw [show sinc₂ ‖offdiagComplexLinearEquiv A‖ * t ^ 3 * (2 * y - 1) ^ 2 =
    sinc₂ ‖offdiagComplexLinearEquiv A‖ * W₂ y t by rw [W₂]; ring]
  field_simp [hs.ne', hW.ne']

private theorem d2_sinc_mul_inv_jacobian (V : MatrixUnitary 2) {q : SpectralRayDomain 1}
    (hq : q ∈ d2OrbitEvent) :
    ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖) *
        (ENNReal.ofReal |(spectralRaySelfDeriv V q).det|)⁻¹ =
      (ENNReal.ofReal (W₂ ((rayY q) 0) (rayT q)))⁻¹ := by
  have hyvec : rayY q = ![rayY q 0] := by
    funext j
    fin_cases j
    rfl
  have hpoint : offdiagRayPoint (d2OffdiagPart q) ![rayY q 0] (rayT q) = q := by
    rw [← hyvec]
    exact offdiagRayPoint_d2OffdiagPart q
  rw [← hpoint]
  simp only [d2OffdiagPart_offdiagRayPoint, offdiagRayPoint_y, offdiagRayPoint_t,
    Matrix.cons_val_zero]
  have ht : 0 < rayT q := by
    have ht' := hq.2.2
    change rayT q ∈ Set.Ioo (1 : ℝ) 2 at ht'
    exact lt_trans zero_lt_one ht'.1
  have hJ := d2_abs_det_spectralRaySelfDeriv_pos V (d2OffdiagPart q) hq.1 hq.2.1 ht
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hJ,
    d2_sinc_div_spectralRaySelfDeriv V _ hq.1 _ hq.2.1 ht,
    ENNReal.ofReal_inv_of_pos (W₂_pos_of_mem hq.2.1 ht)]

private theorem d2_spectralRayMatrix_charpoly (V : MatrixUnitary 2)
    (q : SpectralRayDomain 1) :
    (spectralRayMatrix V q).charpoly = ∏ i,
      (Polynomial.X - Polynomial.C ((rayT q * simplexComplete (rayY q) i : ℝ) : ℂ)) := by
  have heq : spectralRayMatrix V q = (rayT q : ℂ) •
      ((V : CMatrix 2) * ((spectralRayUnitary q : CMatrix 2) *
        Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
          star (spectralRayUnitary q : CMatrix 2)) * star (V : CMatrix 2)) := by
    rw [spectralRayMatrix, exp_neg_skewOffDiagonal]
    simp only [← spectralRayUnitary_coe, Matrix.mul_assoc]
  rw [heq, ← Matrix.smul_mul, ← Matrix.mul_smul, charpoly_unitary_conj_haar]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, charpoly_unitary_conj_haar]
  rw [← Matrix.diagonal_smul, Matrix.charpoly_diagonal]
  simp

private theorem d2_spectralRayMatrix_roots (V : MatrixUnitary 2)
    (q : SpectralRayDomain 1) :
    (spectralRayMatrix V q).charpoly.roots = Multiset.map
      (fun i => ((rayT q * simplexComplete (rayY q) i : ℝ) : ℂ)) Finset.univ.val := by
  rw [d2_spectralRayMatrix_charpoly, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  · simp only [Finset.prod_ne_zero_iff]
    intro a _
    simpa only [← map_mul] using Polynomial.X_sub_C_ne_zero
      (((rayT q * simplexComplete (rayY q) a : ℝ) : ℂ))

private theorem simplexComplete_rayY_eq_w₂ (q : SpectralRayDomain 1) :
    simplexComplete (rayY q) = w₂ ((rayY q) 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [simplexComplete_last, Fin.sum_univ_one]
    simp [w₂]
  · fin_cases j
    simp only [simplexComplete_castSucc]
    simp [w₂]

private theorem strictAnti_simplexComplete_rayY_of_event {q : SpectralRayDomain 1}
    (hq : q ∈ d2OrbitEvent) : StrictAnti (simplexComplete (rayY q)) := by
  rw [simplexComplete_rayY_eq_w₂]
  apply strictAnti_w₂
  have hy := hq.2.1
  change rayY q 0 ∈ Set.Ioo (2 / 3 : ℝ) (6 / 7) at hy
  linarith [hy.1]

private theorem spectrumOfHermitian_congr_d2 {A B : CMatrix 2}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    spectrumOfHermitian hA = spectrumOfHermitian hB := by
  cases h
  rfl

private theorem spectrumOfCoords_spectralRayMap_of_event (V : MatrixUnitary 2)
    {q : SpectralRayDomain 1} (hq : q ∈ d2OrbitEvent) :
    spectrumOfCoords (spectralRayMap V q) = rayT q • w₂ ((rayY q) 0) := by
  have ht : 0 < rayT q := by
    have ht' := hq.2.2
    change rayT q ∈ Set.Ioo (1 : ℝ) 2 at ht'
    exact lt_trans zero_lt_one ht'.1
  have hstrict : StrictAnti (fun i : Fin 2 => rayT q * simplexComplete (rayY q) i) := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (strictAnti_simplexComplete_rayY_of_event hq hij) ht
  have hspec := spectrumOfHermitian_eq_comp_cast_of_antitone_haar
    (spectralRayMatrix_isHermitian V q) (d2_spectralRayMatrix_roots V q) hstrict.antitone
  have hmatrix : matrixOfHermitianCoords (spectralRayMap V q) = spectralRayMatrix V q := by
    rw [spectralRayMap, matrixOfHermitianCoords_hermitianCoordsOfMatrix _
      (spectralRayMatrix_isHermitian V q)]
  have hcongr : spectrumOfCoords (spectralRayMap V q) =
      spectrumOfHermitian (spectralRayMatrix_isHermitian V q) :=
    spectrumOfHermitian_congr_d2 _ _ hmatrix
  refine hcongr.trans ?_
  funext i
  rw [hspec]
  change rayT q * simplexComplete (rayY q) (Fin.cast (Fintype.card_fin 2).symm i) =
    rayT q * w₂ ((rayY q) 0) i
  rw [simplexComplete_rayY_eq_w₂]
  exact congrArg (fun j => rayT q * w₂ ((rayY q) 0) j) (by apply Fin.ext; rfl)

theorem d2OrbitPoint_trace_of_mem_event (V : MatrixUnitary 2) {q : SpectralRayDomain 1}
    (hq : q ∈ d2OrbitEvent) :
    (matrixOfHermitianCoords (d2OrbitPoint V q).1).trace.re = rayT q := by
  rw [matrixOfHermitianCoords_d2OrbitPoint_of_mem_event V hq, spectralRayMatrix_trace]
  rfl

theorem d2OrbitPoint_spectrum_of_mem_event (V : MatrixUnitary 2) {q : SpectralRayDomain 1}
    (hq : q ∈ d2OrbitEvent) :
    spectrumOfCoords (d2OrbitPoint V q).1 = rayT q • w₂ ((rayY q) 0) := by
  rw [d2OrbitPoint_coords_of_mem_event V hq, spectrumOfCoords_spectralRayMap_of_event V hq]

theorem d2OrbitPoint_vandermonde_of_mem_event (V : MatrixUnitary 2)
    {q : SpectralRayDomain 1} (hq : q ∈ d2OrbitEvent) :
    vandermondeSquared (spectrumOfCoords (d2OrbitPoint V q).1) =
      (rayT q) ^ 2 * (2 * (rayY q) 0 - 1) ^ 2 := by
  rw [d2OrbitPoint_spectrum_of_mem_event V hq, vandermondeSquared_fin_two]
  simp [w₂]
  ring

theorem d2OrbitPoint_targetDensity (V : MatrixUnitary 2) {q : SpectralRayDomain 1}
    (hq : q ∈ d2OrbitEvent) :
    ENNReal.ofReal ((matrixOfHermitianCoords (d2OrbitPoint V q).1).trace.re ^ 1 *
      vandermondeSquared (spectrumOfCoords (d2OrbitPoint V q).1)) =
        ENNReal.ofReal (W₂ ((rayY q) 0) (rayT q)) := by
  rw [d2OrbitPoint_trace_of_mem_event V hq, d2OrbitPoint_vandermonde_of_mem_event V hq]
  congr 1
  simp only [W₂]
  ring

private theorem measurable_d2OrbitTargetDensity :
    Measurable (fun H : PositiveHermitian 2 => ENNReal.ofReal
      ((matrixOfHermitianCoords H.1).trace.re ^ 1 *
        vandermondeSquared (spectrumOfCoords H.1))) := by
  have hmat : Measurable (fun H : PositiveHermitian 2 => matrixOfHermitianCoords H.1) :=
    measurable_matrixOfHermitianCoords.comp measurable_subtype_coe
  have htrace : Measurable (fun H : PositiveHermitian 2 =>
      (matrixOfHermitianCoords H.1).trace.re) := by
    apply Complex.measurable_re.comp
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat)
  have heq : (fun H : PositiveHermitian 2 => ENNReal.ofReal
      ((matrixOfHermitianCoords H.1).trace.re ^ 1 *
        vandermondeSquared (spectrumOfCoords H.1))) =
      (fun H => ENNReal.ofReal ((matrixOfHermitianCoords H.1).trace.re ^ 1) *
        hermitianDiscriminantAbsFactor H) := by
    funext H
    rw [hermitianDiscriminantAbsFactor_eq]
    have htr : 0 < (matrixOfHermitianCoords H.1).trace.re := positiveTraceReal_pos H
    exact ENNReal.ofReal_mul (pow_nonneg htr.le 1)
  rw [heq]
  exact (htrace.pow_const 1).ennreal_ofReal.mul measurable_hermitianDiscriminantAbsFactor

theorem measurable_d2OrbitPoint (V : MatrixUnitary 2) : Measurable (d2OrbitPoint V) := by
  classical
  apply Measurable.subtype_mk
  have hpos : MeasurableSet {q : SpectralRayDomain 1 |
      (matrixOfHermitianCoords (spectralRayMap V q)).PosDef} :=
    (isOpen_positiveHermitian 2).measurableSet.preimage (measurable_spectralRayMap V)
  have hmeas : Measurable (fun q : SpectralRayDomain 1 =>
      if q ∈ {q | (matrixOfHermitianCoords (spectralRayMap V q)).PosDef} then
        spectralRayMap V q else hermitianCoordsOfMatrix (1 : CMatrix 2)) :=
    (measurable_spectralRayMap V).ite hpos measurable_const
  have hfun : (fun q : SpectralRayDomain 1 => (d2OrbitPoint V q).1) =
      (fun q => if q ∈ {q | (matrixOfHermitianCoords (spectralRayMap V q)).PosDef} then
        spectralRayMap V q else hermitianCoordsOfMatrix (1 : CMatrix 2)) := by
    funext q
    by_cases hq : (matrixOfHermitianCoords (spectralRayMap V q)).PosDef
    · have hpoint : d2OrbitPoint V q = ⟨spectralRayMap V q, hq⟩ := by
        simp [d2OrbitPoint, hq]
      rw [hpoint]
      simp [hq]
    · have hval : (d2OrbitPoint V q).1 = hermitianCoordsOfMatrix (1 : CMatrix 2) := by
        simp [d2OrbitPoint, hq]
      rw [hval]
      simp [hq]
  exact hfun.symm ▸ hmeas

private theorem d2_sinc_mul_W₂_eq_jacobian (V : MatrixUnitary 2)
    {q : SpectralRayDomain 1} (hq : q ∈ d2OrbitEvent) :
    ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖) *
        ENNReal.ofReal (W₂ ((rayY q) 0) (rayT q)) =
      ENNReal.ofReal |(spectralRaySelfDeriv V q).det| := by
  let s := ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖)
  let j := ENNReal.ofReal |(spectralRaySelfDeriv V q).det|
  let w := ENNReal.ofReal (W₂ ((rayY q) 0) (rayT q))
  have hrecip : s * j⁻¹ = w⁻¹ := d2_sinc_mul_inv_jacobian V hq
  have ht : 0 < rayT q := by
    have ht' := hq.2.2
    change rayT q ∈ Set.Ioo (1 : ℝ) 2 at ht'
    exact lt_trans zero_lt_one ht'.1
  have hyvec : rayY q = ![rayY q 0] := by
    funext i
    fin_cases i
    rfl
  have hpoint : offdiagRayPoint (d2OffdiagPart q) ![rayY q 0] (rayT q) = q := by
    rw [← hyvec]
    exact offdiagRayPoint_d2OffdiagPart q
  have hJreal : 0 < |(spectralRaySelfDeriv V q).det| := by
    rw [← hpoint]
    exact d2_abs_det_spectralRaySelfDeriv_pos V _ hq.1 hq.2.1 ht
  have hWreal : 0 < W₂ ((rayY q) 0) (rayT q) := W₂_pos_of_mem hq.2.1 ht
  have hj0 : j ≠ 0 := (ENNReal.ofReal_pos.mpr hJreal).ne'
  have hjtop : j ≠ ∞ := by simp [j]
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr hWreal).ne'
  have hwtop : w ≠ ∞ := by simp [w]
  change s * w = j
  calc
    s * w = (s * j⁻¹) * j * w := by
      rw [mul_assoc s j⁻¹ j, ENNReal.inv_mul_cancel hj0 hjtop, mul_one]
    _ = w⁻¹ * j * w := by rw [hrecip]
    _ = j := by
      rw [mul_comm w⁻¹ j, mul_assoc j w⁻¹ w, ENNReal.inv_mul_cancel hw0 hwtop, mul_one]

private theorem d2_spectralRaySelfChartAt_apply (V : MatrixUnitary 2)
    {q₀ : SpectralRayDomain 1} (hq₀ : SpectralChartPoint q₀) (q : SpectralRayDomain 1) :
    spectralDomainLinearIsometry 1 ((spectralRaySelfChartAt V hq₀) q) = spectralRayMap V q := by
  change spectralDomainLinearIsometry 1 (spectralSelfMap V q) = spectralRayMap V q
  rw [spectralSelfMap_apply, (spectralDomainLinearIsometry 1).apply_symm_apply]

private theorem isOpen_d2_chart_image (V : MatrixUnitary 2)
    {q₀ : SpectralRayDomain 1} (hq₀ : SpectralChartPoint q₀)
    {E : Set (SpectralRayDomain 1)} (hEopen : IsOpen E)
    (hEsource : E ⊆ (spectralRaySelfChartAt V hq₀).source) :
    IsOpen ((spectralRaySelfChartAt V hq₀) '' E) := by
  let e := spectralRaySelfChartAt V hq₀
  let T : Set e.source := Subtype.val ⁻¹' E
  have hTopen : IsOpen T := hEopen.preimage continuous_subtype_val
  have himage : e '' E = (e.source.domRestrict e) '' T := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hEsource hq⟩, hq, rfl⟩
    · rintro ⟨⟨q, hqS⟩, hqE, rfl⟩
      exact ⟨q, hqE, rfl⟩
  rw [himage]
  exact e.isOpenEmbedding_restrict.isOpenMap _ hTopen

private theorem spectralRayMap_image_eq_isometry_image (V : MatrixUnitary 2)
    {q₀ : SpectralRayDomain 1} (hq₀ : SpectralChartPoint q₀)
    {E : Set (SpectralRayDomain 1)} (_hEsource : E ⊆ (spectralRaySelfChartAt V hq₀).source) :
    spectralRayMap V '' E = (spectralDomainLinearIsometry 1) ''
      ((spectralRaySelfChartAt V hq₀) '' E) := by
  ext Q
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(spectralRaySelfChartAt V hq₀) q, ⟨q, hq, rfl⟩,
      d2_spectralRaySelfChartAt_apply V hq₀ q⟩
  · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, (d2_spectralRaySelfChartAt_apply V hq₀ q).symm⟩

private theorem isOpen_d2OrbitPoint_image (V : MatrixUnitary 2)
    {q₀ : SpectralRayDomain 1} (hq₀ : SpectralChartPoint q₀)
    {E : Set (SpectralRayDomain 1)} (hEopen : IsOpen E)
    (hEsource : E ⊆ (spectralRaySelfChartAt V hq₀).source)
    (hEevent : E ⊆ d2OrbitEvent) : IsOpen (d2OrbitPoint V '' E) := by
  have himageOpen : IsOpen (spectralRayMap V '' E) := by
    rw [spectralRayMap_image_eq_isometry_image V hq₀ hEsource]
    exact (spectralDomainLinearIsometry 1).toHomeomorph.isOpenMap _
      (isOpen_d2_chart_image V hq₀ hEopen hEsource)
  have hset : d2OrbitPoint V '' E = Subtype.val ⁻¹' (spectralRayMap V '' E) := by
    ext H
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (d2OrbitPoint_coords_of_mem_event V (hEevent hq)).symm⟩
    · intro hH
      rcases hH with ⟨q, hq, hQ⟩
      refine ⟨q, hq, ?_⟩
      apply Subtype.ext
      rw [d2OrbitPoint_coords_of_mem_event V (hEevent hq)]
      exact hQ
  rw [hset]
  exact himageOpen.preimage continuous_subtype_val

private theorem d2_volume_inter_spectralRayMap_image (V : MatrixUnitary 2)
    {q₀ : SpectralRayDomain 1} (hq₀ : SpectralChartPoint q₀)
    {E : Set (SpectralRayDomain 1)} (hEopen : IsOpen E)
    (hEsource : E ⊆ (spectralRaySelfChartAt V hq₀).source)
    {T : Set (HermitianCoords 2)} (hT : MeasurableSet T) :
    volume (T ∩ spectralRayMap V '' E) =
      ∫⁻ q in (spectralRayMap V ⁻¹' T) ∩ E,
        ENNReal.ofReal |(spectralRaySelfDeriv V q).det| ∂volume := by
  let e := spectralRaySelfChartAt V hq₀
  let L := spectralDomainLinearIsometry 1
  let B := e '' E
  let g : SpectralRayDomain 1 → ℝ≥0∞ := (L ⁻¹' T).indicator 1
  have hBopen : IsOpen B := isOpen_d2_chart_image V hq₀ hEopen hEsource
  have hBtarget : B ⊆ e.target := (Set.image_mono hEsource).trans e.image_source_subset
  have himage : spectralRayMap V '' E = L '' B :=
    spectralRayMap_image_eq_isometry_image V hq₀ hEsource
  have hLopen : IsOpen (L '' B) := L.toHomeomorph.isOpenMap _ hBopen
  have hpreT : MeasurableSet (L ⁻¹' T) := hT.preimage L.continuous.measurable
  have hpre : L ⁻¹' (T ∩ L '' B) = (L ⁻¹' T) ∩ B := by
    rw [Set.preimage_inter, Set.preimage_image_eq _ L.injective]
  have hmeasure : volume ((L ⁻¹' T) ∩ B) = volume (T ∩ L '' B) := by
    rw [← hpre]
    exact (measurePreserving_spectralDomainLinearIsometry 1).measure_preimage
      (hT.inter hLopen.measurableSet).nullMeasurableSet
  have hchart := lintegral_spectralRaySelfChartAt V hq₀ (B.indicator g)
  calc
    volume (T ∩ spectralRayMap V '' E) = volume (T ∩ L '' B) := by rw [himage]
    _ = volume ((L ⁻¹' T) ∩ B) := hmeasure.symm
    _ = volume.restrict B (L ⁻¹' T) := (Measure.restrict_apply hpreT).symm
    _ = ∫⁻ x in L ⁻¹' T, (1 : ℝ≥0∞) ∂volume.restrict B := (setLIntegral_one _).symm
    _ = ∫⁻ x in B, g x ∂volume := by
      change (∫⁻ x in L ⁻¹' T, (1 : ℝ≥0∞) ∂volume.restrict B) =
        ∫⁻ x in B, (L ⁻¹' T).indicator 1 x ∂volume
      rw [lintegral_indicator hpreT]
      simp only [Pi.one_apply]
    _ = ∫⁻ x in e.target, B.indicator g x ∂volume := by
      rw [lintegral_indicator hBopen.measurableSet,
        Measure.restrict_restrict_of_subset hBtarget]
    _ = ∫⁻ q in e.source, ENNReal.ofReal |(spectralRaySelfDeriv V q).det| *
          B.indicator g (spectralSelfMap V q) ∂volume := hchart
    _ = ∫⁻ q in e.source, E.indicator (fun q =>
          ENNReal.ofReal |(spectralRaySelfDeriv V q).det| * g (spectralSelfMap V q)) q
          ∂volume := by
      apply setLIntegral_congr_fun e.open_source.measurableSet
      intro q hq
      by_cases hqE : q ∈ E
      · have hmem : spectralSelfMap V q ∈ B := by
          exact ⟨q, hqE, rfl⟩
        simp only [Set.indicator_of_mem hqE, Set.indicator_of_mem hmem]
      · have hnot : spectralSelfMap V q ∉ B := by
          intro hmem
          rcases hmem with ⟨q', hq', heq⟩
          have hqq : q' = q := e.injOn (hEsource hq') hq heq
          exact hqE (hqq ▸ hq')
        simp only [Set.indicator_of_notMem hqE, Set.indicator_of_notMem hnot, mul_zero]
    _ = ∫⁻ q in E, ENNReal.ofReal |(spectralRaySelfDeriv V q).det| *
          g (spectralSelfMap V q) ∂volume.restrict e.source := by
      rw [lintegral_indicator hEopen.measurableSet]
    _ = ∫⁻ q in E, ENNReal.ofReal |(spectralRaySelfDeriv V q).det| *
          g (spectralSelfMap V q) ∂volume := by
      rw [Measure.restrict_restrict_of_subset hEsource]
    _ = ∫⁻ q in E, (spectralRayMap V ⁻¹' T).indicator
          (fun q => ENNReal.ofReal |(spectralRaySelfDeriv V q).det|) q ∂volume := by
      apply setLIntegral_congr_fun hEopen.measurableSet
      intro q hq
      have hLq : L (spectralSelfMap V q) = spectralRayMap V q :=
        d2_spectralRaySelfChartAt_apply V hq₀ q
      by_cases hmem : spectralRayMap V q ∈ T
      · have hmem' : spectralSelfMap V q ∈ L ⁻¹' T := by
          change L (spectralSelfMap V q) ∈ T
          rwa [hLq]
        have hmemPhi : q ∈ spectralRayMap V ⁻¹' T := hmem
        simp only [g, Set.indicator_of_mem hmem', Set.indicator_of_mem hmemPhi,
          Pi.one_apply, mul_one]
      · have hnot : spectralSelfMap V q ∉ L ⁻¹' T := by
          intro hmem'
          exact hmem (hLq ▸ hmem')
        have hnotPhi : q ∉ spectralRayMap V ⁻¹' T := hmem
        simp only [g, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnotPhi, mul_zero]
    _ = ∫⁻ q in (spectralRayMap V ⁻¹' T) ∩ E,
          ENNReal.ofReal |(spectralRaySelfDeriv V q).det| ∂volume := by
      rw [lintegral_indicator (hT.preimage (measurable_spectralRayMap V)),
        Measure.restrict_restrict (hT.preimage (measurable_spectralRayMap V))]

private theorem d2OrbitPoint_preimage_inter_event (V : MatrixUnitary 2)
    {E : Set (SpectralRayDomain 1)} (hEevent : E ⊆ d2OrbitEvent)
    (S : Set (PositiveHermitian 2)) :
    (d2OrbitPoint V ⁻¹' S) ∩ E = (spectralRayMap V ⁻¹' (Subtype.val '' S)) ∩ E := by
  ext q
  constructor
  · rintro ⟨hqS, hqE⟩
    refine ⟨⟨d2OrbitPoint V q, hqS, d2OrbitPoint_coords_of_mem_event V (hEevent hqE)⟩, hqE⟩
  · rintro ⟨hqS, hqE⟩
    rcases hqS with ⟨H, hHS, hQ⟩
    have hpoint : d2OrbitPoint V q = H := by
      apply Subtype.ext
      exact (d2OrbitPoint_coords_of_mem_event V (hEevent hqE)).trans hQ.symm
    refine ⟨?_, hqE⟩
    change d2OrbitPoint V q ∈ S
    rw [hpoint]
    exact hHS

private theorem subtype_val_image_inter_d2OrbitPoint (V : MatrixUnitary 2)
    {E : Set (SpectralRayDomain 1)} (hEevent : E ⊆ d2OrbitEvent)
    (S : Set (PositiveHermitian 2)) :
    Subtype.val '' (S ∩ d2OrbitPoint V '' E) =
      (Subtype.val '' S) ∩ (spectralRayMap V '' E) := by
  ext Q
  constructor
  · rintro ⟨H, ⟨hHS, q, hqE, hH⟩, hQ⟩
    refine ⟨⟨H, hHS, hQ⟩, q, hqE, ?_⟩
    exact (d2OrbitPoint_coords_of_mem_event V (hEevent hqE)).symm.trans
      ((congrArg Subtype.val hH).trans hQ)
  · rintro ⟨⟨H, hHS, hQ⟩, q, hqE, hqPhi⟩
    refine ⟨H, ⟨hHS, q, hqE, ?_⟩, hQ⟩
    apply Subtype.ext
    exact (d2OrbitPoint_coords_of_mem_event V (hEevent hqE)).trans (hqPhi.trans hQ.symm)

theorem d2_restrictedOrbit_eq (V : MatrixUnitary 2)
    (q₀ : SpectralRayDomain 1) (hq₀ : SpectralChartPoint q₀)
    (hA₀ : d2OffdiagPart q₀ ∈ O_z)
    (hy₀ : (rayY q₀) 0 ∈ E_y) (ht₀ : rayT q₀ ∈ E_t) :
    let e := spectralRaySelfChartAt V hq₀
    let E := e.source ∩ d2OrbitEvent
    (positiveHermitianVolume 2).restrict (d2OrbitPoint V '' E) =
      d2OrbitScalar •
        (Measure.map (d2OrbitPoint V) (d2OrbitSource e)).withDensity
          (fun H => ENNReal.ofReal
            ((matrixOfHermitianCoords H.1).trace.re ^ 1 *
              vandermondeSquared (spectrumOfCoords H.1))) := by
  let e := spectralRaySelfChartAt V hq₀
  let E := e.source ∩ d2OrbitEvent
  let F := d2OrbitPoint V
  let Φ := spectralRayMap V
  let c := d2OrbitScalar
  let G : PositiveHermitian 2 → ℝ≥0∞ := fun H => ENNReal.ofReal
    ((matrixOfHermitianCoords H.1).trace.re ^ 1 * vandermondeSquared (spectrumOfCoords H.1))
  have hEopen : IsOpen E := e.open_source.inter isOpen_d2OrbitEvent
  have hEsource : E ⊆ e.source := Set.inter_subset_left
  have hEevent : E ⊆ d2OrbitEvent := Set.inter_subset_right
  have _hFopen : IsOpen (F '' E) := isOpen_d2OrbitPoint_image V hq₀ hEopen hEsource hEevent
  have hFmeas : Measurable F := measurable_d2OrbitPoint V
  have hGmeas : Measurable G := measurable_d2OrbitTargetDensity
  have hGFmeas : Measurable (fun q => G (F q)) := hGmeas.comp hFmeas
  have _hbase : ((spectralRaySelfChartAt V hq₀).source ∩ d2OrbitEvent).Nonempty :=
    d2_restrictedOrbit_nonempty V q₀ hq₀ hy₀ ht₀
  have _hq₀event : q₀ ∈ d2OrbitEvent := ⟨hA₀, hy₀, ht₀⟩
  ext S hS
  have hFpre : MeasurableSet (F ⁻¹' S) := hS.preimage hFmeas
  have hmem : MeasurableEmbedding (Subtype.val : PositiveHermitian 2 → HermitianCoords 2) :=
    MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian 2).measurableSet
  have hT : MeasurableSet (Subtype.val '' S) := hmem.measurableSet_image' hS
  have hchart : volume ((Subtype.val '' S) ∩ Φ '' E) =
      ∫⁻ q in (Φ ⁻¹' (Subtype.val '' S)) ∩ E,
        ENNReal.ofReal |(spectralRaySelfDeriv V q).det| ∂volume :=
    d2_volume_inter_spectralRayMap_image V hq₀ hEopen hEsource hT
  have hpreimage : (F ⁻¹' S) ∩ E = (Φ ⁻¹' (Subtype.val '' S)) ∩ E :=
    d2OrbitPoint_preimage_inter_event V hEevent S
  have hleft : (positiveHermitianVolume 2).restrict (F '' E) S =
      c * volume ((Subtype.val '' S) ∩ Φ '' E) := by
    calc
      (positiveHermitianVolume 2).restrict (F '' E) S =
          (hermitianFrobeniusMeasure 2) (Subtype.val '' (S ∩ F '' E)) := by
        rw [Measure.restrict_apply hS, positiveHermitianVolume, hmem.comap_apply]
      _ = c * volume (Subtype.val '' (S ∩ F '' E)) := by
        rw [hermitianFrobeniusMeasure, smul_apply]
        rfl
      _ = c * volume ((Subtype.val '' S) ∩ Φ '' E) := by
        rw [subtype_val_image_inter_d2OrbitPoint V hEevent S]
  have hright : (c • (Measure.map F (d2OrbitSource e)).withDensity G) S =
      c * ∫⁻ q in (Φ ⁻¹' (Subtype.val '' S)) ∩ E,
        ENNReal.ofReal |(spectralRaySelfDeriv V q).det| ∂volume := by
    calc
      (c • (Measure.map F (d2OrbitSource e)).withDensity G) S =
          c * (Measure.map F (d2OrbitSource e)).withDensity G S := by
        rw [smul_apply, smul_eq_mul]
      _ = c * ∫⁻ H in S, G H ∂Measure.map F (d2OrbitSource e) := by
        rw [withDensity_apply _ hS]
      _ = c * ∫⁻ q in F ⁻¹' S, G (F q) ∂d2OrbitSource e := by
        rw [setLIntegral_map hS hGmeas hFmeas]
      _ = c * ∫⁻ q in F ⁻¹' S,
          (ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖) * G (F q))
          ∂volume.restrict E := by
        rw [d2OrbitSource]
        change c * (∫⁻ q in F ⁻¹' S, G (F q) ∂(volume.restrict E).withDensity
          (fun q => ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖))) = _
        rw [setLIntegral_withDensity_eq_setLIntegral_mul
          (volume.restrict E) measurable_d2OrbitSinc hGFmeas hFpre]
        simp only [Pi.mul_apply]
      _ = c * ∫⁻ q in (F ⁻¹' S) ∩ E,
          (ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖) * G (F q))
          ∂volume := by
        rw [Measure.restrict_restrict hFpre]
      _ = c * ∫⁻ q in (F ⁻¹' S) ∩ E,
          ENNReal.ofReal |(spectralRaySelfDeriv V q).det| ∂volume := by
        congr 1
        apply setLIntegral_congr_fun (hFpre.inter hEopen.measurableSet)
        intro q hq
        change ENNReal.ofReal (sinc₂ ‖offdiagComplexLinearEquiv (d2OffdiagPart q)‖) *
          G (F q) = ENNReal.ofReal |(spectralRaySelfDeriv V q).det|
        have hdensity : G (F q) = ENNReal.ofReal (W₂ ((rayY q) 0) (rayT q)) :=
          d2OrbitPoint_targetDensity V (hEevent hq.2)
        rw [hdensity]
        exact d2_sinc_mul_W₂_eq_jacobian V (hEevent hq.2)
      _ = c * ∫⁻ q in (Φ ⁻¹' (Subtype.val '' S)) ∩ E,
          ENNReal.ofReal |(spectralRaySelfDeriv V q).det| ∂volume := by rw [hpreimage]
  change (positiveHermitianVolume 2).restrict (F '' E) S =
    (c • (Measure.map F (d2OrbitSource e)).withDensity G) S
  exact hleft.trans ((congrArg (fun x => c * x) hchart).trans hright.symm)

end

end Tensorization.WishartLaw
