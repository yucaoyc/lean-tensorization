module

public import Tensorization.Probability.WishartLaw.Submersion
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder MatrixOrder Topology
open Tensorization Tensorization.HaarGaussian

noncomputable section

abbrev FullRankMatrix (n d : ℕ) :=
  {M : MatrixComplex n d // LinearIndependent ℂ (columnsOfMatrix M)}

abbrev GLCarrier (d : ℕ) :=
  {A : MatrixComplex d d // IsUnit (matrixOfEuclidean A).det}

def glMatrix {d : ℕ} (A : GLCarrier d) : CMatrix d := matrixOfEuclidean A.1

noncomputable def fullRankMatrixVolume (n d : ℕ) : Measure (FullRankMatrix n d) :=
  volume.comap Subtype.val

noncomputable def glVolume (d : ℕ) : Measure (GLCarrier d) :=
  volume.comap Subtype.val

noncomputable def positiveGramOfFullRankMatrix {n d : ℕ} (M : FullRankMatrix n d) :
    PositiveHermitian d :=
  positiveGramOfFullRank ⟨columnsOfMatrix M.1, M.2⟩

noncomputable def gramVolumeMeasure (n d : ℕ) : Measure (PositiveHermitian d) :=
  Measure.map positiveGramOfFullRankMatrix (fullRankMatrixVolume n d)

noncomputable def matrixGaussianMeasure (n d : ℕ) : Measure (MatrixComplex n d) :=
  Measure.map (matrixGlobalLinearIsometry n d).symm (complexGaussian (n * d))

noncomputable def matrixGaussianFullRankMeasure (n d : ℕ) : Measure (FullRankMatrix n d) :=
  (matrixGaussianMeasure n d).comap Subtype.val

noncomputable def matrixGaussianDensity (n d : ℕ) (M : MatrixComplex n d) : ℝ≥0∞ :=
  complexGaussianDensity (n * d) (matrixGlobalLinearIsometry n d M)

noncomputable def gaussianTraceFactor {d : ℕ} (H : PositiveHermitian d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(matrixOfHermitianCoords H.1).trace.re / 2))

noncomputable def wishartDetFactor (n d : ℕ) (H : PositiveHermitian d) : ℝ≥0∞ :=
  ENNReal.ofReal ((matrixOfHermitianCoords H.1).det.re ^ (n - d))

theorem measurableSet_fullRankMatrix (n d : ℕ) :
    MeasurableSet {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} :=
  (measurableSet_linearIndependent_columns n d).preimage measurable_columnsOfMatrix

theorem measurableSet_GLCarrier (d : ℕ) :
    MeasurableSet {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} := by
  have hdet : Measurable (fun A : MatrixComplex d d => (matrixOfEuclidean A).det) :=
    (continuous_id.matrix_det).measurable.comp measurable_matrixOfEuclidean
  have hset : {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} =
      (fun A : MatrixComplex d d => (matrixOfEuclidean A).det) ⁻¹' {0}ᶜ := by
    ext A
    simp [isUnit_iff_ne_zero]
  rw [hset]
  exact hdet ((measurableSet_singleton (0 : ℂ)).compl)

theorem fullRankMatrixVolume_sigmaFinite (n d : ℕ) :
    SigmaFinite (fullRankMatrixVolume n d) := by
  apply SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
  have hmap : Measure.map (Subtype.val : FullRankMatrix n d → MatrixComplex n d)
      (fullRankMatrixVolume n d) =
      volume.restrict {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} := by
    exact map_comap_subtype_coe (measurableSet_fullRankMatrix n d) _
  rw [hmap]
  infer_instance

theorem glVolume_sigmaFinite (d : ℕ) : SigmaFinite (glVolume d) := by
  apply SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
  have hmap : Measure.map (Subtype.val : GLCarrier d → MatrixComplex d d)
      (glVolume d) =
      volume.restrict {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} := by
    exact map_comap_subtype_coe (measurableSet_GLCarrier d) _
  rw [hmap]
  infer_instance

private theorem continuous_matrixOfHermitianCoords {d : ℕ} :
    Continuous (matrixOfHermitianCoords (d := d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : i < j <;> by_cases h' : j < i <;>
    simp [matrixOfHermitianCoords, hermitianDiag, hermitianOffRe, hermitianOffIm, h, h'] <;>
    fun_prop

private theorem isOpen_unit_det (d : ℕ) : IsOpen {A : CMatrix d | IsUnit A.det} := by
  rw [show {A : CMatrix d | IsUnit A.det} = {A : CMatrix d | A.det ≠ 0} by
    ext A
    exact isUnit_iff_ne_zero]
  exact (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set ℂ)).preimage continuous_id.matrix_det

private theorem continuous_matrixOfEuclidean {n d : ℕ} :
    Continuous (matrixOfEuclidean (n := n) (d := d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)

theorem isOpen_positiveHermitian (d : ℕ) :
    IsOpen {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hcont : Continuous (fun p : HermitianCoords d × (Fin d → ℂ) =>
      (star p.2 ⬝ᵥ (matrixOfHermitianCoords p.1 *ᵥ p.2)).re) :=
    Complex.continuous_re.comp (continuous_snd.star.dotProduct
      ((continuous_matrixOfHermitianCoords.comp continuous_fst).matrix_mulVec continuous_snd))
  have hcompact : IsCompact {x : Fin d → ℂ | ‖x‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : Fin d → ℂ) 1
  have hEvent : ∀ᶠ q' in 𝓝 q, ∀ x : Fin d → ℂ, ‖x‖ = 1 →
      0 < (star x ⬝ᵥ (matrixOfHermitianCoords q' *ᵥ x)).re := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      simp at hx
    exact (hcont.tendsto (q, x)).eventually (lt_mem_nhds (hq.re_dotProduct_pos hx0))
  filter_upwards [hEvent] with q' hq'
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨matrixOfHermitianCoords_isHermitian _, fun x hx => ?_⟩
  have hunit : 0 < (star (‖x‖⁻¹ • x) ⬝ᵥ
      (matrixOfHermitianCoords q' *ᵥ (‖x‖⁻¹ • x))).re := hq' _ (by
    simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne'])
  have hre : 0 < (star x ⬝ᵥ (matrixOfHermitianCoords q' *ᵥ x)).re := by
    have hmul : (star (‖x‖⁻¹ • x) ⬝ᵥ
        (matrixOfHermitianCoords q' *ᵥ (‖x‖⁻¹ • x))) =
        (‖x‖⁻¹ * ‖x‖⁻¹ : ℝ) • (star x ⬝ᵥ (matrixOfHermitianCoords q' *ᵥ x)) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
        mul_assoc, mul_comm, mul_left_comm]
    rw [hmul] at hunit
    have hc : 0 < (‖x‖⁻¹ * ‖x‖⁻¹ : ℝ) :=
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx)) (inv_pos.mpr (norm_pos_iff.mpr hx))
    have hpos : 0 < (‖x‖⁻¹ * ‖x‖⁻¹ : ℝ) *
        (star x ⬝ᵥ (matrixOfHermitianCoords q' *ᵥ x)).re := by
      simpa using hunit
    exact (mul_pos_iff_of_pos_left hc).mp hpos
  exact RCLike.pos_iff.mpr ⟨hre,
    (matrixOfHermitianCoords_isHermitian q').im_star_dotProduct_mulVec_self x⟩

private theorem positiveHermitianVolume_map_subtype (d : ℕ) :
    Measure.map (Subtype.val : PositiveHermitian d → HermitianCoords d)
      (positiveHermitianVolume d) =
        (hermitianFrobeniusMeasure d).restrict
          {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef} :=
  map_comap_subtype_coe (isOpen_positiveHermitian d).measurableSet _

theorem positiveHermitianVolume_sigmaFinite (d : ℕ) :
    SigmaFinite (positiveHermitianVolume d) := by
  let _ : Measure.IsAddHaarMeasure (hermitianFrobeniusMeasure d) :=
    Measure.IsAddHaarMeasure.smul _
      (by simp) (by simp [hermitianFrobeniusFactor_pos d])
  apply SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
  rw [positiveHermitianVolume_map_subtype]
  infer_instance

private theorem hermitianFrobeniusMeasure_open_pos {d : ℕ} {U : Set (HermitianCoords d)}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < hermitianFrobeniusMeasure d U := by
  rw [hermitianFrobeniusMeasure, smul_apply]
  have hvol : 0 < volume U := hU.measure_pos _ hne
  have hfac : 0 < (ENNReal.ofReal (hermitianFrobeniusFactor d))⁻¹ := by
    simp
  exact ENNReal.mul_pos hfac.ne' hvol.ne'

theorem positiveHermitianVolume_open_pos {d : ℕ} {U : Set (PositiveHermitian d)}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < positiveHermitianVolume d U := by
  have hmap := congrArg (fun μ : Measure (HermitianCoords d) => μ (Subtype.val '' U))
    (positiveHermitianVolume_map_subtype d)
  have hopen : IsOpen (Subtype.val '' U) :=
    (isOpen_positiveHermitian d).isOpenMap_subtype_val _ hU
  rw [Measure.map_apply measurable_subtype_coe hopen.measurableSet] at hmap
  have hpos : 0 < (hermitianFrobeniusMeasure d).restrict
      {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef} (Subtype.val '' U) := by
    rw [Measure.restrict_apply hopen.measurableSet]
    have hsub : Subtype.val '' U ⊆ {q : HermitianCoords d |
        (matrixOfHermitianCoords q).PosDef} := by
      rintro _ ⟨x, hx, rfl⟩
      exact x.2
    rw [Set.inter_eq_left.mpr hsub]
    exact hermitianFrobeniusMeasure_open_pos hopen (hne.image _)
  rw [← hmap] at hpos
  rwa [Set.preimage_image_eq _ Subtype.val_injective] at hpos

theorem glVolume_open_pos {d : ℕ} {U : Set (GLCarrier d)}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < glVolume d U := by
  have hmap : Measure.map (Subtype.val : GLCarrier d → MatrixComplex d d) (glVolume d) =
      volume.restrict {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} :=
    map_comap_subtype_coe (measurableSet_GLCarrier d) _
  have hcarrier : IsOpen {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} :=
    (isOpen_unit_det d).preimage continuous_matrixOfEuclidean
  have hopen : IsOpen (Subtype.val '' U) := hcarrier.isOpenMap_subtype_val _ hU
  have hval := congrArg (fun μ : Measure (MatrixComplex d d) => μ (Subtype.val '' U)) hmap
  have hpos : 0 < volume.restrict {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det}
      (Subtype.val '' U) := by
    rw [Measure.restrict_apply hopen.measurableSet]
    have hsub : Subtype.val '' U ⊆ {A : MatrixComplex d d |
        IsUnit (matrixOfEuclidean A).det} := by
      rintro _ ⟨x, hx, rfl⟩
      exact x.2
    rw [Set.inter_eq_left.mpr hsub]
    exact hopen.measure_pos (μ := volume) (hne.image _)
  rw [← hval] at hpos
  rw [Measure.map_apply measurable_subtype_coe hopen.measurableSet] at hpos
  rwa [Set.preimage_image_eq _ Subtype.val_injective] at hpos

private noncomputable def matrixGlobalRealLinearIsometry (n d : ℕ) :
    MatrixComplex n d ≃ₗᵢ[ℝ] CVector (n * d) :=
  { (matrixGlobalLinearIsometry n d).toLinearEquiv.restrictScalars ℝ with
    norm_map' := (matrixGlobalLinearIsometry n d).norm_map }

theorem matrixGaussianMeasure_eq_withDensity (n d : ℕ) :
    matrixGaussianMeasure n d =
      (volume : Measure (MatrixComplex n d)).withDensity (matrixGaussianDensity n d) := by
  rw [matrixGaussianMeasure, complexGaussian_eq_withDensity]
  unfold matrixGaussianDensity
  simpa using
    map_withDensity_of_measurePreserving
      (matrixGlobalLinearIsometry n d).symm.toHomeomorph.toMeasurableEquiv
      (by
        change MeasurePreserving (matrixGlobalRealLinearIsometry n d).symm volume volume
        exact LinearIsometryEquiv.measurePreserving (matrixGlobalRealLinearIsometry n d).symm)
      _ (measurable_complexGaussianDensity (n * d))

private def fullRankColumns {n d : ℕ} (M : FullRankMatrix n d) :
    GaussianColumnsFullRank n d := ⟨columnsOfMatrix M.1, M.2⟩

private def fullRankMatrixOfColumns {n d : ℕ} (z : GaussianColumnsFullRank n d) :
    FullRankMatrix n d :=
  ⟨euclideanOfMatrix (columnsToMatrix z.1), by
    simpa only [columnsOfMatrix_columnsToMatrix] using z.2⟩

private theorem measurable_fullRankColumns {n d : ℕ} :
    Measurable (fullRankColumns (n := n) (d := d)) :=
  (measurable_columnsOfMatrix.comp measurable_subtype_coe).subtype_mk

private theorem measurable_fullRankMatrixOfColumns {n d : ℕ} :
    Measurable (fullRankMatrixOfColumns (n := n) (d := d)) :=
  ((measurable_euclideanOfMatrix.comp measurable_columnsToMatrix).comp
    measurable_subtype_coe).subtype_mk

private theorem measurable_positiveGramOfFullRankMatrix {n d : ℕ} :
    Measurable (positiveGramOfFullRankMatrix (n := n) (d := d)) :=
  measurable_positiveGramOfFullRank.comp measurable_fullRankColumns

private theorem matrixGaussianMeasure_eq_map_columns (n d : ℕ) :
    Measure.map (fun z : Fin d → CVector n => euclideanOfMatrix (columnsToMatrix z))
      (gaussianColumns n d) = matrixGaussianMeasure n d := by
  rw [matrixGaussianMeasure, ← gaussianColumns_map_columnsToGlobal n d,
    Measure.map_map (matrixGlobalLinearIsometry n d).symm.continuous.measurable
      (measurable_columnsToGlobal n d)]
  congr 1
  funext z
  apply (matrixGlobalLinearIsometry n d).injective
  simp only [Function.comp_apply]
  rw [LinearIsometryEquiv.apply_symm_apply,
    matrixGlobalLinearIsometry_euclideanOfMatrix_columnsToMatrix]

private theorem matrixGaussianFullRankMeasure_map_subtype_coe_eq {n d : ℕ} (hd : d ≤ n) :
    Measure.map (Subtype.val : FullRankMatrix n d → MatrixComplex n d)
      (matrixGaussianFullRankMeasure n d) = matrixGaussianMeasure n d := by
  calc
    Measure.map (Subtype.val : FullRankMatrix n d → MatrixComplex n d)
        (matrixGaussianFullRankMeasure n d) =
        (matrixGaussianMeasure n d).restrict
          {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} :=
      map_comap_subtype_coe (measurableSet_fullRankMatrix n d) _
    _ = matrixGaussianMeasure n d := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [← matrixGaussianMeasure_eq_map_columns]
      apply (ae_map_iff
        (show Measurable (fun z : Fin d → CVector n =>
          euclideanOfMatrix (columnsToMatrix z)) from
            measurable_euclideanOfMatrix.comp measurable_columnsToMatrix).aemeasurable
        (measurableSet_fullRankMatrix n d)).2
      simpa only [columnsOfMatrix_columnsToMatrix] using gaussianColumns_eventually_fullRank hd

private theorem map_fullRankMatrixOfColumns {n d : ℕ} (hd : d ≤ n) :
    Measure.map (fullRankMatrixOfColumns (n := n) (d := d))
      (gaussianColumnsFullRankMeasure n d) = matrixGaussianFullRankMeasure n d := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_fullRankMatrix n d)).map_injective
  rw [Measure.map_map measurable_subtype_coe measurable_fullRankMatrixOfColumns]
  change Measure.map (fun z : GaussianColumnsFullRank n d =>
    euclideanOfMatrix (columnsToMatrix z.1)) (gaussianColumnsFullRankMeasure n d) = _
  calc
    Measure.map (fun z : GaussianColumnsFullRank n d =>
        euclideanOfMatrix (columnsToMatrix z.1)) (gaussianColumnsFullRankMeasure n d) =
        Measure.map (fun z : Fin d → CVector n => euclideanOfMatrix (columnsToMatrix z))
          (Measure.map Subtype.val (gaussianColumnsFullRankMeasure n d)) := by
      symm
      simpa only [Function.comp_def] using
        (Measure.map_map (μ := gaussianColumnsFullRankMeasure n d)
          (show Measurable (fun z : Fin d → CVector n =>
            euclideanOfMatrix (columnsToMatrix z)) from
              measurable_euclideanOfMatrix.comp measurable_columnsToMatrix)
          measurable_subtype_coe)
    _ = Measure.map (fun z : Fin d → CVector n => euclideanOfMatrix (columnsToMatrix z))
        (gaussianColumns n d) := by rw [gaussianColumnsFullRankMeasure_map_subtype_coe_eq hd]
    _ = matrixGaussianMeasure n d := matrixGaussianMeasure_eq_map_columns n d
    _ = Measure.map Subtype.val (matrixGaussianFullRankMeasure n d) :=
      (matrixGaussianFullRankMeasure_map_subtype_coe_eq hd).symm

private theorem wishartMatrixMeasure_eq_map_matrixGaussianFullRank {n d : ℕ} (hd : d ≤ n) :
    wishartMatrixMeasure n d =
      Measure.map positiveGramOfFullRankMatrix (matrixGaussianFullRankMeasure n d) := by
  rw [wishartMatrixMeasure, ← map_fullRankMatrixOfColumns hd,
    Measure.map_map measurable_positiveGramOfFullRankMatrix measurable_fullRankMatrixOfColumns]
  congr 1

private theorem matrixGaussianDensity_fullRank {n d : ℕ} (M : FullRankMatrix n d) :
    matrixGaussianDensity n d M.1 =
      ENNReal.ofReal (complexGaussianNormalizer (n * d)) *
        gaussianTraceFactor (positiveGramOfFullRankMatrix M) := by
  have hnorm : ‖matrixGlobalLinearIsometry n d M.1‖ ^ 2 =
      totalSquaredLength (columnsOfMatrix M.1) := by
    have hM : euclideanOfMatrix (columnsToMatrix (columnsOfMatrix M.1)) = M.1 := by
      rw [columnsToMatrix_columnsOfMatrix, euclideanOfMatrix_matrixOfEuclidean]
    calc
      ‖matrixGlobalLinearIsometry n d M.1‖ ^ 2 =
          ‖matrixGlobalLinearIsometry n d
            (euclideanOfMatrix (columnsToMatrix (columnsOfMatrix M.1)))‖ ^ 2 := by rw [hM]
      _ = ‖columnsToGlobal (columnsOfMatrix M.1)‖ ^ 2 := by
        rw [matrixGlobalLinearIsometry_euclideanOfMatrix_columnsToMatrix]
      _ = totalSquaredLength (columnsOfMatrix M.1) := norm_columnsToGlobal_sq _
  have htrace : (matrixOfHermitianCoords (positiveGramOfFullRankMatrix M).1).trace.re =
      totalSquaredLength (columnsOfMatrix M.1) := by
    rw [show positiveGramOfFullRankMatrix M = positiveGramOfFullRank (fullRankColumns M) from rfl,
      positiveGramOfFullRank_apply, trace_gaussianGram]
    rfl
  rw [matrixGaussianDensity, complexGaussianDensity, complexGaussianDensityReal,
    gaussianTraceFactor, htrace, hnorm]
  exact ENNReal.ofReal_mul (by
    unfold complexGaussianNormalizer
    positivity)

private theorem measurable_gaussianTraceFactor {d : ℕ} :
    Measurable (gaussianTraceFactor (d := d)) := by
  have hmat : Measurable (fun H : PositiveHermitian d => matrixOfHermitianCoords H.1) :=
    measurable_matrixOfHermitianCoords.comp measurable_subtype_coe
  have htrace : Measurable (fun H : PositiveHermitian d =>
      (matrixOfHermitianCoords H.1).trace.re) := by
    apply Complex.measurable_re.comp
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat)
  exact (htrace.neg.div_const 2).exp.ennreal_ofReal

/-- The Gaussian Wishart law is the trace-weighted Gram-volume pushforward. -/
theorem wishartMatrixMeasure_gaussian_factor {n d : ℕ} (hd : d ≤ n) :
    wishartMatrixMeasure n d =
      (ENNReal.ofReal (complexGaussianNormalizer (n * d))) •
        (gramVolumeMeasure n d).withDensity gaussianTraceFactor := by
  ext s hs
  have hgram : Measurable (positiveGramOfFullRankMatrix (n := n) (d := d)) :=
    measurable_positiveGramOfFullRankMatrix
  have hmem : MeasurableEmbedding (Subtype.val : FullRankMatrix n d → MatrixComplex n d) :=
    MeasurableEmbedding.subtype_coe (measurableSet_fullRankMatrix n d)
  rw [wishartMatrixMeasure_eq_map_matrixGaussianFullRank hd, Measure.map_apply hgram hs]
  rw [matrixGaussianFullRankMeasure, hmem.comap_apply]
  rw [matrixGaussianMeasure_eq_withDensity, withDensity_apply _
    (hmem.measurableSet_image' (hgram hs))]
  rw [smul_apply, withDensity_apply _ hs, gramVolumeMeasure,
    setLIntegral_map hs measurable_gaussianTraceFactor hgram]
  have hsub :
      (∫⁻ M in positiveGramOfFullRankMatrix ⁻¹' s, matrixGaussianDensity n d M.1
        ∂((volume : Measure (MatrixComplex n d)).comap Subtype.val)) =
        ∫⁻ M in Subtype.val '' positiveGramOfFullRankMatrix ⁻¹' s,
          matrixGaussianDensity n d M ∂(volume : Measure (MatrixComplex n d)) :=
    setLIntegral_subtype (measurableSet_fullRankMatrix n d)
      (positiveGramOfFullRankMatrix ⁻¹' s) (matrixGaussianDensity n d)
  rw [← hsub]
  change (∫⁻ M in positiveGramOfFullRankMatrix ⁻¹' s, matrixGaussianDensity n d M.1
      ∂volume.comap Subtype.val) = _
  simp_rw [matrixGaussianDensity_fullRank]
  rw [lintegral_const_mul _ (show Measurable (fun M : FullRankMatrix n d =>
    gaussianTraceFactor (positiveGramOfFullRankMatrix M)) from
      measurable_gaussianTraceFactor.comp hgram)]
  rfl

private theorem coe_positiveGramOfFullRankMatrix {n d : ℕ} (M : FullRankMatrix n d) :
    (positiveGramOfFullRankMatrix M).1 = gaussianGramMatrix M.1 := by
  change hermitianCoordsOfMatrix (gaussianGram (columnsOfMatrix M.1)) =
    hermitianCoordsOfMatrix ((matrixOfEuclidean M.1)ᴴ * matrixOfEuclidean M.1)
  rw [gaussianGram_eq_conjTranspose_mul, columnsToMatrix_columnsOfMatrix]

/-- Gram volume is dominated by the reference volume on positive Hermitian coordinates. -/
theorem gramVolumeMeasure_absolutelyContinuous (n d : ℕ) :
    gramVolumeMeasure n d ≪ positiveHermitianVolume d := by
  refine Measure.AbsolutelyContinuous.mk fun t ht hzero => ?_
  have hmem : MeasurableEmbedding (Subtype.val : PositiveHermitian d → HermitianCoords d) :=
    MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian d).measurableSet
  have hT0 : hermitianFrobeniusMeasure d (Subtype.val '' t) = 0 := by
    rw [positiveHermitianVolume, hmem.comap_apply] at hzero
    exact hzero
  have hvolT : volume (Subtype.val '' t) = 0 := by
    rw [hermitianFrobeniusMeasure, smul_apply] at hT0
    exact (mul_eq_zero.mp hT0).resolve_left (by simp)
  have hcolumns : Continuous (columnsOfMatrix (n := n) (d := d)) := by
    apply continuous_pi
    intro j
    exact (columnMap j).continuous
  have hopen : IsOpen {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} :=
    isOpen_setOfPred_linearIndependent.preimage hcolumns
  have hsurj : ∀ M ∈ {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)},
      Function.Surjective (fderiv ℝ (gaussianGramMatrix (n := n) (d := d)) M) := by
    intro M hM
    rw [(hasFDerivAt_gaussianGramMatrix M).fderiv]
    exact gramDeriv_surjective_of_fullRank M hM
  have hpre0 : volume ({M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} ∩
      gaussianGramMatrix ⁻¹' (Subtype.val '' t)) = 0 :=
    volume_preimage_null_of_contDiffOn_surjective _ hopen
      contDiff_gaussianGramMatrix.contDiffOn hsurj hvolT
  rw [gramVolumeMeasure, Measure.map_apply measurable_positiveGramOfFullRankMatrix ht,
    fullRankMatrixVolume]
  have hcomp := (MeasurableEmbedding.subtype_coe (measurableSet_fullRankMatrix n d)).comap_apply
    (volume : Measure (MatrixComplex n d)) (positiveGramOfFullRankMatrix ⁻¹' t)
  refine hcomp.trans ?_
  have himage : Subtype.val '' (positiveGramOfFullRankMatrix ⁻¹' t) =
      {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} ∩
        gaussianGramMatrix ⁻¹' (Subtype.val '' t) := by
    ext M
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X.2, ⟨positiveGramOfFullRankMatrix X, hX,
        coe_positiveGramOfFullRankMatrix X⟩⟩
    · rintro ⟨hM, H, hHt, hH⟩
      let X : FullRankMatrix n d := ⟨M, hM⟩
      refine ⟨X, ?_, rfl⟩
      have hXH : positiveGramOfFullRankMatrix X = H := by
        apply Subtype.ext
        exact (coe_positiveGramOfFullRankMatrix X).trans hH.symm
      change positiveGramOfFullRankMatrix X ∈ t
      rwa [hXH]
  exact (congrArg (fun u : Set (MatrixComplex n d) => volume u) himage).trans hpre0

/-- The Radon–Nikodym representation of Gram volume. -/
theorem gramVolumeMeasure_withDensity_rnDeriv (n d : ℕ) :
    gramVolumeMeasure n d = (positiveHermitianVolume d).withDensity
      ((gramVolumeMeasure n d).rnDeriv (positiveHermitianVolume d)) := by
  let _ := fullRankMatrixVolume_sigmaFinite n d
  let _ : SFinite (gramVolumeMeasure n d) := by
    unfold gramVolumeMeasure
    infer_instance
  let _ := positiveHermitianVolume_sigmaFinite d
  exact (Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mp
    (gramVolumeMeasure_absolutelyContinuous n d)).symm

/-- Right congruence by an invertible complex matrix. -/
noncomputable def positiveCongr {d : ℕ} (A : GLCarrier d) :
    PositiveHermitian d → PositiveHermitian d :=
  fun H => ⟨hermitianCoordsOfMatrix
    (star (glMatrix A) * matrixOfHermitianCoords H.1 * glMatrix A), by
      have hA : IsUnit (glMatrix A) := (glMatrix A).isUnit_iff_isUnit_det.mpr A.2
      have hC : (star (glMatrix A) * matrixOfHermitianCoords H.1 * glMatrix A).PosDef :=
        (Matrix.IsUnit.posDef_star_left_conjugate_iff hA).mpr H.2
      rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ hC.1]
      exact hC⟩

private theorem matrixOfHermitianCoords_positiveCongr {d : ℕ}
    (A : GLCarrier d) (H : PositiveHermitian d) :
    matrixOfHermitianCoords (positiveCongr A H).1 =
      star (glMatrix A) * matrixOfHermitianCoords H.1 * glMatrix A := by
  have hA : IsUnit (glMatrix A) := (glMatrix A).isUnit_iff_isUnit_det.mpr A.2
  have hC : (star (glMatrix A) * matrixOfHermitianCoords H.1 * glMatrix A).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hA).mpr H.2
  exact matrixOfHermitianCoords_hermitianCoordsOfMatrix _ hC.1

private theorem continuous_hermitianCoordsOfMatrix {d : ℕ} :
    Continuous (hermitianCoordsOfMatrix (d := d)) := by
  unfold hermitianCoordsOfMatrix
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro q
  rcases q with i | ⟨ij, b⟩
  · exact Complex.continuous_re.comp
      ((continuous_apply i).comp ((continuous_apply i).comp continuous_id))
  · by_cases hb : b = 0
    · subst b
      exact Complex.continuous_re.comp
        ((continuous_apply ij.1.2).comp ((continuous_apply ij.1.1).comp continuous_id))
    · simp only [hb, ↓reduceIte]
      exact Complex.continuous_im.comp
        ((continuous_apply ij.1.2).comp ((continuous_apply ij.1.1).comp continuous_id))

/-- Joint continuity of the right-congruence action. -/
theorem continuous_positiveCongr_uncurried {d : ℕ} :
    Continuous (fun p : GLCarrier d × PositiveHermitian d => positiveCongr p.1 p.2) := by
  have hA : Continuous (fun p : GLCarrier d × PositiveHermitian d => glMatrix p.1) :=
    continuous_matrixOfEuclidean.comp (continuous_subtype_val.comp continuous_fst)
  have hH : Continuous (fun p : GLCarrier d × PositiveHermitian d =>
      matrixOfHermitianCoords p.2.1) :=
    continuous_matrixOfHermitianCoords.comp (continuous_subtype_val.comp continuous_snd)
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.2
  exact continuous_hermitianCoordsOfMatrix.comp ((hA.star.matrix_mul hH).matrix_mul hA)

def glInv {d : ℕ} (A : GLCarrier d) : GLCarrier d :=
  ⟨euclideanOfMatrix (glMatrix A)⁻¹, by
    rw [matrixOfEuclidean_euclideanOfMatrix]
    exact Matrix.isUnit_nonsing_inv_det _ A.2⟩

private theorem glMatrix_glInv {d : ℕ} (A : GLCarrier d) :
    glMatrix (glInv A) = (glMatrix A)⁻¹ :=
  matrixOfEuclidean_euclideanOfMatrix _

private theorem hermitianCoords_ext {d : ℕ} {q r : HermitianCoords d}
    (h : matrixOfHermitianCoords q = matrixOfHermitianCoords r) : q = r := by
  rw [← hermitianCoordsOfMatrix_matrixOfHermitianCoords q,
    ← hermitianCoordsOfMatrix_matrixOfHermitianCoords r, h]

theorem positiveCongr_glInv_left {d : ℕ} (A : GLCarrier d)
    (H : PositiveHermitian d) : positiveCongr (glInv A) (positiveCongr A H) = H := by
  apply Subtype.ext
  apply hermitianCoords_ext
  rw [matrixOfHermitianCoords_positiveCongr, matrixOfHermitianCoords_positiveCongr]
  simp only [glMatrix_glInv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv]
  have hA : IsUnit (glMatrix A).det := A.2
  have hAstar : IsUnit (glMatrix A)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact A.2.star
  calc
    (glMatrix A)ᴴ⁻¹ * ((glMatrix A)ᴴ * matrixOfHermitianCoords H.1 * glMatrix A) *
        (glMatrix A)⁻¹ =
        ((glMatrix A)ᴴ⁻¹ * (glMatrix A)ᴴ) * matrixOfHermitianCoords H.1 *
          (glMatrix A * (glMatrix A)⁻¹) := by noncomm_ring
    _ = matrixOfHermitianCoords H.1 := by
      rw [Matrix.nonsing_inv_mul _ hAstar, Matrix.mul_nonsing_inv _ hA,
        Matrix.one_mul, Matrix.mul_one]

theorem positiveCongr_glInv_right {d : ℕ} (A : GLCarrier d)
    (H : PositiveHermitian d) : positiveCongr A (positiveCongr (glInv A) H) = H := by
  apply Subtype.ext
  apply hermitianCoords_ext
  rw [matrixOfHermitianCoords_positiveCongr, matrixOfHermitianCoords_positiveCongr]
  simp only [glMatrix_glInv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv]
  have hA : IsUnit (glMatrix A).det := A.2
  have hAstar : IsUnit (glMatrix A)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact A.2.star
  calc
    (glMatrix A)ᴴ * ((glMatrix A)ᴴ⁻¹ * matrixOfHermitianCoords H.1 * (glMatrix A)⁻¹) *
        glMatrix A =
        ((glMatrix A)ᴴ * (glMatrix A)ᴴ⁻¹) * matrixOfHermitianCoords H.1 *
          ((glMatrix A)⁻¹ * glMatrix A) := by noncomm_ring
    _ = matrixOfHermitianCoords H.1 := by
      rw [Matrix.mul_nonsing_inv _ hAstar, Matrix.nonsing_inv_mul _ hA,
        Matrix.one_mul, Matrix.mul_one]

/-- Right congruence as a measurable self-equivalence of the positive cone. -/
noncomputable def positiveCongrMeasurableEquiv {d : ℕ} (A : GLCarrier d) :
    PositiveHermitian d ≃ᵐ PositiveHermitian d where
  toFun := positiveCongr A
  invFun := positiveCongr (glInv A)
  left_inv := positiveCongr_glInv_left A
  right_inv := positiveCongr_glInv_right A
  measurable_toFun := (continuous_positiveCongr_uncurried.comp
    (continuous_const.prodMk continuous_id)).measurable
  measurable_invFun := (continuous_positiveCongr_uncurried.comp
    (continuous_const.prodMk continuous_id)).measurable

private theorem matrixRightMul_apply' {n d : ℕ} (A : CMatrix d) (M : MatrixComplex n d) :
    matrixRightMul (n := n) A M = euclideanOfMatrix (matrixOfEuclidean M * A) :=
  matrixRightMulLinearMap_apply A M

private noncomputable def matrixRightMulMeasurableEquiv {n d : ℕ} (A : GLCarrier d) :
    MatrixComplex n d ≃ᵐ MatrixComplex n d where
  toFun := matrixRightMul (glMatrix A)
  invFun := matrixRightMul (glMatrix (glInv A))
  left_inv M := by
    have hA : IsUnit (glMatrix A).det := A.2
    rw [matrixRightMul_apply', matrixRightMul_apply', glMatrix_glInv,
      matrixOfEuclidean_euclideanOfMatrix]
    exact (congrArg euclideanOfMatrix
      (Matrix.mul_nonsing_inv_cancel_right (glMatrix A) (matrixOfEuclidean M) hA)).trans
        (euclideanOfMatrix_matrixOfEuclidean M)
  right_inv M := by
    have hA : IsUnit (glMatrix A).det := A.2
    rw [matrixRightMul_apply', matrixRightMul_apply', glMatrix_glInv,
      matrixOfEuclidean_euclideanOfMatrix]
    exact (congrArg euclideanOfMatrix
      (Matrix.nonsing_inv_mul_cancel_right (glMatrix A) (matrixOfEuclidean M) hA)).trans
        (euclideanOfMatrix_matrixOfEuclidean M)
  measurable_toFun := (matrixRightMul (glMatrix A)).continuous.measurable
  measurable_invFun := (matrixRightMul (glMatrix (glInv A))).continuous.measurable

private theorem gaussianGram_rightMul {n d : ℕ} (A : GLCarrier d)
    (M : MatrixComplex n d) :
    gaussianGram (columnsOfMatrix (matrixRightMul (glMatrix A) M)) =
      star (glMatrix A) * gaussianGram (columnsOfMatrix M) * glMatrix A := by
  rw [gaussianGram_eq_conjTranspose_mul, columnsToMatrix_columnsOfMatrix,
    matrixRightMul_apply', matrixOfEuclidean_euclideanOfMatrix,
    gaussianGram_eq_conjTranspose_mul, columnsToMatrix_columnsOfMatrix]
  simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

private def fullRankRightMul {n d : ℕ} (A : GLCarrier d) :
    FullRankMatrix n d → FullRankMatrix n d := fun M =>
  ⟨matrixRightMul (glMatrix A) M.1, Matrix.posDef_gram_iff_linearIndependent.mp (by
    change (gaussianGram (columnsOfMatrix (matrixRightMul (glMatrix A) M.1))).PosDef
    rw [gaussianGram_rightMul]
    have hA : IsUnit (glMatrix A) := (glMatrix A).isUnit_iff_isUnit_det.mpr A.2
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hA).mpr
      (Matrix.posDef_gram_of_linearIndependent M.2))⟩

private theorem measurable_fullRankRightMul {n d : ℕ} (A : GLCarrier d) :
    Measurable (fullRankRightMul (n := n) A) :=
  ((matrixRightMul (glMatrix A)).continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem positiveGram_fullRankRightMul {n d : ℕ} (A : GLCarrier d)
    (M : FullRankMatrix n d) :
    positiveGramOfFullRankMatrix (fullRankRightMul A M) =
      positiveCongr A (positiveGramOfFullRankMatrix M) := by
  apply Subtype.ext
  apply hermitianCoords_ext
  rw [show positiveGramOfFullRankMatrix (fullRankRightMul A M) =
      positiveGramOfFullRank (fullRankColumns (fullRankRightMul A M)) from rfl,
    positiveGramOfFullRank_apply, matrixOfHermitianCoords_positiveCongr,
    show positiveGramOfFullRankMatrix M = positiveGramOfFullRank (fullRankColumns M) from rfl,
    positiveGramOfFullRank_apply]
  exact gaussianGram_rightMul A M.1

private theorem map_fullRankMatrixVolume_rightMul {n d : ℕ} (A : GLCarrier d) :
    Measure.map (fullRankRightMul (n := n) A) (fullRankMatrixVolume n d) =
      (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * n)))⁻¹ • fullRankMatrixVolume n d := by
  let e := matrixRightMulMeasurableEquiv (n := n) A
  have hcarrier : (matrixRightMul (n := n) (glMatrix A)) ''
      {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} =
      {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨M, hM, rfl⟩
      exact (fullRankRightMul A ⟨M, hM⟩).2
    · intro M hM
      refine ⟨matrixRightMul (n := n) (glMatrix (glInv A)) M,
        (fullRankRightMul (glInv A) ⟨M, hM⟩).2, ?_⟩
      exact (matrixRightMulMeasurableEquiv (n := n) A).right_inv M
  have hpre : (matrixRightMul (n := n) (glMatrix A)) ⁻¹'
      ((matrixRightMul (n := n) (glMatrix A)) ''
        {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)}) =
      {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} :=
    e.injective.preimage_image _
  apply (MeasurableEmbedding.subtype_coe (measurableSet_fullRankMatrix n d)).map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_fullRankRightMul A)]
  have hcomp : (Subtype.val : FullRankMatrix n d → MatrixComplex n d) ∘ fullRankRightMul A =
      (matrixRightMul (n := n) (glMatrix A)) ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map (matrixRightMul (n := n) (glMatrix A)).continuous.measurable
    measurable_subtype_coe]
  unfold fullRankMatrixVolume
  have hmap : Measure.map (Subtype.val : FullRankMatrix n d → MatrixComplex n d)
      ((volume : Measure (MatrixComplex n d)).comap Subtype.val) =
      volume.restrict {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} :=
    map_comap_subtype_coe (measurableSet_fullRankMatrix n d) _
  rw [hmap, Measure.map_smul _ measurable_subtype_coe.aemeasurable]
  refine Eq.trans ?_
    (congrArg (fun μ : Measure (MatrixComplex n d) =>
      (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * n)))⁻¹ • μ) hmap.symm)
  calc
    Measure.map (matrixRightMul (n := n) (glMatrix A))
        (volume.restrict {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)}) =
        (Measure.map (matrixRightMul (n := n) (glMatrix A)) volume).restrict
          ((matrixRightMul (n := n) (glMatrix A)) ''
            {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)}) := by
      exact (congrArg (fun s : Set (MatrixComplex n d) =>
        Measure.map (matrixRightMul (n := n) (glMatrix A)) (volume.restrict s)) hpre.symm).trans
          (e.restrict_map volume ((matrixRightMul (n := n) (glMatrix A)) ''
            {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)})).symm
    _ = ((ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * n)))⁻¹ • volume).restrict
        {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} := by
      have hA : IsUnit (glMatrix A).det := A.2
      rw [hcarrier, map_matrixRightMul_volume (n := n) (glMatrix A) hA]
    _ = (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * n)))⁻¹ •
        volume.restrict {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} := by
      rw [Measure.restrict_smul]

/-- Gram volume transforms by the real Jacobian of right matrix multiplication. -/
theorem map_gramVolumeMeasure_positiveCongr {n d : ℕ} (_hd : d ≤ n) (A : GLCarrier d) :
    Measure.map (positiveCongr A) (gramVolumeMeasure n d) =
      (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * n)))⁻¹ • gramVolumeMeasure n d := by
  rw [gramVolumeMeasure, Measure.map_map (show Measurable (positiveCongr A) from
    (positiveCongrMeasurableEquiv A).measurable) measurable_positiveGramOfFullRankMatrix]
  have hcomp : positiveCongr A ∘ positiveGramOfFullRankMatrix (n := n) (d := d) =
      positiveGramOfFullRankMatrix (n := n) (d := d) ∘ fullRankRightMul (n := n) A := by
    funext M
    exact (positiveGram_fullRankRightMul A M).symm
  rw [hcomp, ← Measure.map_map measurable_positiveGramOfFullRankMatrix
    (measurable_fullRankRightMul A), map_fullRankMatrixVolume_rightMul,
    Measure.map_smul _ measurable_positiveGramOfFullRankMatrix.aemeasurable]

private theorem hermitianCongrMatrix_apply' {d : ℕ} (A : CMatrix d)
    (q : HermitianCoords d) :
    hermitianCongrMatrix A q =
      hermitianCoordsOfMatrix (star A * matrixOfHermitianCoords q * A) := rfl

private theorem matrixOfHermitianCoords_hermitianCongrMatrix {d : ℕ} (A : CMatrix d)
    (q : HermitianCoords d) :
    matrixOfHermitianCoords (hermitianCongrMatrix A q) =
      star A * matrixOfHermitianCoords q * A := by
  rw [hermitianCongrMatrix_apply']
  apply matrixOfHermitianCoords_hermitianCoordsOfMatrix
  have hH := matrixOfHermitianCoords_isHermitian q
  simp [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    hH.eq, Matrix.mul_assoc]

private noncomputable def hermitianCongrMatrixMeasurableEquiv {d : ℕ} (A : GLCarrier d) :
    HermitianCoords d ≃ᵐ HermitianCoords d where
  toFun := hermitianCongrMatrix (glMatrix A)
  invFun := hermitianCongrMatrix (glMatrix (glInv A))
  left_inv q := by
    apply hermitianCoords_ext
    rw [matrixOfHermitianCoords_hermitianCongrMatrix,
      matrixOfHermitianCoords_hermitianCongrMatrix]
    simp only [glMatrix_glInv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv]
    have hA : IsUnit (glMatrix A).det := A.2
    have hAstar : IsUnit (glMatrix A)ᴴ.det := by
      rw [Matrix.det_conjTranspose]
      exact A.2.star
    calc
      (glMatrix A)ᴴ⁻¹ * ((glMatrix A)ᴴ * matrixOfHermitianCoords q * glMatrix A) *
          (glMatrix A)⁻¹ =
          ((glMatrix A)ᴴ⁻¹ * (glMatrix A)ᴴ) * matrixOfHermitianCoords q *
            (glMatrix A * (glMatrix A)⁻¹) := by noncomm_ring
      _ = matrixOfHermitianCoords q := by
        rw [Matrix.nonsing_inv_mul _ hAstar, Matrix.mul_nonsing_inv _ hA,
          Matrix.one_mul, Matrix.mul_one]
  right_inv q := by
    apply hermitianCoords_ext
    rw [matrixOfHermitianCoords_hermitianCongrMatrix,
      matrixOfHermitianCoords_hermitianCongrMatrix]
    simp only [glMatrix_glInv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv]
    have hA : IsUnit (glMatrix A).det := A.2
    have hAstar : IsUnit (glMatrix A)ᴴ.det := by
      rw [Matrix.det_conjTranspose]
      exact A.2.star
    calc
      (glMatrix A)ᴴ * ((glMatrix A)ᴴ⁻¹ * matrixOfHermitianCoords q * (glMatrix A)⁻¹) *
          glMatrix A =
          ((glMatrix A)ᴴ * (glMatrix A)ᴴ⁻¹) * matrixOfHermitianCoords q *
            ((glMatrix A)⁻¹ * glMatrix A) := by noncomm_ring
      _ = matrixOfHermitianCoords q := by
        rw [Matrix.mul_nonsing_inv _ hAstar, Matrix.nonsing_inv_mul _ hA,
          Matrix.one_mul, Matrix.mul_one]
  measurable_toFun := (hermitianCongrMatrix (glMatrix A)).continuous.measurable
  measurable_invFun := (hermitianCongrMatrix (glMatrix (glInv A))).continuous.measurable

private theorem map_hermitianCongrMatrix_frobeniusMeasure {d : ℕ} (A : GLCarrier d) :
    Measure.map (hermitianCongrMatrix (glMatrix A)) (hermitianFrobeniusMeasure d) =
      (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * d)))⁻¹ • hermitianFrobeniusMeasure d := by
  have hA : IsUnit (glMatrix A).det := A.2
  rw [hermitianFrobeniusMeasure, Measure.map_smul _
    (hermitianCongrMatrix (glMatrix A)).continuous.measurable.aemeasurable,
    map_hermitianCongrMatrix_volume (glMatrix A) hA]
  simp only [smul_smul, mul_comm]

/-- The positive-cone reference volume has the expected congruence covariance. -/
theorem map_positiveHermitianVolume_positiveCongr {d : ℕ} (A : GLCarrier d) :
    Measure.map (positiveCongr A) (positiveHermitianVolume d) =
      (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * d)))⁻¹ • positiveHermitianVolume d := by
  let e := hermitianCongrMatrixMeasurableEquiv A
  have hcarrier : (hermitianCongrMatrix (glMatrix A)) ''
      {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef} =
      {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact (positiveCongr A ⟨q, hq⟩).2
    · intro q hq
      refine ⟨hermitianCongrMatrix (glMatrix (glInv A)) q,
        (positiveCongr (glInv A) ⟨q, hq⟩).2, ?_⟩
      exact (hermitianCongrMatrixMeasurableEquiv A).right_inv q
  have hpre : (hermitianCongrMatrix (glMatrix A)) ⁻¹'
      ((hermitianCongrMatrix (glMatrix A)) ''
        {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef}) =
      {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef} :=
    e.injective.preimage_image _
  apply (MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian d).measurableSet).map_injective
  have hmap := Measure.map_map (μ := positiveHermitianVolume d)
    (show Measurable (Subtype.val : PositiveHermitian d → HermitianCoords d) from
      measurable_subtype_coe)
    (show Measurable (positiveCongr A) from (positiveCongrMeasurableEquiv A).measurable)
  refine hmap.trans ?_
  have hcomp : (Subtype.val : PositiveHermitian d → HermitianCoords d) ∘ positiveCongr A =
      (hermitianCongrMatrix (glMatrix A)) ∘ Subtype.val := by
    funext H
    exact (hermitianCongrMatrix_apply' (glMatrix A) H.1).symm
  rw [hcomp, ← Measure.map_map (hermitianCongrMatrix (glMatrix A)).continuous.measurable
    measurable_subtype_coe, positiveHermitianVolume_map_subtype,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable]
  refine Eq.trans ?_
    (congrArg (fun μ : Measure (HermitianCoords d) =>
      (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * d)))⁻¹ • μ)
      (positiveHermitianVolume_map_subtype d).symm)
  calc
    Measure.map (hermitianCongrMatrix (glMatrix A))
        ((hermitianFrobeniusMeasure d).restrict
          {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef}) =
        (Measure.map (hermitianCongrMatrix (glMatrix A)) (hermitianFrobeniusMeasure d)).restrict
          ((hermitianCongrMatrix (glMatrix A)) ''
            {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef}) := by
      exact (congrArg (fun s : Set (HermitianCoords d) =>
        Measure.map (hermitianCongrMatrix (glMatrix A))
          ((hermitianFrobeniusMeasure d).restrict s)) hpre.symm).trans
        (e.restrict_map (hermitianFrobeniusMeasure d)
          ((hermitianCongrMatrix (glMatrix A)) ''
            {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef})).symm
    _ = ((ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * d)))⁻¹ •
        hermitianFrobeniusMeasure d).restrict
          {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef} := by
      rw [hcarrier, map_hermitianCongrMatrix_frobeniusMeasure]
    _ = (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * d)))⁻¹ •
        (hermitianFrobeniusMeasure d).restrict
          {q : HermitianCoords d | (matrixOfHermitianCoords q).PosDef} := by
      rw [Measure.restrict_smul]

/-- The Radon–Nikodym density of Gram volume relative to positive-cone volume. -/
noncomputable def gramVolumeDensityRatio (n d : ℕ) (H : PositiveHermitian d) : ℝ≥0∞ :=
  (gramVolumeMeasure n d).rnDeriv (positiveHermitianVolume d) H

/-- The Gram density divided by its Wishart determinant factor. -/
noncomputable def normalizedGramVolumeDensityRatio (n d : ℕ)
    (H : PositiveHermitian d) : ℝ≥0∞ :=
  gramVolumeDensityRatio n d H * (wishartDetFactor n d H)⁻¹

private theorem map_withDensity_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (μ : Measure α)
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs
      (show Measurable (fun y => f (e.symm y)) from hf.comp e.symm.measurable) e.measurable]
  simp only [e.symm_apply_apply]

/-- The Gram RN density has exponent `2 * (n - d)` under right congruence. -/
theorem rnDeriv_positiveCongr {n d : ℕ} (hd : d ≤ n) (A : GLCarrier d) :
    ∀ᵐ H ∂positiveHermitianVolume d,
      gramVolumeDensityRatio n d (positiveCongr A H) =
        ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) *
          gramVolumeDensityRatio n d H := by
  let _ := positiveHermitianVolume_sigmaFinite d
  let e := positiveCongrMeasurableEquiv A
  let cN := (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * n)))⁻¹
  let cD := (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * d)))⁻¹
  have hr : Measurable (gramVolumeDensityRatio n d) := Measure.measurable_rnDeriv _ _
  have hrcomp : Measurable (fun H => gramVolumeDensityRatio n d (e.symm H)) :=
    hr.comp e.symm.measurable
  have hμ : gramVolumeMeasure n d =
      (positiveHermitianVolume d).withDensity (gramVolumeDensityRatio n d) := by
    unfold gramVolumeDensityRatio
    exact gramVolumeMeasure_withDensity_rnDeriv n d
  have hmapμ : Measure.map e (gramVolumeMeasure n d) = cN • gramVolumeMeasure n d := by
    change Measure.map (positiveCongr A) (gramVolumeMeasure n d) =
      (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * n)))⁻¹ • gramVolumeMeasure n d
    exact map_gramVolumeMeasure_positiveCongr hd A
  have hmapν : Measure.map e (positiveHermitianVolume d) = cD • positiveHermitianVolume d := by
    change Measure.map (positiveCongr A) (positiveHermitianVolume d) =
      (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * d)))⁻¹ • positiveHermitianVolume d
    exact map_positiveHermitianVolume_positiveCongr A
  have htransport := congrArg (fun ξ : Measure (PositiveHermitian d) => Measure.map e ξ) hμ
  rw [map_withDensity_measurableEquiv e _ _ hr, hmapμ, hmapν, hμ,
    withDensity_smul_measure, ← withDensity_smul cN hr,
    ← withDensity_smul cD hrcomp] at htransport
  have hae : (cN • gramVolumeDensityRatio n d) =ᵐ[positiveHermitianVolume d]
      (cD • fun H => gramVolumeDensityRatio n d (e.symm H)) :=
    (withDensity_eq_iff_of_sigmaFinite (hr.aemeasurable.const_smul _)
      (hrcomp.aemeasurable.const_smul _)).mp htransport
  have hscaled : ∀ᵐ H ∂cD • positiveHermitianVolume d,
      (cN • gramVolumeDensityRatio n d) H =
        (cD • fun K => gramVolumeDensityRatio n d (e.symm K)) H :=
    Measure.ae_smul_measure hae cD
  rw [← hmapν] at hscaled
  have hpre := (e.measurableEmbedding.ae_map_iff).1 hscaled
  have hnpos : 0 < ‖(glMatrix A).det‖ := norm_pos_iff.mpr A.2.ne_zero
  have hcN0 : cN ≠ 0 := by simp [cN]
  have hcNtop : cN ≠ ∞ := by
    apply ENNReal.inv_ne_top.mpr
    exact (ENNReal.ofReal_pos.mpr (pow_pos hnpos _)).ne'
  have hpow : ‖(glMatrix A).det‖ ^ (2 * (n - d)) =
      ‖(glMatrix A).det‖ ^ (2 * n) * (‖(glMatrix A).det‖ ^ (2 * d))⁻¹ := by
    rw [Nat.mul_sub_left_distrib]
    exact pow_sub₀ _ hnpos.ne' (Nat.mul_le_mul_left 2 hd)
  have hscalar : cN⁻¹ * cD =
      ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) := by
    calc
      cN⁻¹ * cD = ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * n) *
          (‖(glMatrix A).det‖ ^ (2 * d))⁻¹) := by
        dsimp only [cN, cD]
        rw [inv_inv, ← ENNReal.ofReal_inv_of_pos (pow_pos hnpos _),
          ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) := by rw [← hpow]
  change ∀ᵐ H ∂positiveHermitianVolume d,
    gramVolumeDensityRatio n d (e H) =
      ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) *
        gramVolumeDensityRatio n d H
  filter_upwards [hpre] with H hH
  simp only [Pi.smul_apply, smul_eq_mul, e.symm_apply_apply] at hH
  calc
    gramVolumeDensityRatio n d (e H) =
        cN⁻¹ * (cN * gramVolumeDensityRatio n d (e H)) :=
      (ENNReal.inv_mul_cancel_left hcN0 hcNtop).symm
    _ = cN⁻¹ * (cD * gramVolumeDensityRatio n d H) := by rw [hH]
    _ = (cN⁻¹ * cD) * gramVolumeDensityRatio n d H := by rw [mul_assoc]
    _ = ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) *
        gramVolumeDensityRatio n d H := by rw [hscalar]

private theorem wishartDetFactor_positiveCongr {n d : ℕ} (A : GLCarrier d)
    (H : PositiveHermitian d) :
    wishartDetFactor n d (positiveCongr A H) =
      ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) * wishartDetFactor n d H := by
  have hdetreal : star (matrixOfHermitianCoords H.1).det =
      (matrixOfHermitianCoords H.1).det := by
    rw [← Matrix.det_conjTranspose, H.2.1.eq]
  have hdetof : (matrixOfHermitianCoords H.1).det =
      ((matrixOfHermitianCoords H.1).det.re : ℂ) := by
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im hdetreal
      simp only [RCLike.star_def, Complex.conj_im, Complex.ofReal_im] at hi ⊢
      linarith
  have hprod : (star (glMatrix A).det * (matrixOfHermitianCoords H.1).det *
      (glMatrix A).det).re = ‖(glMatrix A).det‖ ^ 2 *
        (matrixOfHermitianCoords H.1).det.re := by
    calc
      (star (glMatrix A).det * (matrixOfHermitianCoords H.1).det *
          (glMatrix A).det).re =
          ((star (glMatrix A).det * (glMatrix A).det) *
            ((matrixOfHermitianCoords H.1).det.re : ℂ)).re := by
        conv_lhs => rw [hdetof]
        ring_nf
      _ = ‖(glMatrix A).det‖ ^ 2 * (matrixOfHermitianCoords H.1).det.re := by
        simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply,
          mul_zero, sub_zero]
        ring
  unfold wishartDetFactor
  rw [matrixOfHermitianCoords_positiveCongr, Matrix.det_mul, Matrix.det_mul,
    Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hprod,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, ← pow_mul]

/-- The determinant-normalized Gram density is invariant under right congruence. -/
theorem normalizedGramVolumeDensityRatio_invariant {n d : ℕ} (hd : d ≤ n)
    (A : GLCarrier d) :
    ∀ᵐ H ∂positiveHermitianVolume d,
      normalizedGramVolumeDensityRatio n d (positiveCongr A H) =
        normalizedGramVolumeDensityRatio n d H := by
  have hqpos : 0 < ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) :=
    ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr A.2.ne_zero) _)
  have hqtop : ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  filter_upwards [rnDeriv_positiveCongr hd A] with H hH
  unfold normalizedGramVolumeDensityRatio
  rw [hH, wishartDetFactor_positiveCongr,
    ENNReal.mul_inv (Or.inl hqpos.ne') (Or.inl hqtop)]
  calc
    ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) * gramVolumeDensityRatio n d H *
        ((ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))))⁻¹ *
          (wishartDetFactor n d H)⁻¹) =
        (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))) *
          (ENNReal.ofReal (‖(glMatrix A).det‖ ^ (2 * (n - d))))⁻¹) *
            (gramVolumeDensityRatio n d H * (wishartDetFactor n d H)⁻¹) := by ac_rfl
    _ = gramVolumeDensityRatio n d H * (wishartDetFactor n d H)⁻¹ := by
      rw [ENNReal.mul_inv_cancel hqpos.ne' hqtop, one_mul]

/-- The right-congruence action is transitive on positive-definite matrices. -/
theorem positiveCongr_transitive {d : ℕ} (H K : PositiveHermitian d) :
    ∃ A : GLCarrier d, positiveCongr A H = K := by
  let SH := CFC.sqrt (matrixOfHermitianCoords H.1)
  let SK := CFC.sqrt (matrixOfHermitianCoords K.1)
  have hsH : SH.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (matrixOfHermitianCoords H.1))
  have hsK : SK.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (matrixOfHermitianCoords K.1))
  have hHu : IsUnit SH := (CFC.isUnit_sqrt_iff _ H.2.posSemidef.nonneg).mpr H.2.isUnit
  have hKu : IsUnit SK := (CFC.isUnit_sqrt_iff _ K.2.posSemidef.nonneg).mpr K.2.isUnit
  have hSHdet : IsUnit SH.det := SH.isUnit_iff_isUnit_det.mp hHu
  have hprod : IsUnit (SH⁻¹ * SK) := (Matrix.isUnit_nonsing_inv_iff.mpr hHu).mul hKu
  let A : GLCarrier d := ⟨euclideanOfMatrix (SH⁻¹ * SK), by
    rw [matrixOfEuclidean_euclideanOfMatrix]
    exact (SH⁻¹ * SK).isUnit_iff_isUnit_det.mp hprod⟩
  refine ⟨A, ?_⟩
  apply Subtype.ext
  apply hermitianCoords_ext
  rw [matrixOfHermitianCoords_positiveCongr]
  change star (SH⁻¹ * SK) * matrixOfHermitianCoords H.1 * (SH⁻¹ * SK) =
    matrixOfHermitianCoords K.1
  have hinv : SH⁻¹ * SH = 1 := Matrix.nonsing_inv_mul _ hSHdet
  have hmul : SH * SH⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSHdet
  have hsquareH : matrixOfHermitianCoords H.1 = SH * SH := by
    simpa only [pow_two] using
      (CFC.sq_sqrt (matrixOfHermitianCoords H.1) H.2.posSemidef.nonneg).symm
  have hsquareK : SK * SK = matrixOfHermitianCoords K.1 := by
    simpa only [pow_two] using CFC.sq_sqrt (matrixOfHermitianCoords K.1) K.2.posSemidef.nonneg
  calc
    star (SH⁻¹ * SK) * matrixOfHermitianCoords H.1 * (SH⁻¹ * SK) =
        SK * (SH⁻¹ * SH) * (SH * SH⁻¹) * SK := by
      rw [hsquareH]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_nonsing_inv, hsH.1.eq, hsK.1.eq]
      noncomm_ring
    _ = matrixOfHermitianCoords K.1 := by
      simp only [hinv, hmul, Matrix.mul_one]
      exact hsquareK

/-- The ambient matrix orbit of a positive Hermitian matrix under congruence. -/
def congruenceOrbitMatrix {d : ℕ} (H : PositiveHermitian d)
    (A : MatrixComplex d d) : HermitianCoords d :=
  hermitianCoordsOfMatrix
    (star (matrixOfEuclidean A) * matrixOfHermitianCoords H.1 * matrixOfEuclidean A)

private theorem star_mul_mul_apply_inner {d : ℕ} (G : CMatrix d)
    (A B : MatrixComplex d d) (i j : Fin d) :
    (star (matrixOfEuclidean A) * G * matrixOfEuclidean B) i j =
      ⟪columnsOfMatrix A i, WithLp.toLp 2 (G *ᵥ columnsOfMatrix B j)⟫_ℂ := by
  simp [Matrix.mul_apply, Matrix.mulVec, columnsOfMatrix, matrixOfEuclidean,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    RCLike.star_def, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm,
    WithLp.ofLp_toLp]
  exact Finset.sum_comm

private noncomputable def congruenceRightColumnMap {d : ℕ} (G : CMatrix d) (j : Fin d) :
    MatrixComplex d d →L[ℝ] CVector d :=
  LinearMap.toContinuousLinearMap
    (((WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm.toLinearMap.restrictScalars ℝ).comp
      ((G.mulVecLin.restrictScalars ℝ).comp
        (((WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap.restrictScalars ℝ).comp
          (columnLinearMap j))))

/-- The congruence orbit is continuously differentiable. -/
theorem contDiff_congruenceOrbitMatrix {d : ℕ} (H : PositiveHermitian d) :
    ContDiff ℝ 1 (congruenceOrbitMatrix H) := by
  rw [contDiff_piLp]
  intro q
  rcases q with i | ⟨ij, b⟩
  · have h := Complex.reCLM.contDiff.comp
      ((columnMap (n := d) i).contDiff.inner ℂ (n := (1 : WithTop ℕ∞))
        (congruenceRightColumnMap (matrixOfHermitianCoords H.1) i).contDiff)
    simpa [congruenceOrbitMatrix, hermitianCoordsOfMatrix, star_mul_mul_apply_inner,
      Function.comp_def, columnMap, columnLinearMap, congruenceRightColumnMap] using h
  · by_cases hb : b = 0
    · subst b
      have h := Complex.reCLM.contDiff.comp
        ((columnMap (n := d) ij.1.1).contDiff.inner ℂ (n := (1 : WithTop ℕ∞))
          (congruenceRightColumnMap (matrixOfHermitianCoords H.1) ij.1.2).contDiff)
      simpa [congruenceOrbitMatrix, hermitianCoordsOfMatrix, star_mul_mul_apply_inner,
        Function.comp_def, columnMap, columnLinearMap, congruenceRightColumnMap] using h
    · have h := Complex.imCLM.contDiff.comp
        ((columnMap (n := d) ij.1.1).contDiff.inner ℂ (n := (1 : WithTop ℕ∞))
          (congruenceRightColumnMap (matrixOfHermitianCoords H.1) ij.1.2).contDiff)
      simpa [congruenceOrbitMatrix, hermitianCoordsOfMatrix, star_mul_mul_apply_inner, hb,
        Function.comp_def, columnMap, columnLinearMap, congruenceRightColumnMap] using h

private theorem congruenceRightColumnMap_apply {d : ℕ} (G : CMatrix d) (j : Fin d)
    (A : MatrixComplex d d) :
    congruenceRightColumnMap G j A = WithLp.toLp 2 (G *ᵥ columnsOfMatrix A j) := rfl

private def congruenceOrbitDerivLinearMap {d : ℕ} (H : PositiveHermitian d)
    (A : MatrixComplex d d) : MatrixComplex d d →ₗ[ℝ] HermitianCoords d where
  toFun δA := hermitianCoordsOfMatrix
    (star (matrixOfEuclidean δA) * matrixOfHermitianCoords H.1 * matrixOfEuclidean A +
      star (matrixOfEuclidean A) * matrixOfHermitianCoords H.1 * matrixOfEuclidean δA)
  map_add' δA δB := by
    have hadd : matrixOfEuclidean (δA + δB) =
        matrixOfEuclidean δA + matrixOfEuclidean δB := by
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
  map_smul' c δA := by
    have hsmul : matrixOfEuclidean (c • δA) = (c : ℂ) • matrixOfEuclidean δA := by
      funext i j
      rfl
    rw [hsmul]
    apply WithLp.ofLp_injective 2
    funext q
    rcases q with i | ⟨ij, b⟩
    · simp [hermitianCoordsOfMatrix, Complex.real_smul]
      ring
    · by_cases hb : b = 0 <;>
        simp [hermitianCoordsOfMatrix, Complex.real_smul, hb] <;> ring

private noncomputable def congruenceOrbitDerivAt {d : ℕ} (H : PositiveHermitian d)
    (A : MatrixComplex d d) : MatrixComplex d d →L[ℝ] HermitianCoords d :=
  LinearMap.toContinuousLinearMap (congruenceOrbitDerivLinearMap H A)

private theorem congruenceOrbitDerivAt_apply {d : ℕ} (H : PositiveHermitian d)
    (A δA : MatrixComplex d d) :
    congruenceOrbitDerivAt H A δA = hermitianCoordsOfMatrix
      (star (matrixOfEuclidean δA) * matrixOfHermitianCoords H.1 * matrixOfEuclidean A +
        star (matrixOfEuclidean A) * matrixOfHermitianCoords H.1 * matrixOfEuclidean δA) := rfl

private theorem congruenceOrbit_deriv_entry {d : ℕ} (G : CMatrix d)
    (A B : MatrixComplex d d) (i j : Fin d) :
    (star (matrixOfEuclidean B) * G * matrixOfEuclidean A +
      star (matrixOfEuclidean A) * G * matrixOfEuclidean B) i j =
      ⟪columnsOfMatrix B i, WithLp.toLp 2 (G *ᵥ columnsOfMatrix A j)⟫_ℂ +
        ⟪columnsOfMatrix A i, WithLp.toLp 2 (G *ᵥ columnsOfMatrix B j)⟫_ℂ := by
  rw [Matrix.add_apply, star_mul_mul_apply_inner, star_mul_mul_apply_inner]

private theorem hasFDerivAt_congruenceOrbitMatrix {d : ℕ} (H : PositiveHermitian d)
    (A : MatrixComplex d d) :
    HasFDerivAt (congruenceOrbitMatrix H) (congruenceOrbitDerivAt H A) A := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro q
  rcases q with i | ⟨ij, b⟩
  · have h := (columnMap i).hasFDerivAt.inner ℂ
      (congruenceRightColumnMap (matrixOfHermitianCoords H.1) i).hasFDerivAt (x := A)
    have hre := Complex.reCLM.hasFDerivAt.comp A h
    convert hre.hasFDerivWithinAt using 1
    · ext B
      simp [congruenceOrbitMatrix, hermitianCoordsOfMatrix, star_mul_mul_apply_inner,
        congruenceRightColumnMap_apply, columnMap, columnLinearMap]
    · ext δA
      simp [congruenceOrbitDerivAt_apply, hermitianCoordsOfMatrix,
        congruenceRightColumnMap_apply, columnMap, columnLinearMap]
      rw [← Complex.add_re, ← Complex.add_re]
      exact congrArg Complex.re
        ((congruenceOrbit_deriv_entry (matrixOfHermitianCoords H.1) A δA i i).trans (add_comm _ _))
  · by_cases hb : b = 0
    · subst b
      have h := (columnMap ij.1.1).hasFDerivAt.inner ℂ
        (congruenceRightColumnMap (matrixOfHermitianCoords H.1) ij.1.2).hasFDerivAt (x := A)
      have hre := Complex.reCLM.hasFDerivAt.comp A h
      convert hre.hasFDerivWithinAt using 1
      · ext B
        simp [congruenceOrbitMatrix, hermitianCoordsOfMatrix, star_mul_mul_apply_inner,
          congruenceRightColumnMap_apply, columnMap, columnLinearMap]
      · ext δA
        simp [congruenceOrbitDerivAt_apply, hermitianCoordsOfMatrix,
          congruenceRightColumnMap_apply, columnMap, columnLinearMap]
        rw [← Complex.add_re, ← Complex.add_re]
        exact congrArg Complex.re
          ((congruenceOrbit_deriv_entry (matrixOfHermitianCoords H.1) A δA ij.1.1 ij.1.2).trans
            (add_comm _ _))
    · have h := (columnMap ij.1.1).hasFDerivAt.inner ℂ
        (congruenceRightColumnMap (matrixOfHermitianCoords H.1) ij.1.2).hasFDerivAt (x := A)
      have him := Complex.imCLM.hasFDerivAt.comp A h
      convert him.hasFDerivWithinAt using 1
      · ext B
        simp [congruenceOrbitMatrix, hermitianCoordsOfMatrix, star_mul_mul_apply_inner, hb,
          congruenceRightColumnMap_apply, columnMap, columnLinearMap]
      · ext δA
        simp [congruenceOrbitDerivAt_apply, hermitianCoordsOfMatrix, hb,
          congruenceRightColumnMap_apply, columnMap, columnLinearMap]
        rw [← Complex.add_im, ← Complex.add_im]
        exact congrArg Complex.im
          ((congruenceOrbit_deriv_entry (matrixOfHermitianCoords H.1) A δA ij.1.1 ij.1.2).trans
            (add_comm _ _))

/-- The congruence orbit has surjective derivative at every invertible matrix. -/
theorem surjective_fderiv_congruenceOrbitMatrix {d : ℕ}
    (H : PositiveHermitian d) {A : MatrixComplex d d}
    (hA : IsUnit (matrixOfEuclidean A).det) :
    Function.Surjective (fderiv ℝ (congruenceOrbitMatrix H) A) := by
  rw [(hasFDerivAt_congruenceOrbitMatrix H A).fderiv]
  intro q
  let B := matrixOfEuclidean A
  let G := matrixOfHermitianCoords H.1
  let Q := matrixOfHermitianCoords q
  have hG : IsUnit G.det := G.isUnit_iff_isUnit_det.mp H.2.isUnit
  have hB : IsUnit B.det := hA
  have hBstar : IsUnit Bᴴ.det := by
    dsimp [B]
    rw [Matrix.det_conjTranspose]
    exact hA.star
  let X := G⁻¹ * Bᴴ⁻¹ * Q
  let c : ℂ := 2⁻¹
  have hcstar : star c = c := by norm_num [c, RCLike.star_def]
  have hGherm : G.IsHermitian := matrixOfHermitianCoords_isHermitian _
  have hQherm : Q.IsHermitian := matrixOfHermitianCoords_isHermitian _
  have hfirst : star (c • X) * G * B = c • Q := by
    dsimp [X]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hGherm.eq, hQherm.eq,
      Matrix.conjTranspose_conjTranspose, hcstar]
    calc
      c • (Q * (B⁻¹ * G⁻¹)) * G * B = c • (Q * B⁻¹ * (G⁻¹ * G) * B) := by
        noncomm_ring
      _ = c • Q := by
        rw [Matrix.nonsing_inv_mul _ hG]
        simp only [Matrix.mul_one]
        rw [Matrix.nonsing_inv_mul_cancel_right B Q hB]
  have hsecond : star B * G * (c • X) = c • Q := by
    dsimp [X]
    simp only [Matrix.star_eq_conjTranspose]
    calc
      Bᴴ * G * (c • (G⁻¹ * Bᴴ⁻¹ * Q)) = c • (Bᴴ * (G * G⁻¹) * Bᴴ⁻¹ * Q) := by
        noncomm_ring
      _ = c • Q := by
        simp only [Matrix.mul_nonsing_inv _ hG, Matrix.mul_nonsing_inv _ hBstar,
          Matrix.one_mul, Matrix.mul_one]
  refine ⟨euclideanOfMatrix (c • X), ?_⟩
  rw [congruenceOrbitDerivAt_apply, matrixOfEuclidean_euclideanOfMatrix,
    ← hermitianCoordsOfMatrix_matrixOfHermitianCoords q]
  congr 1
  rw [hfirst, hsecond, ← add_smul]
  have hc : c + c = 1 := by norm_num [c]
  rw [hc, one_smul]

/-- A measurable function invariant under the transitive congruence action is a.e. constant. -/
theorem ae_const_of_measurable_invariant_congruence {d : ℕ}
    (φ : PositiveHermitian d → ℝ≥0∞) (hφ : Measurable φ)
    (hinv : ∀ A : GLCarrier d, ∀ᵐ H ∂positiveHermitianVolume d,
      φ (positiveCongr A H) = φ H) :
    ∃ c : ℝ≥0∞, ∀ᵐ H ∂positiveHermitianVolume d, φ H = c := by
  let _ := glVolume_sigmaFinite d
  let _ := positiveHermitianVolume_sigmaFinite d
  let B : Set (GLCarrier d × PositiveHermitian d) :=
    {p | φ (positiveCongr p.1 p.2) ≠ φ p.2}
  have hEq : MeasurableSet {p : GLCarrier d × PositiveHermitian d |
      φ (positiveCongr p.1 p.2) = φ p.2} :=
    measurableSet_eq_fun
      (hφ.comp continuous_positiveCongr_uncurried.measurable) (hφ.comp measurable_snd)
  have hB : MeasurableSet B := by
    change MeasurableSet {p : GLCarrier d × PositiveHermitian d |
      φ (positiveCongr p.1 p.2) ≠ φ p.2}
    exact hEq.compl
  have hsection (A : GLCarrier d) : positiveHermitianVolume d (Prod.mk A ⁻¹' B) = 0 := by
    exact ae_iff.1 (hinv A)
  have hBprod : (glVolume d).prod (positiveHermitianVolume d) B = 0 := by
    rw [Measure.prod_apply hB]
    simp only [hsection, lintegral_zero]
  have hprod_ae : ∀ᵐ p ∂(glVolume d).prod (positiveHermitianVolume d),
      φ (positiveCongr p.1 p.2) = φ p.2 := by
    exact ae_iff.2 hBprod
  have hleft : ∀ᵐ A ∂glVolume d, ∀ᵐ H ∂positiveHermitianVolume d,
      φ (positiveCongr A H) = φ H :=
    (Measure.ae_prod_iff_ae_ae hEq).1 hprod_ae
  have hgood : ∀ᵐ H ∂positiveHermitianVolume d, ∀ᵐ A ∂glVolume d,
      φ (positiveCongr A H) = φ H :=
    (Measure.ae_ae_comm hEq).1 hleft
  let _ : Nonempty (PositiveHermitian d) := ⟨⟨hermitianCoordsOfMatrix 1, by
    rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ Matrix.isHermitian_one]
    exact Matrix.PosDef.one⟩⟩
  let _ : NeZero (positiveHermitianVolume d) := ⟨by
    intro hzero
    have hpos := positiveHermitianVolume_open_pos (d := d) (U := Set.univ)
      isOpen_univ Set.univ_nonempty
    rw [hzero] at hpos
    simp at hpos⟩
  obtain ⟨H0, hH0⟩ := hgood.exists
  let E : Set (PositiveHermitian d) := {K | φ K ≠ φ H0}
  have hE : MeasurableSet E := by
    change MeasurableSet {K : PositiveHermitian d | φ K ≠ φ H0}
    exact (measurableSet_eq_fun hφ measurable_const).compl
  have hEzero : positiveHermitianVolume d E = 0 := by
    by_contra hEne
    have hmem : MeasurableEmbedding (Subtype.val : PositiveHermitian d → HermitianCoords d) :=
      MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian d).measurableSet
    have hEpos : 0 < volume (Subtype.val '' E) := by
      apply pos_iff_ne_zero.mpr
      intro hvzero
      apply hEne
      have hcomp := hmem.comap_apply (hermitianFrobeniusMeasure d) E
      rw [positiveHermitianVolume]
      refine hcomp.trans ?_
      simp [hermitianFrobeniusMeasure, hvzero]
    have hopen : IsOpen {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} :=
      (isOpen_unit_det d).preimage continuous_matrixOfEuclidean
    have hsurj : ∀ A ∈ {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det},
        Function.Surjective (fderiv ℝ (congruenceOrbitMatrix H0) A) := by
      intro A hA
      exact surjective_fderiv_congruenceOrbitMatrix H0 hA
    have hrange : Subtype.val '' E ⊆ congruenceOrbitMatrix H0 ''
        {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} := by
      rintro _ ⟨K, hK, rfl⟩
      obtain ⟨A, hA⟩ := positiveCongr_transitive H0 K
      exact ⟨A.1, A.2, congrArg Subtype.val hA⟩
    have hreflect : 0 < volume ({A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} ∩
        congruenceOrbitMatrix H0 ⁻¹' (Subtype.val '' E)) :=
      volume_preimage_pos_of_contDiffOn_surjective _ hopen
        (contDiff_congruenceOrbitMatrix H0).contDiffOn hsurj
        (hmem.measurableSet_image' hE) hrange hEpos
    let T : Set (GLCarrier d) := {A | φ (positiveCongr A H0) ≠ φ H0}
    have himage : Subtype.val '' T = {A : MatrixComplex d d | IsUnit (matrixOfEuclidean A).det} ∩
        congruenceOrbitMatrix H0 ⁻¹' (Subtype.val '' E) := by
      ext X
      constructor
      · rintro ⟨A, hA, rfl⟩
        exact ⟨A.2, ⟨positiveCongr A H0, hA, rfl⟩⟩
      · rintro ⟨hX, K, hKE, hKX⟩
        let A : GLCarrier d := ⟨X, hX⟩
        have hAK : positiveCongr A H0 = K := by
          apply Subtype.ext
          exact hKX.symm
        refine ⟨A, ?_, rfl⟩
        change φ (positiveCongr A H0) ≠ φ H0
        rwa [hAK]
    have hcomp := (MeasurableEmbedding.subtype_coe (measurableSet_GLCarrier d)).comap_apply
      (volume : Measure (MatrixComplex d d)) T
    have hTpos : 0 < glVolume d T := by
      have hpos : 0 < volume (Subtype.val '' T) := by
        rw [himage]
        exact hreflect
      exact hcomp.symm ▸ hpos
    have hTzero : glVolume d T = 0 := by
      exact ae_iff.1 hH0
    exact (ne_of_gt hTpos) hTzero
  refine ⟨φ H0, ?_⟩
  exact ae_iff.2 hEzero

private theorem measurable_wishartDetFactor {n d : ℕ} :
    Measurable (wishartDetFactor n d) := by
  have hmat : Measurable (fun H : PositiveHermitian d => matrixOfHermitianCoords H.1) :=
    measurable_matrixOfHermitianCoords.comp measurable_subtype_coe
  apply Measurable.ennreal_ofReal
  exact ((Complex.measurable_re.comp (continuous_id.matrix_det.measurable.comp hmat)).pow_const _)

/-- The normalized Gram density ratio is almost everywhere constant. -/
theorem normalizedGramVolumeDensityRatio_ae_const {n d : ℕ} (hd : d ≤ n) :
    ∃ c : ℝ≥0∞, ∀ᵐ H ∂positiveHermitianVolume d,
      normalizedGramVolumeDensityRatio n d H = c := by
  have hmeas : Measurable (normalizedGramVolumeDensityRatio n d) := by
    unfold normalizedGramVolumeDensityRatio
    exact (Measure.measurable_rnDeriv _ _).mul measurable_wishartDetFactor.inv
  exact ae_const_of_measurable_invariant_congruence _ hmeas
    (fun A => normalizedGramVolumeDensityRatio_invariant hd A)

/-- Every positive-definite matrix is the Gram matrix of a full-rank padded square-root factor. -/
theorem gaussianGramMatrix_surjective_toPositiveHermitian {n d : ℕ}
    (hd : d ≤ n) (H : PositiveHermitian d) :
    ∃ M : FullRankMatrix n d, positiveGramOfFullRankMatrix M = H := by
  let SH := CFC.sqrt (matrixOfHermitianCoords H.1)
  have hsH : SH.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (matrixOfHermitianCoords H.1))
  let B : Matrix (Fin n) (Fin d) ℂ := fun i j =>
    if h : i.val < d then SH ⟨i.val, h⟩ j else 0
  have hsquare : SH * SH = matrixOfHermitianCoords H.1 := by
    simpa only [pow_two] using CFC.sq_sqrt (matrixOfHermitianCoords H.1) H.2.posSemidef.nonneg
  have hgram : gaussianGram (columnsOfMatrix (euclideanOfMatrix B)) =
      matrixOfHermitianCoords H.1 := by
    rw [gaussianGram_eq_conjTranspose_mul, columnsToMatrix_columnsOfMatrix,
      matrixOfEuclidean_euclideanOfMatrix]
    funext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    change (∑ k : Fin n, (starRingEnd ℂ) (B k i) * B k j) =
      (matrixOfHermitianCoords H.1) i j
    dsimp only [B]
    calc
      (∑ k : Fin n, (starRingEnd ℂ) (B k i) * B k j) =
          ∑ k : Fin d, (starRingEnd ℂ) (SH k i) * SH k j := by
        classical
        let s : Finset (Fin n) := Finset.univ.filter fun a => a.val < d
        calc
          (∑ k : Fin n, (starRingEnd ℂ) (B k i) * B k j) =
              ∑ k ∈ s, (starRingEnd ℂ) (B k i) * B k j := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro a _ ha
            have hnot : ¬a.val < d := by simpa [s] using ha
            simp [B, hnot]
          _ = ∑ k : Fin d, (starRingEnd ℂ) (SH k i) * SH k j := by
            apply Finset.sum_bij (fun a ha => ⟨a.val, by simpa [s] using ha⟩)
            · intro a ha
              simp
            · intro a₁ ha₁ a₂ ha₂ heq
              apply Fin.ext
              exact congrArg (fun z : Fin d => z.val) heq
            · intro b hb
              let a : Fin n := b.castLE hd
              have ha : a ∈ s := by simp [s, a]
              exact ⟨a, ha, Fin.ext rfl⟩
            · intro a ha
              have ha' : a.val < d := by simpa [s] using ha
              simp [B, ha']
      _ = (SHᴴ * SH) i j := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        apply Finset.sum_congr rfl
        intro k _
        rfl
      _ = (matrixOfHermitianCoords H.1) i j := by rw [hsH.1.eq, hsquare]
  let M : FullRankMatrix n d := ⟨euclideanOfMatrix B,
    Matrix.posDef_gram_iff_linearIndependent.mp (by
      change (gaussianGram (columnsOfMatrix (euclideanOfMatrix B))).PosDef
      rw [hgram]
      exact H.2)⟩
  refine ⟨M, ?_⟩
  apply Subtype.ext
  apply hermitianCoords_ext
  rw [show positiveGramOfFullRankMatrix M = positiveGramOfFullRank (fullRankColumns M) from rfl,
    positiveGramOfFullRank_apply]
  exact hgram

/-- Gram volume is positive on every nonempty open subset of the positive cone. -/
theorem gramVolumeMeasure_pos_of_open {n d : ℕ} (hd : d ≤ n)
    {U : Set (PositiveHermitian d)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < gramVolumeMeasure n d U := by
  have hmem : MeasurableEmbedding (Subtype.val : PositiveHermitian d → HermitianCoords d) :=
    MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian d).measurableSet
  have hTpos : 0 < volume (Subtype.val '' U) := by
    apply pos_iff_ne_zero.mpr
    intro hvzero
    have hp := positiveHermitianVolume_open_pos hU hne
    have hzero : positiveHermitianVolume d U = 0 := by
      have hcomp := hmem.comap_apply (hermitianFrobeniusMeasure d) U
      rw [positiveHermitianVolume]
      refine hcomp.trans ?_
      simp [hermitianFrobeniusMeasure, hvzero]
    exact hp.ne' hzero
  have hcolumns : Continuous (columnsOfMatrix (n := n) (d := d)) := by
    apply continuous_pi
    intro j
    exact (columnMap j).continuous
  have hopen : IsOpen {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} :=
    isOpen_setOfPred_linearIndependent.preimage hcolumns
  have hsurj : ∀ M ∈ {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)},
      Function.Surjective (fderiv ℝ (gaussianGramMatrix (n := n) (d := d)) M) := by
    intro M hM
    rw [(hasFDerivAt_gaussianGramMatrix M).fderiv]
    exact gramDeriv_surjective_of_fullRank M hM
  have hrange : Subtype.val '' U ⊆ gaussianGramMatrix ''
      {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} := by
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨M, hM⟩ := gaussianGramMatrix_surjective_toPositiveHermitian hd K
    exact ⟨M.1, M.2, (coe_positiveGramOfFullRankMatrix M).symm.trans (congrArg Subtype.val hM)⟩
  have hreflect : 0 < volume ({M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} ∩
      gaussianGramMatrix ⁻¹' (Subtype.val '' U)) :=
    volume_preimage_pos_of_contDiffOn_surjective _ hopen
      contDiff_gaussianGramMatrix.contDiffOn hsurj
      (hmem.measurableSet_image' hU.measurableSet) hrange hTpos
  rw [gramVolumeMeasure, Measure.map_apply measurable_positiveGramOfFullRankMatrix hU.measurableSet,
    fullRankMatrixVolume]
  have hcomp := (MeasurableEmbedding.subtype_coe (measurableSet_fullRankMatrix n d)).comap_apply
    (volume : Measure (MatrixComplex n d)) (positiveGramOfFullRankMatrix ⁻¹' U)
  have himage : Subtype.val '' (positiveGramOfFullRankMatrix ⁻¹' U) =
      {M : MatrixComplex n d | LinearIndependent ℂ (columnsOfMatrix M)} ∩
        gaussianGramMatrix ⁻¹' (Subtype.val '' U) := by
    ext M
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X.2, ⟨positiveGramOfFullRankMatrix X, hX, coe_positiveGramOfFullRankMatrix X⟩⟩
    · rintro ⟨hM, H, hH, hHM⟩
      let X : FullRankMatrix n d := ⟨M, hM⟩
      have hXH : positiveGramOfFullRankMatrix X = H := by
        apply Subtype.ext
        exact (coe_positiveGramOfFullRankMatrix X).trans hHM.symm
      refine ⟨X, ?_, rfl⟩
      change positiveGramOfFullRankMatrix X ∈ U
      rwa [hXH]
  have hpos : 0 < volume ((Subtype.val : FullRankMatrix n d → MatrixComplex n d) ''
      (positiveGramOfFullRankMatrix (n := n) (d := d) ⁻¹' U)) := by
    rw [himage]
    exact hreflect
  exact hcomp.symm ▸ hpos

private theorem continuous_hermitian_trace_re {d : ℕ} :
    Continuous (fun q : HermitianCoords d => (matrixOfHermitianCoords q).trace.re) := by
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp
    continuous_matrixOfHermitianCoords)

/-- Gram volume is finite on every bounded open subset of the positive cone. -/
theorem gramVolumeMeasure_lt_top_of_bounded_open {n d : ℕ} (hd : d ≤ n)
    {U : Set (PositiveHermitian d)} (hU : IsOpen U)
    (hbounded : Bornology.IsBounded U) :
    gramVolumeMeasure n d U < ∞ := by
  let _ : Fact (d ≤ n) := ⟨hd⟩
  let μ := gramVolumeMeasure n d
  let cG := ENNReal.ofReal (complexGaussianNormalizer (n * d))
  have hbounded' : Bornology.IsBounded (Subtype.val '' U) :=
    (isometry_subtype_coe (s := {q : HermitianCoords d |
      (matrixOfHermitianCoords q).PosDef})).lipschitzWith.isBounded_image hbounded
  obtain ⟨C, hC⟩ := hbounded'.isCompact_closure.bddAbove_image
    continuous_hermitian_trace_re.continuousOn
  let k := ENNReal.ofReal (Real.exp (-C / 2))
  have htrace (H : PositiveHermitian d) (hH : H ∈ U) :
      (matrixOfHermitianCoords H.1).trace.re ≤ C := by
    exact hC ⟨H.1, subset_closure ⟨H, hH, rfl⟩, rfl⟩
  have hk (H : PositiveHermitian d) (hH : H ∈ U) : k ≤ gaussianTraceFactor H := by
    unfold gaussianTraceFactor k
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    linarith [htrace H hH]
  have hmono : (μ.restrict U).withDensity (fun _ => k) ≤
      (μ.restrict U).withDensity gaussianTraceFactor := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hU.measurableSet] with H hH
    exact hk H hH
  have hweighted : k • μ.restrict U ≤ (μ.withDensity gaussianTraceFactor).restrict U := by
    rw [← withDensity_const k, restrict_withDensity hU.measurableSet]
    exact hmono
  have hGpos : 0 < cG := by
    apply ENNReal.ofReal_pos.mpr
    unfold complexGaussianNormalizer
    positivity
  have hkpos : 0 < k := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hwish : wishartMatrixMeasure n d U ≤ 1 := by
    calc
      wishartMatrixMeasure n d U ≤ wishartMatrixMeasure n d Set.univ :=
        measure_mono (Set.subset_univ U)
      _ = 1 := measure_univ
  have hbound : (cG • (k • μ.restrict U)) U ≤ 1 := by
    calc
      (cG • (k • μ.restrict U)) U ≤
          (cG • (μ.withDensity gaussianTraceFactor).restrict U) U := by gcongr
      _ = wishartMatrixMeasure n d U := by
        rw [wishartMatrixMeasure_gaussian_factor hd]
        simp only [μ, cG]
        simp only [smul_apply, Measure.restrict_apply hU.measurableSet, Set.inter_self]
      _ ≤ 1 := hwish
  have hbound' : cG * k * μ U ≤ 1 := by
    calc
      cG * k * μ U = (cG • (k • μ.restrict U)) U := by
        simp only [smul_apply, Measure.restrict_apply hU.measurableSet, smul_eq_mul, mul_assoc,
          Set.inter_self]
      _ ≤ 1 := hbound
  have hprod : cG * k * μ U < ∞ := hbound'.trans_lt ENNReal.one_lt_top
  have hprod' : cG * k * μ U ≠ ∞ := hprod.ne
  have hscalar : cG * k ≠ 0 := (ENNReal.mul_pos hGpos.ne' hkpos.ne').ne'
  have hμ : μ U < ∞ := ENNReal.lt_top_of_mul_ne_top_right hprod' hscalar
  exact hμ

private theorem positiveHermitianVolume_lt_top_of_bounded {d : ℕ}
    {U : Set (PositiveHermitian d)} (hbounded : Bornology.IsBounded U) :
    positiveHermitianVolume d U < ∞ := by
  let _ : Measure.IsAddHaarMeasure (hermitianFrobeniusMeasure d) :=
    Measure.IsAddHaarMeasure.smul _
      (by simp) (by simp [hermitianFrobeniusFactor_pos d])
  have hbounded' : Bornology.IsBounded (Subtype.val '' U) :=
    (isometry_subtype_coe (s := {q : HermitianCoords d |
      (matrixOfHermitianCoords q).PosDef})).lipschitzWith.isBounded_image hbounded
  have hmem : MeasurableEmbedding (Subtype.val : PositiveHermitian d → HermitianCoords d) :=
    MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian d).measurableSet
  have hcomp := hmem.comap_apply (hermitianFrobeniusMeasure d) U
  calc
    positiveHermitianVolume d U = hermitianFrobeniusMeasure d (Subtype.val '' U) := hcomp
    _ ≤ hermitianFrobeniusMeasure d (closure (Subtype.val '' U)) :=
      measure_mono subset_closure
    _ < ∞ := hbounded'.isCompact_closure.measure_lt_top

private theorem wishartDetFactor_pos {n d : ℕ} (H : PositiveHermitian d) :
    0 < wishartDetFactor n d H := by
  apply ENNReal.ofReal_pos.mpr
  apply pow_pos
  exact (RCLike.pos_iff.mp H.2.det_pos).1

private theorem wishartDetFactor_ne_top {n d : ℕ} (H : PositiveHermitian d) :
    wishartDetFactor n d H ≠ ∞ := ENNReal.ofReal_ne_top

private theorem wishartDetFactor_mul_gaussianTraceFactor {n d : ℕ}
    (H : PositiveHermitian d) :
    wishartDetFactor n d H * gaussianTraceFactor H = wishartMatrixKernel n d H := by
  rw [wishartDetFactor, gaussianTraceFactor, wishartMatrixKernel, wishartMatrixKernelReal]
  exact (ENNReal.ofReal_mul
    (pow_nonneg (RCLike.nonneg_iff.mp H.2.posSemidef.det_nonneg).1 _)).symm

private theorem continuous_hermitian_det_re {d : ℕ} :
    Continuous (fun q : HermitianCoords d => (matrixOfHermitianCoords q).det.re) :=
  Complex.continuous_re.comp (continuous_id.matrix_det.comp continuous_matrixOfHermitianCoords)

/-- The Gram-volume measure is a finite positive scalar multiple of the Wishart reference measure. -/
theorem gramVolumeMeasure_eq_withDensity {n d : ℕ} (hd : d ≤ n) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      gramVolumeMeasure n d =
        c • (positiveHermitianVolume d).withDensity (wishartDetFactor n d) := by
  let ν := positiveHermitianVolume d
  let R := (positiveHermitianVolume d).withDensity (wishartDetFactor n d)
  let q0 : PositiveHermitian d := ⟨hermitianCoordsOfMatrix 1, by
    rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ Matrix.isHermitian_one]
    exact Matrix.PosDef.one⟩
  let U : Set (PositiveHermitian d) := Metric.ball q0 1 ∩
    {H : PositiveHermitian d | (1 / 2 : ℝ) < (matrixOfHermitianCoords H.1).det.re}
  have hUopen : IsOpen U := by
    apply Metric.isOpen_ball.inter
    exact isOpen_lt continuous_const (continuous_hermitian_det_re.comp continuous_subtype_val)
  have hq0det : (matrixOfHermitianCoords q0.1).det = 1 := by
    rw [show matrixOfHermitianCoords q0.1 = 1 from
      matrixOfHermitianCoords_hermitianCoordsOfMatrix _ Matrix.isHermitian_one]
    exact Matrix.det_one
  have hUne : U.Nonempty := by
    refine ⟨q0, Metric.mem_ball_self zero_lt_one, ?_⟩
    change (1 / 2 : ℝ) < (matrixOfHermitianCoords q0.1).det.re
    rw [hq0det]
    norm_num
  have hUbounded : Bornology.IsBounded U := Metric.isBounded_ball.subset (by
    intro H hH
    exact hH.1)
  have hbounded' : Bornology.IsBounded (Subtype.val '' U) :=
    (isometry_subtype_coe (s := {q : HermitianCoords d |
      (matrixOfHermitianCoords q).PosDef})).lipschitzWith.isBounded_image hUbounded
  obtain ⟨D, hD⟩ := hbounded'.isCompact_closure.bddAbove_image
    continuous_hermitian_det_re.continuousOn
  let K := ENNReal.ofReal (max D 0 ^ (n - d))
  have hKtop : K < ∞ := lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  let k0 := ENNReal.ofReal ((1 / 2 : ℝ) ^ (n - d))
  have hk0pos : 0 < k0 := ENNReal.ofReal_pos.mpr (by positivity)
  have hw_lower (H : PositiveHermitian d) (hH : H ∈ U) : k0 ≤ wishartDetFactor n d H := by
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hH.2.le
  have hw_upper (H : PositiveHermitian d) (hH : H ∈ U) : wishartDetFactor n d H ≤ K := by
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (RCLike.nonneg_iff.mp H.2.posSemidef.det_nonneg).1
    exact (hD ⟨H.1, subset_closure ⟨H, hH, rfl⟩, rfl⟩).trans (le_max_left _ _)
  have hνpos : 0 < ν U := positiveHermitianVolume_open_pos hUopen hUne
  have hνtop : ν U < ∞ := positiveHermitianVolume_lt_top_of_bounded hUbounded
  have hRpos : 0 < R U := by
    have hmono : (ν.restrict U).withDensity (fun _ => k0) ≤
        (ν.restrict U).withDensity (wishartDetFactor n d) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with H hH
      exact hw_lower H hH
    have hbound : k0 * ν U ≤ R U := by
      calc
        k0 * ν U = ((ν.restrict U).withDensity (fun _ => k0)) U := by
          rw [withDensity_const k0]
          simp only [smul_apply, Measure.restrict_apply hUopen.measurableSet, smul_eq_mul,
            Set.inter_self]
        _ ≤ ((ν.restrict U).withDensity (wishartDetFactor n d)) U := hmono U
        _ = R U := by
          simp only [R, ν]
          rw [withDensity_apply _ hUopen.measurableSet, withDensity_apply _ hUopen.measurableSet,
            Measure.restrict_restrict hUopen.measurableSet, Set.inter_self]
    exact (ENNReal.mul_pos hk0pos.ne' hνpos.ne').trans_le hbound
  have hRtop : R U < ∞ := by
    have hmono : (ν.restrict U).withDensity (wishartDetFactor n d) ≤
        (ν.restrict U).withDensity (fun _ => K) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with H hH
      exact hw_upper H hH
    have hbound : R U ≤ K * ν U := by
      calc
        R U = ((ν.restrict U).withDensity (wishartDetFactor n d)) U := by
          simp only [R, ν]
          rw [withDensity_apply _ hUopen.measurableSet, withDensity_apply _ hUopen.measurableSet,
            Measure.restrict_restrict hUopen.measurableSet, Set.inter_self]
        _ ≤ ((ν.restrict U).withDensity (fun _ => K)) U := hmono U
        _ = K * ν U := by
          simp only [withDensity_const, smul_apply, Measure.restrict_apply hUopen.measurableSet,
            smul_eq_mul, Set.inter_self]
    apply hbound.trans_lt
    exact ENNReal.mul_lt_top hKtop hνtop
  obtain ⟨c, hc⟩ := normalizedGramVolumeDensityRatio_ae_const (n := n) (d := d) hd
  have hrw : ∀ᵐ H ∂ν, gramVolumeDensityRatio n d H = c * wishartDetFactor n d H := by
    filter_upwards [hc] with H hH
    unfold normalizedGramVolumeDensityRatio at hH
    calc
      gramVolumeDensityRatio n d H =
          (gramVolumeDensityRatio n d H * (wishartDetFactor n d H)⁻¹) *
            wishartDetFactor n d H := by
        rw [ENNReal.inv_mul_cancel_right (wishartDetFactor_pos H).ne'
          (wishartDetFactor_ne_top H)]
      _ = c * wishartDetFactor n d H := by rw [hH]
  have hmain : gramVolumeMeasure n d = c • R := by
    calc
      gramVolumeMeasure n d = ν.withDensity (gramVolumeDensityRatio n d) := by
        unfold gramVolumeDensityRatio ν
        exact gramVolumeMeasure_withDensity_rnDeriv n d
      _ = ν.withDensity (fun H => c * wishartDetFactor n d H) := withDensity_congr_ae hrw
      _ = c • ν.withDensity (wishartDetFactor n d) := by
        rw [show (fun H => c * wishartDetFactor n d H) = c • wishartDetFactor n d from rfl]
        exact withDensity_smul c measurable_wishartDetFactor
      _ = c • R := rfl
  have hGpos : 0 < gramVolumeMeasure n d U := gramVolumeMeasure_pos_of_open hd hUopen hUne
  have hGtop : gramVolumeMeasure n d U < ∞ :=
    gramVolumeMeasure_lt_top_of_bounded_open hd hUopen hUbounded
  have hGU : gramVolumeMeasure n d U = c * R U := by
    rw [hmain]
    simp only [smul_apply, smul_eq_mul]
  have hcpos : 0 < c := by
    apply pos_iff_ne_zero.mpr
    intro hc0
    rw [hc0, zero_mul] at hGU
    exact hGpos.ne' hGU
  have hctop : c < ∞ := by
    apply lt_top_iff_ne_top.mpr
    intro hctop
    rw [hctop, ENNReal.top_mul hRpos.ne'] at hGU
    exact hGtop.ne hGU
  refine ⟨c, hcpos, hctop, ?_⟩
  exact hmain

private theorem wishartMatrixMeasure_eq_gaussian_scalar {n d : ℕ} (hd : d ≤ n) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      wishartMatrixMeasure n d = c • wishartMatrixReferenceMeasure n d := by
  let _ : Fact (d ≤ n) := ⟨hd⟩
  obtain ⟨c, hcpos, hctop, hgram⟩ := gramVolumeMeasure_eq_withDensity hd
  let cG := ENNReal.ofReal (complexGaussianNormalizer (n * d))
  have hGpos : 0 < cG := by
    apply ENNReal.ofReal_pos.mpr
    unfold complexGaussianNormalizer
    positivity
  have hGtop : cG < ∞ := lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  refine ⟨cG * c, ENNReal.mul_pos hGpos.ne' hcpos.ne', ENNReal.mul_lt_top hGtop hctop, ?_⟩
  calc
    wishartMatrixMeasure n d = cG •
        (gramVolumeMeasure n d).withDensity gaussianTraceFactor :=
      wishartMatrixMeasure_gaussian_factor hd
    _ = cG • (c • (positiveHermitianVolume d).withDensity (wishartDetFactor n d)).withDensity
        gaussianTraceFactor := by rw [hgram]
    _ = cG • (c • wishartMatrixReferenceMeasure n d) := by
      simp only [withDensity_smul_measure, ← withDensity_mul _ measurable_wishartDetFactor
        measurable_gaussianTraceFactor, wishartMatrixReferenceMeasure]
      apply congrArg (fun f : PositiveHermitian d → ℝ≥0∞ =>
        cG • c • (positiveHermitianVolume d).withDensity f)
      funext H
      exact wishartDetFactor_mul_gaussianTraceFactor H
    _ = (cG * c) • wishartMatrixReferenceMeasure n d := by rw [smul_smul]

/-- The unnormalized Wishart reference measure has positive total mass. -/
theorem wishartMatrixReferenceMeasure_univ_pos {n d : ℕ} (hd : d ≤ n) :
    0 < wishartMatrixReferenceMeasure n d Set.univ := by
  let _ : Fact (d ≤ n) := ⟨hd⟩
  obtain ⟨c, hcpos, hctop, hmain⟩ := wishartMatrixMeasure_eq_gaussian_scalar hd
  have hmass : c * wishartMatrixReferenceMeasure n d Set.univ = 1 := by
    have hm := congrArg (fun μ : Measure (PositiveHermitian d) => μ Set.univ) hmain
    simp only [smul_apply, smul_eq_mul] at hm
    exact hm.symm.trans measure_univ
  apply pos_iff_ne_zero.mpr
  intro hzero
  rw [hzero, mul_zero] at hmass
  exact zero_ne_one hmass

/-- The unnormalized Wishart reference measure has finite total mass. -/
theorem wishartMatrixReferenceMeasure_univ_lt_top {n d : ℕ} (hd : d ≤ n) :
    wishartMatrixReferenceMeasure n d Set.univ < ∞ := by
  let _ : Fact (d ≤ n) := ⟨hd⟩
  obtain ⟨c, hcpos, hctop, hmain⟩ := wishartMatrixMeasure_eq_gaussian_scalar hd
  have hmass : c * wishartMatrixReferenceMeasure n d Set.univ = 1 := by
    have hm := congrArg (fun μ : Measure (PositiveHermitian d) => μ Set.univ) hmain
    simp only [smul_apply, smul_eq_mul] at hm
    exact hm.symm.trans measure_univ
  apply lt_top_iff_ne_top.mpr
  intro htop
  rw [htop, ENNReal.mul_top hcpos.ne'] at hmass
  exact ENNReal.one_ne_top hmass.symm

/-- The Wishart normalization scalar is positive. -/
theorem wishartMatrixScale_pos {n d : ℕ} (hd : d ≤ n) :
    0 < wishartMatrixScale n d := by
  rw [wishartMatrixScale]
  exact ENNReal.inv_pos.mpr (wishartMatrixReferenceMeasure_univ_lt_top hd).ne

/-- The Wishart normalization scalar is finite. -/
theorem wishartMatrixScale_lt_top {n d : ℕ} (hd : d ≤ n) :
    wishartMatrixScale n d < ∞ := by
  rw [wishartMatrixScale]
  exact lt_top_iff_ne_top.mpr
    (ENNReal.inv_ne_top.mpr (wishartMatrixReferenceMeasure_univ_pos hd).ne')

/-- The Gaussian Wishart measure is the normalized reference measure. -/
theorem wishartMatrixMeasure_eq_normalized {n D : ℕ} (hn : D + 1 ≤ n) :
    wishartMatrixMeasure n (D + 1) =
      wishartMatrixScale n (D + 1) • wishartMatrixReferenceMeasure n (D + 1) := by
  let _ : Fact (D + 1 ≤ n) := ⟨hn⟩
  obtain ⟨c, hcpos, hctop, hmain⟩ := wishartMatrixMeasure_eq_gaussian_scalar hn
  have hmass : c * wishartMatrixReferenceMeasure n (D + 1) Set.univ = 1 := by
    have hm := congrArg (fun μ : Measure (PositiveHermitian (D + 1)) => μ Set.univ) hmain
    simp only [smul_apply, smul_eq_mul] at hm
    exact hm.symm.trans measure_univ
  have hscalar : c = (wishartMatrixReferenceMeasure n (D + 1) Set.univ)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left hmass
  rw [hmain, hscalar]
  rfl

end

end Tensorization.WishartLaw
