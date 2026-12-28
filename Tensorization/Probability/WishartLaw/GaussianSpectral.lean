module

public import Tensorization.Probability.WishartLaw.SpectralAssembly

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius
open Tensorization Tensorization.HaarGaussian

noncomputable section

/-- The geometric weight supplied by the positive-Hermitian orbit law. -/
private def spectralGeometricWeight {D : ℕ} (H : PositiveHermitian (D + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (((matrixOfHermitianCoords H.1).trace.re) ^ D *
    vandermondeSquared (spectrumOfCoords H.1))

/-- The full weighted Wishart density, before normalized-trace transport. -/
private def spectralWeightedKernel (n D : ℕ) (H : PositiveHermitian (D + 1)) : ℝ≥0∞ :=
  spectralGeometricWeight H * wishartMatrixKernel n (D + 1) H

/-- The ordered simplex point read off from Haar angular coordinates. -/
private def angularSimplexPoint {D : ℕ} (p : HaarAngularDomain D) :
    ProbabilitySimplex (D + 1) :=
  simplexOpenPoint (haarSpectrum p).2.1

/-- The weighted Wishart density in Haar angular coordinates. -/
private def angularWeightedKernel (n D : ℕ) (p : HaarAngularDomain D) : ℝ≥0∞ :=
  spectralWeightedKernel n D (haarSpectralPoint p)

/-- The simplex/radial part of the weighted density after the ray-weight identity. -/
private def simplexRadialWeight (n D : ℕ)
    (z : OpenSimplexSpectrum D × Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (wishartRayJacobianDensity n D
    (simplexOpenPoint z.1.2.1) z.2.1)

/-- The finite radial Gamma factor, kept separate from the simplex kernel. -/
private noncomputable def wishartRadialScale (n D : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (((D + 1) * n : ℕ) : ℝ) *
    Real.Gamma (((D + 1) * n : ℕ) : ℝ))

/-- A total simplex-chart map, used only to transport open/closed chart boundaries. -/
private def totalSimplexChartPoint {D : ℕ} (y : Fin D → ℝ) : ProbabilitySimplex (D + 1) :=
  normalizeSquaredLengths (simplexComplete y)

private theorem measurable_trace_re_positiveHermitian (D : ℕ) :
    Measurable (fun H : PositiveHermitian (D + 1) =>
      (matrixOfHermitianCoords H.1).trace.re) := by
  have hmat : Measurable (fun H : PositiveHermitian (D + 1) =>
      matrixOfHermitianCoords H.1) :=
    measurable_matrixOfHermitianCoords.comp measurable_subtype_coe
  apply Complex.measurable_re.comp
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat)

private theorem measurable_spectralGeometricWeight (D : ℕ) :
    Measurable (spectralGeometricWeight (D := D)) := by
  have htrace := measurable_trace_re_positiveHermitian D
  have hpow : Measurable (fun H : PositiveHermitian (D + 1) =>
      ENNReal.ofReal ((matrixOfHermitianCoords H.1).trace.re ^ D)) :=
    (htrace.pow_const D).ennreal_ofReal
  have hdisc : Measurable (fun H : PositiveHermitian (D + 1) =>
      ENNReal.ofReal (vandermondeSquared (spectrumOfCoords H.1))) := by
    simpa only [← hermitianDiscriminantAbsFactor_eq] using
      (measurable_hermitianDiscriminantAbsFactor (d := D + 1))
  have heq : spectralGeometricWeight (D := D) = fun H =>
      ENNReal.ofReal ((matrixOfHermitianCoords H.1).trace.re ^ D) *
        ENNReal.ofReal (vandermondeSquared (spectrumOfCoords H.1)) := by
    funext H
    rw [spectralGeometricWeight, ENNReal.ofReal_mul]
    exact pow_nonneg (positiveTraceReal_pos H).le D
  rw [heq]
  exact hpow.mul hdisc

private theorem measurable_wishartMatrixKernel_gaussianSpectral (n d : ℕ) :
    Measurable (wishartMatrixKernel n d) := by
  apply Measurable.ennreal_ofReal
  apply Measurable.mul
  · apply Measurable.pow_const
    apply Complex.measurable_re.comp
    exact continuous_id.matrix_det.measurable.comp
      (measurable_matrixOfHermitianCoords.comp measurable_subtype_coe)
  · apply Measurable.exp
    apply Measurable.div_const
    apply Measurable.neg
    apply Complex.measurable_re.comp
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp
      (measurable_matrixOfHermitianCoords.comp measurable_subtype_coe))

private theorem measurable_spectralWeightedKernel (n D : ℕ) :
    Measurable (spectralWeightedKernel n D) :=
  (measurable_spectralGeometricWeight D).mul
    (measurable_wishartMatrixKernel_gaussianSpectral n (D + 1))

private theorem measurable_angularSimplexPoint (D : ℕ) :
    Measurable (angularSimplexPoint (D := D)) := by
  apply Measurable.subtype_mk
  exact measurable_simplexComplete.comp
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))

private theorem measurable_angularWeightedKernel (n D : ℕ) :
    Measurable (angularWeightedKernel n D) :=
  (measurable_spectralWeightedKernel n D).comp measurable_haarSpectralPoint

private theorem positiveTraceReal_haarSpectralPoint_gaussianSpectral {D : ℕ}
    (p : HaarAngularDomain D) :
    positiveTraceReal (haarSpectralPoint p) = (haarTrace p).1 := by
  unfold positiveTraceReal
  change (matrixOfHermitianCoords (hermitianCoordsOfMatrix (haarSpectralMatrix p))).trace.re = _
  rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (haarSpectralMatrix_posDef p).1,
    haarSpectralMatrix_trace]
  rfl

private theorem spectrumOfCoords_haarSpectralPoint {D : ℕ} (p : HaarAngularDomain D) :
    spectrumOfCoords (haarSpectralPoint p).1 = fun i =>
      (haarTrace p).1 * simplexComplete (haarSpectrum p).1 i := by
  have hs := haarSpectralPoint_spectrum p
  rw [densitySpectrum_normalizeTrace] at hs
  have hsval := congrArg Subtype.val hs
  change (fun i => positiveTraceInv (haarSpectralPoint p) *
    spectrumOfCoords (haarSpectralPoint p).1 i) =
      simplexComplete (haarSpectrum p).1 at hsval
  have ht := positiveTraceReal_haarSpectralPoint_gaussianSpectral p
  funext i
  have hi := congrFun hsval i
  rw [positiveTraceInv, ht] at hi
  have ht0 : (haarTrace p).1 ≠ 0 := (haarTrace p).2.ne'
  calc
    spectrumOfCoords (haarSpectralPoint p).1 i =
        (haarTrace p).1 * ((haarTrace p).1⁻¹ *
          spectrumOfCoords (haarSpectralPoint p).1 i) := by
            field_simp [ht0]
    _ = (haarTrace p).1 * simplexComplete (haarSpectrum p).1 i := by rw [hi]

private theorem angularWeightedKernel_eq_ray {n D : ℕ} (hn : D + 1 ≤ n)
    (p : HaarAngularDomain D) :
    angularWeightedKernel n D p = ENNReal.ofReal (wishartRayJacobianDensity n D
      (simplexOpenPoint (haarSpectrum p).2.1) ((haarTrace p).1)) := by
  rw [angularWeightedKernel, spectralWeightedKernel, spectralGeometricWeight]
  have ht := positiveTraceReal_haarSpectralPoint_gaussianSpectral p
  change ENNReal.ofReal ((matrixOfHermitianCoords (haarSpectralPoint p).1).trace.re ^ D *
    vandermondeSquared (spectrumOfCoords (haarSpectralPoint p).1)) * _ = _
  change (matrixOfHermitianCoords (haarSpectralPoint p).1).trace.re = (haarTrace p).1 at ht
  rw [ht, spectrumOfCoords_haarSpectralPoint, vandermondeSquared_mul_left_orbit]
  simp only [Nat.add_sub_cancel]
  rw [show (haarTrace p).1 ^ D *
      ((haarTrace p).1 ^ ((D + 1) * D) *
        vandermondeSquared (simplexComplete (haarSpectrum p).1)) =
      (haarTrace p).1 ^ (D + (D + 1) * D) *
        vandermondeSquared (simplexComplete (haarSpectrum p).1) by
    rw [pow_add]
    ring]
  exact wishartRayWeight_mul_kernel hn p

private theorem angularWeightedKernel_eq_simplexRadialWeight {n D : ℕ}
    (hn : D + 1 ≤ n) (p : HaarAngularDomain D) :
    angularWeightedKernel n D p = simplexRadialWeight n D p.2 := by
  exact angularWeightedKernel_eq_ray hn p

private theorem measurable_simplexRadialWeight (n D : ℕ) (hn : D + 1 ≤ n) :
    Measurable (simplexRadialWeight n D) := by
  let e : (OpenSimplexSpectrum D × Set.Ioi (0 : ℝ)) → HaarAngularDomain D :=
    fun z => (1, z)
  have he : Measurable e := measurable_const.prodMk measurable_id
  have h := (measurable_angularWeightedKernel n D).comp he
  have heq : (angularWeightedKernel n D ∘ e) = simplexRadialWeight n D := by
    funext z
    exact angularWeightedKernel_eq_simplexRadialWeight hn (1, z)
  rw [← heq]
  exact h

/-- Weighted form of the normalized Wishart matrix law on Haar angular coordinates. -/
private theorem wishartMatrixMeasure_eq_haarWeighted {n D : ℕ} (hn : D + 1 ≤ n) :
    ∃ a : ℝ≥0∞, 0 < a ∧ a < ∞ ∧
      wishartMatrixMeasure n (D + 1) = a •
        (Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
          (spectralWeightedKernel n D) := by
  obtain ⟨c, hcpos, hctop, hvol⟩ := positiveHermitianVolume_eq_haarAngular_withDensity D
  refine ⟨wishartMatrixScale n (D + 1) * c,
    ENNReal.mul_pos (wishartMatrixScale_pos hn).ne' hcpos.ne',
    ENNReal.mul_lt_top (wishartMatrixScale_lt_top hn) hctop, ?_⟩
  rw [wishartMatrixMeasure_eq_normalized hn, wishartMatrixReferenceMeasure, hvol,
    withDensity_smul_measure]
  change wishartMatrixScale n (D + 1) • c •
    (((Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
      (spectralGeometricWeight (D := D))).withDensity
        (wishartMatrixKernel n (D + 1))) = _
  rw [← withDensity_mul _ (measurable_spectralGeometricWeight D)
      (measurable_wishartMatrixKernel_gaussianSpectral n (D + 1)), smul_smul]
  rfl

private theorem map_haarSpectralPoint_withDensity (n D : ℕ) :
    Measure.map haarSpectralPoint
      ((haarAngularMeasure D).withDensity (angularWeightedKernel n D)) =
      (Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
        (spectralWeightedKernel n D) := by
  ext s hs
  rw [Measure.map_apply measurable_haarSpectralPoint hs,
    withDensity_apply _ (measurable_haarSpectralPoint hs), withDensity_apply _ hs,
    setLIntegral_map hs (measurable_spectralWeightedKernel n D)
      measurable_haarSpectralPoint]
  rfl

private theorem normalizedGaussianGram_spectral_eq_map_haar {n D : ℕ}
    (hn : D + 1 ≤ n) {a : ℝ≥0∞} (ha0 : a ≠ 0)
    (hweighted : wishartMatrixMeasure n (D + 1) = a •
      (Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
        (spectralWeightedKernel n D)) :
    Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) =
      a • Measure.map (angularSimplexPoint (D := D))
        ((haarAngularMeasure D).withDensity (angularWeightedKernel n D)) := by
  let F : PositiveHermitian (D + 1) → ProbabilitySimplex (D + 1) :=
    densitySpectrum ∘ normalizeTracePositive
  have hFwishart : AEMeasurable F (wishartMatrixMeasure n (D + 1)) := by
    apply AEMeasurable.comp_aemeasurable ?_ measurable_normalizeTracePositive.aemeasurable
    simpa only [← wishartMatrixMeasure_map_normalizeTrace hn] using
      (aemeasurable_densitySpectrum (n := n) (D := D) hn)
  have hFbase : AEMeasurable F
      ((Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
        (spectralWeightedKernel n D)) := by
    apply (aemeasurable_smul_measure_iff ha0).mp
    rwa [← hweighted]
  have hFmap : AEMeasurable F (Measure.map haarSpectralPoint
      ((haarAngularMeasure D).withDensity (angularWeightedKernel n D))) := by
    rwa [map_haarSpectralPoint_withDensity]
  have hcomp : Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) =
      Measure.map F (wishartMatrixMeasure n (D + 1)) := by
    calc
      Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) =
          Measure.map densitySpectrum (Measure.map normalizeTracePositive
            (wishartMatrixMeasure n (D + 1))) := by
              rw [wishartMatrixMeasure_map_normalizeTrace hn]
      _ = Measure.map F (wishartMatrixMeasure n (D + 1)) := by
        apply AEMeasurable.map_map_of_aemeasurable ?_ measurable_normalizeTracePositive.aemeasurable
        simpa only [← wishartMatrixMeasure_map_normalizeTrace hn] using
          (aemeasurable_densitySpectrum (n := n) (D := D) hn)
  rw [hcomp, hweighted, Measure.map_smul _ hFbase]
  congr 1
  calc
    Measure.map F ((Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
        (spectralWeightedKernel n D)) =
        Measure.map F (Measure.map haarSpectralPoint
          ((haarAngularMeasure D).withDensity (angularWeightedKernel n D))) := by
            rw [map_haarSpectralPoint_withDensity]
    _ = Measure.map (F ∘ haarSpectralPoint)
        ((haarAngularMeasure D).withDensity (angularWeightedKernel n D)) :=
      AEMeasurable.map_map_of_aemeasurable hFmap measurable_haarSpectralPoint.aemeasurable
    _ = Measure.map (angularSimplexPoint (D := D))
        ((haarAngularMeasure D).withDensity (angularWeightedKernel n D)) := by
      apply Measure.map_congr
      filter_upwards [] with p
      exact haarSpectralPoint_spectrum p

private theorem wishartRadialScale_pos {n D : ℕ} (hn : D + 1 ≤ n) :
    0 < wishartRadialScale n D := by
  apply ENNReal.ofReal_pos.mpr
  have haNat : 0 < (D + 1) * n := Nat.mul_pos (Nat.succ_pos D) (by omega)
  have ha : 0 < (((D + 1) * n : ℕ) : ℝ) := by exact_mod_cast haNat
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos ha)

private theorem wishartRadialScale_lt_top (n D : ℕ) : wishartRadialScale n D < ∞ :=
  lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top

private theorem lintegral_wishartRayRadial_subtype {n D : ℕ} (hn : D + 1 ≤ n)
    (y : OpenSimplexSpectrum D) :
    ∫⁻ t : Set.Ioi (0 : ℝ), ENNReal.ofReal (wishartRayJacobianDensity n D
      (simplexOpenPoint y.2.1) t.1) ∂positiveRadialVolume =
      wishartRadialScale n D * wishartKernel n D (simplexOpenPoint y.2.1) := by
  calc
    (∫⁻ t : Set.Ioi (0 : ℝ), ENNReal.ofReal (wishartRayJacobianDensity n D
        (simplexOpenPoint y.2.1) t.1) ∂positiveRadialVolume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (wishartRayJacobianDensity n D
          (simplexOpenPoint y.2.1) t) := by
      rw [positiveRadialVolume]
      exact lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
        measurableSet_Ioi (fun t : ℝ => ENNReal.ofReal (wishartRayJacobianDensity n D
          (simplexOpenPoint y.2.1) t))
    _ = ENNReal.ofReal ((2 : ℝ) ^ (((D + 1) * n : ℕ) : ℝ) *
        Real.Gamma (((D + 1) * n : ℕ) : ℝ) *
          wishartKernelReal n D (simplexOpenPoint y.2.1)) :=
      lintegral_wishartRayRadial hn _
    _ = wishartRadialScale n D * wishartKernel n D (simplexOpenPoint y.2.1) := by
      have haNat : 0 < (D + 1) * n := Nat.mul_pos (Nat.succ_pos D) (by omega)
      have ha : 0 < (((D + 1) * n : ℕ) : ℝ) := by exact_mod_cast haNat
      have hR : 0 ≤ (2 : ℝ) ^ (((D + 1) * n : ℕ) : ℝ) *
          Real.Gamma (((D + 1) * n : ℕ) : ℝ) :=
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos ha)).le
      rw [wishartRadialScale, wishartKernel, ENNReal.ofReal_mul hR]

private theorem totalSimplexChartPoint_eq_open {D : ℕ} {y : Fin D → ℝ}
    (hy : y ∈ simplexOpenChart D) :
    totalSimplexChartPoint y = simplexOpenPoint hy := by
  rw [totalSimplexChartPoint,
    normalize_simplexComplete y (fun i => (hy.1 i).le) hy.2.le]
  rfl

private theorem totalSimplexChartPoint_eq_closed {D : ℕ} {y : Fin D → ℝ}
    (hy : y ∈ simplexClosedChart D) :
    totalSimplexChartPoint y = simplexChartEquiv D ⟨y, hy⟩ := by
  exact normalize_simplexComplete y hy.1 hy.2

private theorem measurable_totalSimplexChartPoint (D : ℕ) :
    Measurable (totalSimplexChartPoint (D := D)) :=
  measurable_normalizeSquaredLengths.comp measurable_simplexComplete

/-- Transport a descending simplex event to the strictly ordered open chart.  The
open/closed chart difference is discarded exactly once, by `simplexChart_open_ae`;
strict ordering itself is automatic on the descending event. -/
private theorem simplexReference_lintegral_descending {n D : ℕ}
    {s : Set (ProbabilitySimplex (D + 1))} (hs : MeasurableSet s)
    (hsub : s ⊆ DescendingSimplex D) :
    (∫⁻ y : OpenSimplexSpectrum D in {y | simplexOpenPoint y.2.1 ∈ s},
        wishartKernel n D (simplexOpenPoint y.2.1) ∂openSimplexSpectrumMeasure D) =
      ∫⁻ p in s, wishartKernel n D p ∂simplexReference D := by
  let O : Set (Fin D → ℝ) := {y | y ∈ simplexOpenChart D ∧ StrictAnti (simplexComplete y)}
  let T : Set (Fin D → ℝ) := totalSimplexChartPoint ⁻¹' s
  let E : Set (OpenSimplexSpectrum D) := {y | simplexOpenPoint y.2.1 ∈ s}
  let C : Set (SimplexChart D) := simplexChartEquiv D ⁻¹' s
  have hO : MeasurableSet O := measurableSet_openSimplexSpectrum D
  have hT : MeasurableSet T := (measurable_totalSimplexChartPoint D) hs
  have hE : MeasurableSet E := by
    apply MeasurableSet.preimage hs
    apply Measurable.subtype_mk
    exact measurable_simplexComplete.comp measurable_subtype_coe
  have hC : MeasurableSet C := (simplexChartEquiv D).measurable hs
  have hK : Measurable (wishartKernel n D) :=
    (measurable_wishartKernelReal n D).ennreal_ofReal
  have himageOpen : Subtype.val '' E = O ∩ T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, ?_⟩
      change totalSimplexChartPoint x.1 ∈ s
      rw [totalSimplexChartPoint_eq_open x.2.1]
      exact hx
    · rintro ⟨hyO, hyT⟩
      let x : OpenSimplexSpectrum D := ⟨y, hyO⟩
      refine ⟨x, ?_, rfl⟩
      change simplexOpenPoint x.2.1 ∈ s
      rw [← totalSimplexChartPoint_eq_open x.2.1]
      exact hyT
  have hopenStrict : O ∩ T = simplexOpenChart D ∩ T := by
    apply Set.Subset.antisymm
    · exact Set.inter_subset_inter_left _ (fun y hy => hy.1)
    · rintro y ⟨hyOpen, hyT⟩
      refine ⟨⟨hyOpen, ?_⟩, hyT⟩
      have hp : simplexOpenPoint hyOpen ∈ s := by
        rw [← totalSimplexChartPoint_eq_open hyOpen]
        exact hyT
      exact hsub hp
  have himageClosed : Subtype.val '' C = simplexClosedChart D ∩ T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, ?_⟩
      change totalSimplexChartPoint x.1 ∈ s
      rw [totalSimplexChartPoint_eq_closed x.2]
      exact hx
    · rintro ⟨hyClosed, hyT⟩
      let x : SimplexChart D := ⟨y, hyClosed⟩
      refine ⟨x, ?_, rfl⟩
      change simplexChartEquiv D x ∈ s
      rw [← totalSimplexChartPoint_eq_closed x.2]
      exact hyT
  have hleft : (∫⁻ y : OpenSimplexSpectrum D in E,
        wishartKernel n D (simplexOpenPoint y.2.1) ∂openSimplexSpectrumMeasure D) =
      ∫⁻ y in simplexOpenChart D ∩ T, wishartKernel n D (totalSimplexChartPoint y) := by
    calc
      (∫⁻ y : OpenSimplexSpectrum D in E,
          wishartKernel n D (simplexOpenPoint y.2.1) ∂openSimplexSpectrumMeasure D) =
          ∫⁻ y : OpenSimplexSpectrum D in E,
            wishartKernel n D (totalSimplexChartPoint y.1) ∂openSimplexSpectrumMeasure D := by
        apply setLIntegral_congr_fun hE
        intro y _
        dsimp only
        rw [totalSimplexChartPoint_eq_open y.2.1]
      _ = ∫⁻ y in Subtype.val '' E, wishartKernel n D (totalSimplexChartPoint y) := by
        rw [openSimplexSpectrumMeasure]
        exact setLIntegral_subtype hO E (fun y => wishartKernel n D (totalSimplexChartPoint y))
      _ = ∫⁻ y in simplexOpenChart D ∩ T,
          wishartKernel n D (totalSimplexChartPoint y) := by rw [himageOpen, hopenStrict]
  have hright : (∫⁻ p in s, wishartKernel n D p ∂simplexReference D) =
      ∫⁻ y in simplexOpenChart D ∩ T, wishartKernel n D (totalSimplexChartPoint y) := by
    calc
      (∫⁻ p in s, wishartKernel n D p ∂simplexReference D) =
          ∫⁻ x : SimplexChart D in C, wishartKernel n D (simplexChartEquiv D x)
            ∂simplexChartMeasure D := by
        rw [simplexReference]
        exact setLIntegral_map hs hK (simplexChartEquiv D).measurable
      _ = ∫⁻ x : SimplexChart D in C, wishartKernel n D (totalSimplexChartPoint x.1)
            ∂simplexChartMeasure D := by
        apply setLIntegral_congr_fun hC
        intro x _
        dsimp only
        rw [totalSimplexChartPoint_eq_closed x.2]
      _ = ∫⁻ y in Subtype.val '' C, wishartKernel n D (totalSimplexChartPoint y) := by
        rw [simplexChartMeasure]
        exact setLIntegral_subtype (measurableSet_simplexClosedChart D) C
          (fun y => wishartKernel n D (totalSimplexChartPoint y))
      _ = ∫⁻ y in simplexClosedChart D ∩ T,
          wishartKernel n D (totalSimplexChartPoint y) := by rw [himageClosed]
      _ = ∫⁻ y in simplexOpenChart D ∩ T,
          wishartKernel n D (totalSimplexChartPoint y) := by
        apply setLIntegral_congr
        have hchart : simplexClosedChart D =ᵐ[(volume : Measure (Fin D → ℝ))]
            simplexOpenChart D := (simplexChart_open_ae D).mono fun y hy => hy
        exact hchart.inter (Eventually.of_forall fun y => Iff.rfl)
  change (∫⁻ y : OpenSimplexSpectrum D in E,
    wishartKernel n D (simplexOpenPoint y.2.1) ∂openSimplexSpectrumMeasure D) = _
  exact hleft.trans hright.symm

/-- Product Fubini for the weighted Haar angular law, followed by the exact
radial Gamma integral and the descending simplex-chart transport. -/
private theorem haarAngular_weighted_integral {n D : ℕ} (hn : D + 1 ≤ n)
    {s : Set (ProbabilitySimplex (D + 1))} (hs : MeasurableSet s)
    (hsub : s ⊆ DescendingSimplex D) :
    (∫⁻ p in angularSimplexPoint ⁻¹' s, angularWeightedKernel n D p
        ∂haarAngularMeasure D) =
      wishartRadialScale n D * ∫⁻ p in s, wishartKernel n D p ∂simplexReference D := by
  let E : Set (OpenSimplexSpectrum D) := {y | simplexOpenPoint y.2.1 ∈ s}
  have hE : MeasurableSet E := by
    apply MeasurableSet.preimage hs
    apply Measurable.subtype_mk
    exact measurable_simplexComplete.comp measurable_subtype_coe
  have hpre : angularSimplexPoint ⁻¹' s =
      (Set.univ : Set (MatrixUnitary (D + 1))) ×ˢ
        (E ×ˢ (Set.univ : Set (Set.Ioi (0 : ℝ)))) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
    change simplexOpenPoint (haarSpectrum p).2.1 ∈ s ↔
      (simplexOpenPoint (haarSpectrum p).2.1 ∈ s) ∧ True
    simp
  have hW := measurable_angularWeightedKernel n D
  have hR := measurable_simplexRadialWeight n D hn
  have hK : Measurable (fun y : OpenSimplexSpectrum D =>
      wishartKernel n D (simplexOpenPoint y.2.1)) := by
    apply (measurable_wishartKernelReal n D).ennreal_ofReal.comp
    apply Measurable.subtype_mk
    exact measurable_simplexComplete.comp measurable_subtype_coe
  calc
    (∫⁻ p in angularSimplexPoint ⁻¹' s, angularWeightedKernel n D p
        ∂haarAngularMeasure D) =
        ∫⁻ U : MatrixUnitary (D + 1) in Set.univ,
          ∫⁻ z in E ×ˢ (Set.univ : Set (Set.Ioi (0 : ℝ))),
            angularWeightedKernel n D (U, z)
              ∂(openSimplexSpectrumMeasure D).prod positiveRadialVolume
            ∂unitaryHaar (D + 1) := by
      rw [haarAngularMeasure, hpre]
      exact setLIntegral_prod _ hW.aemeasurable
    _ = ∫⁻ U : MatrixUnitary (D + 1) in Set.univ,
          ∫⁻ z in E ×ˢ (Set.univ : Set (Set.Ioi (0 : ℝ))),
            simplexRadialWeight n D z
              ∂(openSimplexSpectrumMeasure D).prod positiveRadialVolume
            ∂unitaryHaar (D + 1) := by
      apply setLIntegral_congr_fun MeasurableSet.univ
      intro U _
      apply setLIntegral_congr_fun (hE.prod MeasurableSet.univ)
      intro z _
      exact angularWeightedKernel_eq_simplexRadialWeight hn (U, z)
    _ = ∫⁻ z in E ×ˢ (Set.univ : Set (Set.Ioi (0 : ℝ))),
          simplexRadialWeight n D z
            ∂(openSimplexSpectrumMeasure D).prod positiveRadialVolume := by
      simp
    _ = ∫⁻ y in E, ∫⁻ _t : Set.Ioi (0 : ℝ) in Set.univ,
          simplexRadialWeight n D (y, _t) ∂positiveRadialVolume
            ∂openSimplexSpectrumMeasure D := by
      exact setLIntegral_prod _ hR.aemeasurable
    _ = ∫⁻ y in E, wishartRadialScale n D *
          wishartKernel n D (simplexOpenPoint y.2.1) ∂openSimplexSpectrumMeasure D := by
      apply setLIntegral_congr_fun hE
      intro y _
      simp only [Measure.restrict_univ]
      exact lintegral_wishartRayRadial_subtype hn y
    _ = wishartRadialScale n D * ∫⁻ y in E,
          wishartKernel n D (simplexOpenPoint y.2.1) ∂openSimplexSpectrumMeasure D := by
      rw [lintegral_const_mul _ hK]
    _ = wishartRadialScale n D * ∫⁻ p in s, wishartKernel n D p ∂simplexReference D := by
      rw [simplexReference_lintegral_descending hs hsub]

/-- Pre-normalization ordered-chamber form of the Fukuda--King--Moser spectral
law, §3.2, equations (3.3)--(3.8).  The weighted Haar/orbit scalar is chosen
once, uniformly in the event. -/
theorem normalizedGaussianGram_spectral_haar_descending {n D : ℕ}
    (hn : D + 1 ≤ n) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ∞ ∧
      ∀ s : Set (ProbabilitySimplex (D + 1)),
        MeasurableSet s → s ⊆ DescendingSimplex D →
          Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) s =
            κ • ∫⁻ p in s, wishartKernel n D p ∂simplexReference D := by
  obtain ⟨a, hapos, hatop, hweighted⟩ := wishartMatrixMeasure_eq_haarWeighted hn
  refine ⟨a * wishartRadialScale n D,
    ENNReal.mul_pos hapos.ne' (wishartRadialScale_pos hn).ne',
    ENNReal.mul_lt_top hatop (wishartRadialScale_lt_top n D), ?_⟩
  intro s hs hsub
  have hmap := normalizedGaussianGram_spectral_eq_map_haar hn hapos.ne' hweighted
  rw [hmap, smul_apply, Measure.map_apply (measurable_angularSimplexPoint D) hs,
    withDensity_apply _ ((measurable_angularSimplexPoint D) hs),
    haarAngular_weighted_integral hn hs hsub]
  simp only [smul_eq_mul, mul_assoc]

private theorem wishartSpectralMeasure_apply_eq_invNormalizer_mul_lintegral
    {n D : ℕ} (hn : D + 1 ≤ n) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) :
    wishartSpectralMeasure n D s = ENNReal.ofReal (wishartNormalizer n D)⁻¹ *
      ∫⁻ p in s, wishartKernel n D p ∂simplexReference D := by
  rw [wishartSpectralMeasure, withDensity_apply _ hs]
  have hpoint : (fun p : ProbabilitySimplex (D + 1) =>
      ENNReal.ofReal ((wishartNormalizer n D)⁻¹ * wishartKernelReal n D p)) =
      fun p => ENNReal.ofReal (wishartNormalizer n D)⁻¹ * wishartKernel n D p := by
    funext p
    rw [wishartKernel, ENNReal.ofReal_mul]
    exact inv_nonneg.mpr (wishartNormalizer_pos hn).le
  have hK : Measurable (wishartKernel n D) :=
    (measurable_wishartKernelReal n D).ennreal_ofReal
  rw [hpoint, lintegral_const_mul _ hK]

private theorem factorial_invNormalizer_mul_descending_lintegral {n D : ℕ}
    (hn : D + 1 ≤ n) :
    (ENNReal.ofReal (Nat.factorial (D + 1) : ℝ) *
        ENNReal.ofReal (wishartNormalizer n D)⁻¹) *
      (∫⁻ p in DescendingSimplex D, wishartKernel n D p ∂simplexReference D) = 1 := by
  have hperm : IsPermutationInvariant
      (Set.univ : Set (ProbabilitySimplex (D + 1))) := by
    intro π p
    simp
  have hch := wishartSpectralMeasure_apply_of_permutationInvariant
    (n := n) (D := D) (s := Set.univ) MeasurableSet.univ hperm
  rw [wishartSpectralMeasure_univ hn, Set.univ_inter,
    wishartSpectralMeasure_apply_eq_invNormalizer_mul_lintegral hn
      (measurableSet_descendingSimplex D)] at hch
  rw [← mul_assoc] at hch
  exact hch.symm

private theorem normalizedGaussianGram_spectral_descending_mass {n D : ℕ}
    (hn : D + 1 ≤ n) :
    Measure.map densitySpectrum (normalizedGaussianGramMeasure n D)
      (DescendingSimplex D) = 1 := by
  calc
    Measure.map densitySpectrum (normalizedGaussianGramMeasure n D)
        (DescendingSimplex D) =
        Measure.map densitySpectrum (normalizedGaussianGramMeasure n D)
          (Set.univ ∩ DescendingSimplex D) := by simp
    _ = Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) Set.univ :=
      normalizedGaussianGram_spectral_apply_inter_descending hn Set.univ
    _ = 1 := by
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_densitySpectrum hn)
        MeasurableSet.univ, Set.preimage_univ]
      exact normalizedGaussianGramMeasure_univ (by omega)

/-- Descending-chamber form of the Fukuda--King--Moser spectral law, §3.2,
equations (3.3)--(3.8), with total mass identifying the remaining scalar. -/
theorem normalizedGaussianGram_spectral_apply_descending {n D : ℕ}
    (hn : D + 1 ≤ n) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) (hsub : s ⊆ DescendingSimplex D) :
    Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) s =
      ENNReal.ofReal ((Nat.factorial (D + 1) : ℝ) * (wishartNormalizer n D)⁻¹) *
        ∫⁻ p in s, wishartKernel n D p ∂simplexReference D := by
  obtain ⟨κ, hκpos, hκtop, hκ⟩ := normalizedGaussianGram_spectral_haar_descending hn
  have hκZ := hκ (DescendingSimplex D) (measurableSet_descendingSimplex D)
    (fun _ h => h)
  rw [normalizedGaussianGram_spectral_descending_mass hn] at hκZ
  simp only [smul_eq_mul] at hκZ
  have hCZ0 := factorial_invNormalizer_mul_descending_lintegral hn
  have hfactor : ENNReal.ofReal ((Nat.factorial (D + 1) : ℝ) *
      (wishartNormalizer n D)⁻¹) = ENNReal.ofReal (Nat.factorial (D + 1) : ℝ) *
        ENNReal.ofReal (wishartNormalizer n D)⁻¹ := by
    apply ENNReal.ofReal_mul
    positivity
  rw [← hfactor] at hCZ0
  have hκval : κ = ENNReal.ofReal ((Nat.factorial (D + 1) : ℝ) *
      (wishartNormalizer n D)⁻¹) := by
    have h₁ := ENNReal.eq_inv_of_mul_eq_one_left hκZ.symm
    have h₂ := ENNReal.eq_inv_of_mul_eq_one_left hCZ0
    exact h₁.trans h₂.symm
  rw [← hκval]
  simpa only [smul_eq_mul] using hκ s hs hsub

/-- The exact Fukuda--King--Moser spectral law of §3.2, equations
(3.3)--(3.8), on every measurable permutation-invariant event. -/
theorem normalizedGaussianGram_spectral_apply {n D : ℕ}
    (hn : D + 1 ≤ n) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) (hperm : IsPermutationInvariant s) :
    Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) s =
      wishartSpectralMeasure n D s := by
  have hdesc : MeasurableSet (s ∩ DescendingSimplex D) :=
    hs.inter (measurableSet_descendingSimplex D)
  calc
    Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) s =
        Measure.map densitySpectrum (normalizedGaussianGramMeasure n D)
          (s ∩ DescendingSimplex D) :=
      (normalizedGaussianGram_spectral_apply_inter_descending hn s).symm
    _ = ENNReal.ofReal ((Nat.factorial (D + 1) : ℝ) * (wishartNormalizer n D)⁻¹) *
        ∫⁻ p in s ∩ DescendingSimplex D, wishartKernel n D p ∂simplexReference D :=
      normalizedGaussianGram_spectral_apply_descending hn hdesc Set.inter_subset_right
    _ = ENNReal.ofReal (Nat.factorial (D + 1) : ℝ) *
        wishartSpectralMeasure n D (s ∩ DescendingSimplex D) := by
      rw [wishartSpectralMeasure_apply_eq_invNormalizer_mul_lintegral hn hdesc,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Nat.factorial (D + 1)), mul_assoc]
    _ = wishartSpectralMeasure n D s :=
      (wishartSpectralMeasure_apply_of_permutationInvariant hs hperm).symm

end

end Tensorization.WishartLaw
