module

public import Tensorization.Probability.HaarGaussian.UniformSphere
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

noncomputable section

noncomputable def complexCoordinateBasis (N : ℕ) :
    OrthonormalBasis (Fin N × Fin 2) ℝ (CVector N) :=
  (Pi.orthonormalBasis fun _ : Fin N => Complex.orthonormalBasisOneI).reindex
    (Equiv.sigmaEquivProd _ _)

noncomputable def complexCoordinates (N : ℕ) : CVector N ≃ᵐ (Fin N × Fin 2 → ℝ) :=
  (complexCoordinateBasis N).measurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin N × Fin 2 → ℝ)).symm

abbrev complexGaussian (N : ℕ) : Measure (CVector N) :=
  ProbabilityTheory.stdGaussian (CVector N)

theorem complexCoordinateBasis_repr_apply (N : ℕ) (x : CVector N)
    (i : Fin N) (j : Fin 2) :
    (complexCoordinateBasis N).repr x (i, j) =
      Complex.orthonormalBasisOneI.repr (WithLp.ofLp x i) j := rfl

@[simp]
theorem complexCoordinates_apply (N : ℕ) (x : CVector N)
    (i : Fin N) (j : Fin 2) :
    complexCoordinates N x (i, j) =
      Complex.orthonormalBasisOneI.repr (WithLp.ofLp x i) j := rfl

theorem complexGaussian_eq_map_coordinates (N : ℕ) :
    complexGaussian N = Measure.map (complexCoordinates N).symm
      (Measure.pi fun _ : Fin N × Fin 2 => gaussianReal 0 1) := by
  rw [complexGaussian, stdGaussian_eq_map_pi_orthonormalBasis (complexCoordinateBasis N)]
  congr 1
  funext x
  change (∑ ij, x ij • complexCoordinateBasis N ij) =
    (complexCoordinateBasis N).repr.symm (WithLp.toLp 2 x)
  simpa only [WithLp.toLp_ofLp] using
    OrthonormalBasis.sum_repr_symm (complexCoordinateBasis N) (WithLp.toLp 2 x)

theorem complexGaussian_map_coordinates (N : ℕ) :
    Measure.map (complexCoordinates N) (complexGaussian N) =
      (Measure.pi fun _ : Fin N × Fin 2 => gaussianReal 0 1) := by
  rw [complexGaussian_eq_map_coordinates,
    Measure.map_map (complexCoordinates N).measurable (complexCoordinates N).symm.measurable]
  simp

theorem measurePreserving_complexCoordinates (N : ℕ) :
    MeasurePreserving (complexCoordinates N) (complexGaussian N)
      (Measure.pi fun _ : Fin N × Fin 2 => gaussianReal 0 1) :=
  ⟨(complexCoordinates N).measurable, complexGaussian_map_coordinates N⟩

theorem measurePreserving_complexCoordinates_volume (N : ℕ) :
    MeasurePreserving (complexCoordinates N) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin N × Fin 2)).comp
    (complexCoordinateBasis N).measurePreserving_measurableEquiv

theorem complexGaussian_zero : complexGaussian 0 = Measure.dirac 0 := by
  rw [complexGaussian_eq_map_coordinates, Measure.pi_of_empty, Measure.map_dirac]
  congr 1
  exact Subsingleton.elim _ _

theorem map_withDensity_of_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) = ν.withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  have h := he.setLIntegral_comp_preimage hs (hf.comp e.symm.measurable)
  simpa only [Function.comp_def, e.symm_apply_apply] using h

theorem measurePi_gaussianReal_withDensity {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      (Measure.pi fun _ : ι => volume).withDensity
        (fun x => ∏ i, gaussianPDF 0 1 (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ fun i _ => hs i),
    Measure.restrict_pi_pi]
  have hprod : (fun x : ι → ℝ => ∏ i, gaussianPDF 0 1 (x i)) =
      fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
    funext x
    simp only [gaussianPDF]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _hi => gaussianPDFReal_nonneg 0 1 (x i)]
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_eq_prod,
      ENNReal.ofReal_prod_of_nonneg fun i _hi =>
        integral_nonneg fun _ => gaussianPDFReal_nonneg 0 1 _]
    simp_rw [← gaussianReal_apply_eq_integral 0 one_ne_zero]
  · exact Integrable.fintype_prod fun i => (integrable_gaussianPDFReal 0 1).restrict
  · exact ae_of_all _ fun x =>
      Finset.prod_nonneg fun i _hi => gaussianPDFReal_nonneg 0 1 (x i)

noncomputable def complexGaussianNormalizer (N : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(N : ℤ))

noncomputable def complexGaussianDensityReal (N : ℕ) (x : CVector N) : ℝ :=
  complexGaussianNormalizer N * Real.exp (-‖x‖ ^ 2 / 2)

noncomputable def complexGaussianDensity (N : ℕ) (x : CVector N) : ℝ≥0∞ :=
  ENNReal.ofReal (complexGaussianDensityReal N x)

theorem measurable_complexGaussianDensity (N : ℕ) : Measurable (complexGaussianDensity N) := by
  apply Measurable.ennreal_ofReal
  unfold complexGaussianDensityReal complexGaussianNormalizer
  fun_prop

theorem inv_sqrt_twoPi_pow (N : ℕ) :
    ((Real.sqrt (2 * Real.pi))⁻¹) ^ (2 * N) = complexGaussianNormalizer N := by
  rw [complexGaussianNormalizer, pow_mul, inv_pow, Real.sq_sqrt (by positivity),
    zpow_neg, zpow_natCast, inv_pow]

theorem norm_complexCoordinates_symm (N : ℕ) (y : Fin N × Fin 2 → ℝ) :
    ‖(complexCoordinates N).symm y‖ ^ 2 = ∑ ij, y ij ^ 2 := by
  change ‖(complexCoordinateBasis N).repr.symm (WithLp.toLp 2 y)‖ ^ 2 = _
  rw [(complexCoordinateBasis N).repr.symm.norm_map, EuclideanSpace.real_norm_sq_eq]

theorem prod_gaussianPDF_eq_complexGaussianDensity (N : ℕ)
    (y : Fin N × Fin 2 → ℝ) :
    (∏ ij, gaussianPDF 0 1 (y ij)) =
      complexGaussianDensity N ((complexCoordinates N).symm y) := by
  have hreal : (∏ ij, gaussianPDFReal 0 1 (y ij)) =
      complexGaussianDensityReal N ((complexCoordinates N).symm y) := by
    calc
      (∏ ij, gaussianPDFReal 0 1 (y ij)) =
          ((Real.sqrt (2 * Real.pi))⁻¹) ^ (2 * N) *
            Real.exp (∑ ij, -(y ij) ^ 2 / 2) := by
        simp [gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum,
          Fintype.card_prod, Nat.mul_comm]
      _ = complexGaussianDensityReal N ((complexCoordinates N).symm y) := by
        rw [inv_sqrt_twoPi_pow]
        unfold complexGaussianDensityReal complexGaussianNormalizer
        congr 2
        simp only [← Finset.sum_div, Finset.sum_neg_distrib]
        rw [norm_complexCoordinates_symm]
  simp only [gaussianPDF, complexGaussianDensity, ← hreal]
  rw [ENNReal.ofReal_prod_of_nonneg fun ij _hi => gaussianPDFReal_nonneg 0 1 (y ij)]

theorem complexGaussian_eq_withDensity (N : ℕ) :
    complexGaussian N =
      (volume : Measure (CVector N)).withDensity (complexGaussianDensity N) := by
  rw [complexGaussian_eq_map_coordinates, measurePi_gaussianReal_withDensity]
  have hvol : MeasurePreserving (complexCoordinates N).symm
      (Measure.pi fun _ : Fin N × Fin 2 => volume) (volume : Measure (CVector N)) := by
    rw [← MeasureTheory.volume_pi]
    exact (measurePreserving_complexCoordinates_volume N).symm
  rw [map_withDensity_of_measurePreserving (complexCoordinates N).symm hvol _ (by fun_prop)]
  congr 1
  funext x
  simpa using prod_gaussianPDF_eq_complexGaussianDensity N (complexCoordinates N x)

theorem complexGaussian_origin_null {N : ℕ} (hN : 0 < N) :
    complexGaussian N {0} = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [complexGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)

noncomputable instance instNullSingletonClassComplexGaussian (N : ℕ) [NeZero N] :
    NullSingletonClass (complexGaussian N) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  exact ⟨fun x => by
    rw [complexGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

noncomputable def complexGaussianNonzero (N : ℕ) :
    Measure ({0}ᶜ : Set (CVector N)) :=
  (complexGaussian N).comap Subtype.val

theorem complexGaussianNonzero_map_subtype_coe (N : ℕ) :
    Measure.map (Subtype.val : ({0}ᶜ : Set (CVector N)) → CVector N)
      (complexGaussianNonzero N) = (complexGaussian N).restrict {0}ᶜ := by
  exact map_comap_subtype_coe (measurableSet_singleton 0).compl (complexGaussian N)

theorem complexGaussianNonzero_map_subtype_coe_eq {N : ℕ} (hN : 0 < N) :
    Measure.map (Subtype.val : ({0}ᶜ : Set (CVector N)) → CVector N)
      (complexGaussianNonzero N) = complexGaussian N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [complexGaussianNonzero_map_subtype_coe, restrict_compl_singleton]

theorem complexGaussianNonzero_univ {N : ℕ} (hN : 0 < N) :
    complexGaussianNonzero N Set.univ = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hnull : complexGaussian N {0} = 0 := complexGaussian_origin_null hN
  rw [complexGaussianNonzero, comap_subtype_coe_apply (measurableSet_singleton 0).compl]
  simp only [Set.image_univ, Subtype.range_coe]
  rw [measure_compl (measurableSet_singleton 0) (by simp [hnull]), measure_univ, hnull,
    tsub_zero]

noncomputable instance instIsProbabilityMeasureComplexGaussianNonzero
    (N : ℕ) [NeZero N] : IsProbabilityMeasure (complexGaussianNonzero N) where
  measure_univ := complexGaussianNonzero_univ (Nat.pos_of_ne_zero (NeZero.ne N))

end

end Tensorization.HaarGaussian
