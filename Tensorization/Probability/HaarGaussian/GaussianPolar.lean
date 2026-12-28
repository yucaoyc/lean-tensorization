module

public import Tensorization.Probability.HaarGaussian.ComplexGaussian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

noncomputable section

noncomputable def complexDirection {N : ℕ} (x : ({0}ᶜ : Set (CVector N))) : CSphere N :=
  (homeomorphUnitSphereProd (CVector N) x).1

noncomputable def complexRadius {N : ℕ} (x : ({0}ᶜ : Set (CVector N))) :
    Set.Ioi (0 : ℝ) :=
  (homeomorphUnitSphereProd (CVector N) x).2

noncomputable def complexGaussianRadialMeasure (N : ℕ) : Measure (Set.Ioi (0 : ℝ)) :=
  (Measure.volumeIoiPow (2 * N - 1)).withDensity
    (fun r => ENNReal.ofReal (Real.exp (-(r.1) ^ 2 / 2)))

noncomputable def complexRadiusMeasure (N : ℕ) : Measure (Set.Ioi (0 : ℝ)) :=
  Measure.map (complexRadius (N := N)) (complexGaussianNonzero N)

theorem measurable_complexDirection {N : ℕ} : Measurable (complexDirection (N := N)) :=
  measurable_fst.comp (homeomorphUnitSphereProd (CVector N)).measurable

theorem measurable_complexRadius {N : ℕ} : Measurable (complexRadius (N := N)) :=
  measurable_snd.comp (homeomorphUnitSphereProd (CVector N)).measurable

noncomputable instance instSFiniteComplexGaussianRadialMeasure (N : ℕ) :
    SFinite (complexGaussianRadialMeasure N) := by
  unfold complexGaussianRadialMeasure
  infer_instance

theorem complexGaussianNonzero_eq_withDensity (N : ℕ) :
    complexGaussianNonzero N = (volume.comap Subtype.val).withDensity
      (fun x : ({0}ᶜ : Set (CVector N)) => complexGaussianDensity N x.1) := by
  rw [complexGaussianNonzero, complexGaussian_eq_withDensity]
  ext t ht
  rw [comap_subtype_coe_apply (measurableSet_singleton 0).compl,
    withDensity_apply _ ((measurableSet_singleton 0).compl.subtype_image ht),
    withDensity_apply _ ht, setLIntegral_subtype (measurableSet_singleton 0).compl]

theorem complexGaussianDensity_polar (N : ℕ)
    (p : CSphere N × Set.Ioi (0 : ℝ)) :
    complexGaussianDensity N ((homeomorphUnitSphereProd (CVector N)).symm p).1 =
      ENNReal.ofReal (complexGaussianNormalizer N) *
        ENNReal.ofReal (Real.exp (-(p.2.1) ^ 2 / 2)) := by
  have hθ : ‖(p.1 : CVector N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.1.2
  have hr : 0 < (p.2 : ℝ) := p.2.2
  simp only [complexGaussianDensity, complexGaussianDensityReal, complexGaussianNormalizer,
    homeomorphUnitSphereProd_symm_apply_coe, norm_smul, hθ, mul_one,
    Real.norm_of_nonneg hr.le]
  rw [ENNReal.ofReal_mul (by positivity)]

theorem complexGaussianNonzero_map_polar_unnormalized {N : ℕ} (hN : 0 < N) :
    Measure.map (homeomorphUnitSphereProd (CVector N)) (complexGaussianNonzero N) =
      (ENNReal.ofReal (complexGaussianNormalizer N) • sphereSurface (CVector N)).prod
        (complexGaussianRadialMeasure N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [complexGaussianNonzero_eq_withDensity]
  have hpolar : MeasurePreserving (homeomorphUnitSphereProd (CVector N)).toMeasurableEquiv
      (volume.comap Subtype.val)
      ((sphereSurface (CVector N)).prod (Measure.volumeIoiPow (2 * N - 1))) := by
    simpa only [sphereSurface, finrank_real_CVector, Homeomorph.toMeasurableEquiv_coe] using
      (volume : Measure (CVector N)).measurePreserving_homeomorphUnitSphereProd
  simp only [← Homeomorph.toMeasurableEquiv_coe]
  rw [map_withDensity_of_measurePreserving
    (f := fun x : ({0}ᶜ : Set (CVector N)) => complexGaussianDensity N x.1)
    (homeomorphUnitSphereProd (CVector N)).toMeasurableEquiv hpolar
    ((measurable_complexGaussianDensity N).comp measurable_subtype_coe)]
  simp only [Homeomorph.toMeasurableEquiv_symm_coe]
  have hdensity : (fun p : CSphere N × Set.Ioi (0 : ℝ) =>
      complexGaussianDensity N ((homeomorphUnitSphereProd (CVector N)).symm p).1) =
      fun p => ENNReal.ofReal (complexGaussianNormalizer N) *
        ENNReal.ofReal (Real.exp (-(p.2.1) ^ 2 / 2)) := by
    funext p
    exact complexGaussianDensity_polar N p
  rw [hdensity, ← MeasureTheory.prod_withDensity
    (f := fun _ : CSphere N => ENNReal.ofReal (complexGaussianNormalizer N))
    (g := fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-(r.1) ^ 2 / 2)))
    measurable_const (by fun_prop), withDensity_const]
  rfl

theorem complexRadiusMeasure_eq_scaled {N : ℕ} (hN : 0 < N) :
    complexRadiusMeasure N =
      (ENNReal.ofReal (complexGaussianNormalizer N) *
        sphereSurface (CVector N) Set.univ) • complexGaussianRadialMeasure N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  change Measure.map (Prod.snd ∘ homeomorphUnitSphereProd (CVector N))
    (complexGaussianNonzero N) = _
  rw [← Measure.map_map measurable_snd (homeomorphUnitSphereProd (CVector N)).measurable,
    complexGaussianNonzero_map_polar_unnormalized hN, Measure.map_snd_prod]
  simp only [smul_apply, smul_eq_mul]

theorem complexRadiusMeasure_univ {N : ℕ} (hN : 0 < N) :
    complexRadiusMeasure N Set.univ = 1 := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [complexRadiusMeasure, Measure.map_apply measurable_complexRadius MeasurableSet.univ,
    Set.preimage_univ, complexGaussianNonzero_univ hN]

noncomputable instance instIsProbabilityMeasureComplexRadiusMeasure
    (N : ℕ) [NeZero N] : IsProbabilityMeasure (complexRadiusMeasure N) where
  measure_univ := complexRadiusMeasure_univ (Nat.pos_of_ne_zero (NeZero.ne N))

theorem sphereSurface_smul_complexSphereMeasure {N : ℕ} (hN : 0 < N) :
    sphereSurface (CVector N) Set.univ • complexSphereMeasure N =
      sphereSurface (CVector N) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hS0 : sphereSurface (CVector N) Set.univ ≠ 0 :=
    sphereSurface_ne_zero (CVector N)
  have hStop : sphereSurface (CVector N) Set.univ ≠ ∞ :=
    ne_of_lt (sphereSurface_univ_lt_top (CVector N))
  rw [complexSphereMeasure, sphereProbability, smul_smul,
    ENNReal.mul_inv_cancel hS0 hStop, one_smul]

theorem complexGaussianNonzero_map_polar {N : ℕ} (hN : 0 < N) :
    Measure.map (homeomorphUnitSphereProd (CVector N)) (complexGaussianNonzero N) =
      (complexSphereMeasure N).prod (complexRadiusMeasure N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [complexGaussianNonzero_map_polar_unnormalized hN,
    ← sphereSurface_smul_complexSphereMeasure hN, complexRadiusMeasure_eq_scaled hN]
  simp only [smul_smul]
  rw [Measure.prod_smul_left, Measure.prod_smul_right]

theorem complexDirection_map {N : ℕ} (hN : 0 < N) :
    Measure.map (complexDirection (N := N)) (complexGaussianNonzero N) =
      complexSphereMeasure N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  change Measure.map (Prod.fst ∘ homeomorphUnitSphereProd (CVector N))
    (complexGaussianNonzero N) = _
  rw [← Measure.map_map measurable_fst (homeomorphUnitSphereProd (CVector N)).measurable,
    complexGaussianNonzero_map_polar hN, Measure.map_fst_prod,
    complexRadiusMeasure_univ hN, one_smul]

theorem complexRadius_map (N : ℕ) :
    Measure.map (complexRadius (N := N)) (complexGaussianNonzero N) =
      complexRadiusMeasure N := rfl

theorem indepFun_complexDirection_complexRadius {N : ℕ} (hN : 0 < N) :
    IndepFun (complexDirection (N := N)) (complexRadius (N := N))
      (complexGaussianNonzero N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  apply (indepFun_iff_map_prod_eq_prod_map_map
    measurable_complexDirection.aemeasurable measurable_complexRadius.aemeasurable).2
  change Measure.map (homeomorphUnitSphereProd (CVector N)) (complexGaussianNonzero N) =
    (Measure.map (complexDirection (N := N)) (complexGaussianNonzero N)).prod
      (Measure.map (complexRadius (N := N)) (complexGaussianNonzero N))
  rw [complexGaussianNonzero_map_polar hN, complexDirection_map hN, complexRadius_map]

end

end Tensorization.HaarGaussian
