module

public import Tensorization.Analysis.Loewner.ExtremePoints
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

noncomputable section

namespace Tensorization

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator Topology ContDiff ENNReal
open Filter Set Function MeasureTheory

/-- The extreme-point kernel regarded as a continuous function on the compact parameter interval. -/
noncomputable def extremeOMContinuousMap (t : PH) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun lambda := extremeOM (lambda : ℝ) t
  continuous_toFun := by
    apply Continuous.div continuous_const
    · exact continuous_subtype_val.add
        ((continuous_const.sub continuous_subtype_val).mul continuous_const)
    · intro lambda
      exact (extremeOM_denom_pos lambda.property t).ne'

theorem continuous_extremeOM_kernel (t : PH) :
    Continuous (fun lambda : Set.Icc (0 : ℝ) 1 => extremeOM (lambda : ℝ) t) :=
  (extremeOMContinuousMap t).continuous

theorem measurable_extremeOM_kernel (t : PH) :
    Measurable (fun lambda : Set.Icc (0 : ℝ) 1 => extremeOM (lambda : ℝ) t) :=
  (continuous_extremeOM_kernel t).measurable

/-- A fixed positive coordinate gives a uniform bound over the compact parameter interval. -/
theorem extremeOM_kernel_norm_le (t : PH) (lambda : Set.Icc (0 : ℝ) 1) :
    ‖extremeOM (lambda : ℝ) t‖ ≤ (t : ℝ) + 1 := by
  rw [Real.norm_eq_abs, abs_of_pos ((extremeOM_mem_normalizedPositiveOM lambda.property).1 t)]
  exact normalizedPositiveOM_le_add_one (extremeOM_mem_normalizedPositiveOM lambda.property) t

theorem integrable_extremeOM_kernel (t : PH)
    (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    Integrable (fun lambda : Set.Icc (0 : ℝ) 1 => extremeOM (lambda : ℝ) t)
      (μ : MeasureTheory.Measure _) := by
  exact (continuous_extremeOM_kernel t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Integration of the extreme kernels, taking values in the pointwise topology on `PH → ℝ`. -/
noncomputable def extremeOMIntegral (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : PH → ℝ :=
  fun t => ∫ (lambda : Set.Icc (0 : ℝ) 1), extremeOM (lambda : ℝ) t
    ∂(μ : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1))

/-- Weak convergence of probability measures implies pointwise convergence of their kernel integrals. -/
theorem continuous_extremeOMIntegral : Continuous extremeOMIntegral := by
  apply continuous_pi
  intro t
  exact ProbabilityMeasure.continuous_integral_continuousMap (extremeOMContinuousMap t)

/-- A finite list of nonnegative weights summing to one determines a finite Dirac mixture. -/
noncomputable def finiteDiracMixture {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (z : ι → Set.Icc (0 : ℝ) 1) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1) where
  val := Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (z i)
  property := HasSum.isProbabilityMeasure_sum_dirac hw (by
    have h := hasSum_fintype w
    rw [hsum] at h
    exact h)

/-- A finite convex combination of extreme kernels is the integral for its finite Dirac mixture. -/
theorem extremeOMIntegral_finiteDiracMixture {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (z : ι → Set.Icc (0 : ℝ) 1) (t : PH) :
    extremeOMIntegral (finiteDiracMixture w hw hsum z) t =
      ∑ i, w i * extremeOM (z i : ℝ) t := by
  change ∫ lambda, extremeOM (lambda : ℝ) t ∂
    (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (z i)) = _
  rw [Measure.sum_fintype, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  · intro i hi
    exact (integrable_dirac (f := fun lambda : Set.Icc (0 : ℝ) 1 =>
      extremeOM (lambda : ℝ) t) (a := z i) (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Every finite convex combination of extreme points is a finite Dirac-mixture integral. -/
theorem convexHull_extremePoints_subset_range :
    convexHull ℝ (normalizedPositiveOM.extremePoints ℝ) ⊆ Set.range extremeOMIntegral := by
  intro g hg
  rw [mem_convexHull_iff_exists_fintype] at hg
  obtain ⟨ι, _, w, z, hw, hsum, hz, rfl⟩ := hg
  have hparams (i : ι) : ∃ lambda : Set.Icc (0 : ℝ) 1, z i = extremeOM (lambda : ℝ) := by
    have hzi := hz i
    rw [extremePoints_normalizedPositiveOM] at hzi
    obtain ⟨lambda, hl, hzi⟩ := hzi
    exact ⟨⟨lambda, hl⟩, hzi.symm⟩
  choose lambda hl using hparams
  refine ⟨finiteDiracMixture w hw hsum lambda, ?_⟩
  funext t
  rw [extremeOMIntegral_finiteDiracMixture]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hl]

/-- Compactness of probability measures on `[0,1]` makes the kernel-integral range compact. -/
theorem isCompact_range_extremeOMIntegral : IsCompact (Set.range extremeOMIntegral) := by
  rw [← Set.image_univ]
  exact isCompact_univ.image continuous_extremeOMIntegral

/-- Krein–Milman representation of every normalized positive operator-monotone function.
This continues Hansen, *The fast track to Löwner's theorem* (arXiv:1112.0098), after the
extreme-point classification in `ExtremePoints.lean`. The measure is existential. -/
theorem normalizedPositiveOM_probability_integral {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) :
    ∃ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ t : PH, f t = ∫ (lambda : Set.Icc (0 : ℝ) 1), (t : ℝ) /
        ((lambda : ℝ) + (1 - (lambda : ℝ)) * (t : ℝ)) ∂(μ : MeasureTheory.Measure _) := by
  have hfclosure : f ∈ closure (convexHull ℝ (normalizedPositiveOM.extremePoints ℝ)) := by
    rw [closure_convexHull_extremePoints isCompact_normalizedPositiveOM convex_normalizedPositiveOM]
    exact hf
  have hsub : closure (convexHull ℝ (normalizedPositiveOM.extremePoints ℝ)) ⊆
      Set.range extremeOMIntegral :=
    closure_minimal convexHull_extremePoints_subset_range isCompact_range_extremeOMIntegral.isClosed
  obtain ⟨μ, hμ⟩ := hsub hfclosure
  refine ⟨μ, fun t => ?_⟩
  simpa only [extremeOMIntegral, extremeOM] using (congrFun hμ t).symm

/-- The defining monotonicity field says exactly that a weight is operator antitone. -/
theorem WeightFunction.operatorAntitone (kappa : WeightFunction) : OperatorAntitone kappa.toFun := by
  intro n
  rw [matrixAntitone_iff_matrixMonotone_neg]
  simpa only [← Pi.neg_apply] using kappa.neg_operatorMonotone n

/-- The denominator in the resolvent form is strictly positive at both endpoints and throughout
`[0,1]`. -/
theorem resolventDenom_pos {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1) {x : ℝ} (hx : 0 < x) :
    0 < (1 - lambda) + lambda * x := by
  rcases eq_or_lt_of_le hl.1 with hzero | hpos
  · subst lambda
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hl.2) (mul_pos hpos hx)

/-- Reciprocal change of variables turns the extreme kernel into the resolvent kernel. -/
theorem extremeOM_inv_eq_resolvent {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1)
    {x : ℝ} (hx : 0 < x) :
    extremeOM lambda ⟨x⁻¹, inv_pos.mpr hx⟩ = ((1 - lambda) + lambda * x)⁻¹ := by
  have hD : 0 < lambda + (1 - lambda) * x⁻¹ :=
    extremeOM_denom_pos hl ⟨x⁻¹, inv_pos.mpr hx⟩
  have hR := resolventDenom_pos hl hx
  change x⁻¹ / (lambda + (1 - lambda) * x⁻¹) = ((1 - lambda) + lambda * x)⁻¹
  field_simp [hx.ne', hD.ne', hR.ne']
  ring

theorem continuous_resolvent_kernel {x : ℝ} (hx : 0 < x) :
    Continuous (fun lambda : Set.Icc (0 : ℝ) 1 =>
      ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹) := by
  have hfun : (fun lambda : Set.Icc (0 : ℝ) 1 =>
      ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹) =
      (fun (lambda : Set.Icc (0 : ℝ) 1) =>
        extremeOM (lambda : ℝ) ⟨x⁻¹, inv_pos.mpr hx⟩) := by
    funext lambda
    exact (extremeOM_inv_eq_resolvent lambda.property hx).symm
  rw [hfun]
  exact continuous_extremeOM_kernel _

theorem measurable_resolvent_kernel {x : ℝ} (hx : 0 < x) :
    Measurable (fun lambda : Set.Icc (0 : ℝ) 1 =>
      ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹) :=
  (continuous_resolvent_kernel hx).measurable

theorem resolvent_kernel_norm_le {x : ℝ} (hx : 0 < x)
    (lambda : Set.Icc (0 : ℝ) 1) :
    ‖((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹‖ ≤ x⁻¹ + 1 := by
  rw [← extremeOM_inv_eq_resolvent lambda.property hx]
  exact extremeOM_kernel_norm_le _ lambda

theorem integrable_resolvent_kernel {x : ℝ} (hx : 0 < x)
    (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    Integrable (fun lambda : Set.Icc (0 : ℝ) 1 =>
      ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹) (μ : MeasureTheory.Measure _) := by
  exact (continuous_resolvent_kernel hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Every weight in `eqn::set_K` of arXiv:1904.06562 is a probability integral of scalar
resolvents. The pointwise scalar formula is the interface for the later channel DPI proof. -/
theorem WeightFunction.probability_integral_resolvent (kappa : WeightFunction) :
    ∃ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ x > 0, kappa.toFun x = ∫ (lambda : Set.Icc (0 : ℝ) 1),
        ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹ ∂(μ : MeasureTheory.Measure _) := by
  let g : PH → ℝ := fun t => kappa.toFun t
  let f : PH → ℝ := fun t => kappa.toFun (t : ℝ)⁻¹
  have hganti : OperatorAntitone (extendPH g) := by
    intro n
    apply matrixAntitone_congr_on (kappa.operatorAntitone n)
    intro x hx
    rw [extendPH_of_pos g ⟨x, hx⟩]
  have hfmem : f ∈ normalizedPositiveOM := by
    refine ⟨fun t => kappa.positive (inv_pos.mpr t.property), ?_, ?_⟩
    · have hfg : fInv g = f := by
        funext t
        rfl
      rw [← hfg]
      exact operatorMonotone_fInv_of_antitone hganti
    · change kappa.toFun (1 : ℝ)⁻¹ = 1
      simpa only [inv_one] using kappa.normalized
  obtain ⟨μ, hμ⟩ := normalizedPositiveOM_probability_integral hfmem
  refine ⟨μ, fun x hx => ?_⟩
  calc
    kappa.toFun x = f ⟨x⁻¹, inv_pos.mpr hx⟩ := by simp only [f, inv_inv]
    _ = ∫ (lambda : Set.Icc (0 : ℝ) 1), x⁻¹ /
        ((lambda : ℝ) + (1 - (lambda : ℝ)) * x⁻¹) ∂(μ : MeasureTheory.Measure _) := hμ _
    _ = ∫ (lambda : Set.Icc (0 : ℝ) 1),
        ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹ ∂(μ : MeasureTheory.Measure _) := by
      apply integral_congr_ae
      filter_upwards with lambda
      exact extremeOM_inv_eq_resolvent lambda.property hx

/-- A point mass regarded as a probability measure on the kernel parameter interval. -/
noncomputable def probabilityDirac (lambda : Set.Icc (0 : ℝ) 1) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  (Measure.dirac lambda).toProbabilityMeasure

/-- The endpoint atom at zero produces the constant-one weight. -/
@[simp] theorem resolventIntegral_dirac_zero (x : ℝ) :
    ∫ (lambda : Set.Icc (0 : ℝ) 1),
      ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹
      ∂(probabilityDirac ⟨0, by norm_num⟩ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) = 1 := by
  simp [probabilityDirac]

/-- The endpoint atom at one produces the inverse weight. -/
@[simp] theorem resolventIntegral_dirac_one (x : ℝ) :
    ∫ (lambda : Set.Icc (0 : ℝ) 1),
      ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹
      ∂(probabilityDirac ⟨1, by norm_num⟩ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) = x⁻¹ := by
  simp [probabilityDirac]

/-- Finite Dirac mixtures also evaluate directly in the resolvent coordinates. -/
theorem resolventIntegral_finiteDiracMixture {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (z : ι → Set.Icc (0 : ℝ) 1)
    {x : ℝ} (hx : 0 < x) :
    ∫ (lambda : Set.Icc (0 : ℝ) 1),
      ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹
      ∂(finiteDiracMixture w hw hsum z : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) =
      ∑ i, w i * ((1 - (z i : ℝ)) + (z i : ℝ) * x)⁻¹ := by
  calc
    _ = ∫ (lambda : Set.Icc (0 : ℝ) 1),
        extremeOM (lambda : ℝ) ⟨x⁻¹, inv_pos.mpr hx⟩
        ∂(finiteDiracMixture w hw hsum z : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) := by
      apply integral_congr_ae
      filter_upwards with lambda
      exact (extremeOM_inv_eq_resolvent lambda.property hx).symm
    _ = ∑ i, w i * extremeOM (z i : ℝ) ⟨x⁻¹, inv_pos.mpr hx⟩ :=
      extremeOMIntegral_finiteDiracMixture w hw hsum z _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [extremeOM_inv_eq_resolvent (z i).property hx]

/-- Equal endpoint masses represent the largest-weight example
`kappaMax x = (1+x)/(2*x)` following `eqn::set_K` in arXiv:1904.06562. -/
noncomputable def kappaMaxMeasure : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  finiteDiracMixture ![(1 / 2 : ℝ), 1 / 2]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
    ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩]

theorem resolventIntegral_kappaMax {x : ℝ} (hx : 0 < x) :
    ∫ (lambda : Set.Icc (0 : ℝ) 1),
      ((1 - (lambda : ℝ)) + (lambda : ℝ) * x)⁻¹
      ∂(kappaMaxMeasure : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) = (1 + x) / (2 * x) := by
  unfold kappaMaxMeasure
  rw [resolventIntegral_finiteDiracMixture _ _ _ _ hx]
  norm_num [Fin.sum_univ_two]
  field_simp [hx.ne']
  ring

end Tensorization
