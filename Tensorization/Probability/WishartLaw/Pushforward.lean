module

public import Tensorization.Probability.WishartLaw.Coordinates
public import Tensorization.Probability.HaarGaussian.Dirichlet
public import Tensorization.Probability.HaarGaussian.HaarUnitary
public import Tensorization.Probability.HaarGaussian.UnitaryAction
public import Tensorization.RelativeEntropy.Complement

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder
open Tensorization Tensorization.HaarGaussian

noncomputable section

/-- Independent Dirichlet weights and uniformly distributed directions. -/
noncomputable def dirichletDirectionsMeasure (n D : ℕ) :
    Measure (ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n)) :=
  (dirichletMeasure n D).prod
    (Measure.pi fun _ : Fin (D + 1) => complexSphereMeasure n)

/-- The columns whose Gram matrix represents a complementary output. -/
noncomputable def weightedDirections {n D : ℕ}
    (q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n)) :
    Fin (D + 1) → CVector n :=
  fun i => Real.sqrt (q.1.1 i) • (q.2 i : CVector n)

/-- The density state obtained from weighted unit directions. -/
noncomputable def weightedGram {n D : ℕ}
    (q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n)) :
    DensityState (D + 1) := by
  refine ⟨gaussianGram (weightedDirections q), ?_, ?_⟩
  · rw [gaussianGram_eq_conjTranspose_mul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hnorm (i : Fin (D + 1)) : ‖(q.2 i : CVector n)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (q.2 i).property
  have htotal : totalSquaredLength (weightedDirections q) = 1 := by
    calc
      totalSquaredLength (weightedDirections q) =
          ∑ i, ‖Real.sqrt (q.1.1 i) • (q.2 i : CVector n)‖ ^ 2 := rfl
      _ = ∑ i, q.1.1 i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_smul, hnorm, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (q.1.2.1 i)]
      _ = 1 := q.1.2.2
  rw [trace_gaussianGram, htotal]
  norm_num

/-- Package a probability-simplex point and unitary family as a finite ensemble. -/
def randomDataOf {n D : ℕ} (p : ProbabilitySimplex (D + 1))
    (U : Fin (D + 1) → MatrixUnitary n) : RandomUnitaryData n where
  D := D + 1
  p := p.1
  p_nonneg := p.2.1
  p_sum := p.2.2
  U := U

/-- The source law for random ensemble weights and unitaries. -/
noncomputable def randomUnitaryMeasure (n D : ℕ) :
    Measure (ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) :=
  (dirichletMeasure n D).prod (Measure.pi fun _ : Fin (D + 1) => unitaryHaar n)

/-- The source law after adjoining an independent uniform input vector. -/
noncomputable def randomUnitaryInputMeasure (n D : ℕ) :
    Measure ((ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) × CSphere n) :=
  (randomUnitaryMeasure n D).prod (complexSphereMeasure n)

noncomputable instance instIsProbabilityMeasureDirichletDirectionsMeasure
    (n D : ℕ) [NeZero n] : IsProbabilityMeasure (dirichletDirectionsMeasure n D) where
  measure_univ := by simp [dirichletDirectionsMeasure]

noncomputable instance instIsProbabilityMeasureRandomUnitaryMeasure
    (n D : ℕ) [NeZero n] : IsProbabilityMeasure (randomUnitaryMeasure n D) where
  measure_univ := by simp [randomUnitaryMeasure]

noncomputable instance instIsProbabilityMeasureRandomUnitaryInputMeasure
    (n D : ℕ) [NeZero n] : IsProbabilityMeasure (randomUnitaryInputMeasure n D) where
  measure_univ := by simp [randomUnitaryInputMeasure, randomUnitaryMeasure]

/-- Apply every random unitary to one fixed input vector. -/
def randomDirectionsFixedInput {n D : ℕ} (χ : CSphere n)
    (q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) :
    ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n) :=
  (q.1, fun i => unitarySphereAction (q.2 i) χ)

/-- The complementary Gram state for a fixed input. -/
noncomputable def randomComplementGramFixedInput {n D : ℕ} (χ : CSphere n)
    (q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) :
    DensityState (D + 1) :=
  weightedGram (randomDirectionsFixedInput χ q)

/-- The complementary Gram state with the input integrated independently. -/
noncomputable def randomComplementGram {n D : ℕ}
    (q : (ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) × CSphere n) :
    DensityState (D + 1) :=
  randomComplementGramFixedInput q.2 q.1

/-- The transpose-correct complementary output for a fixed input. -/
noncomputable def randomComplementOutputFixedInput {n D : ℕ} (χ : CSphere n)
    (q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) :
    DensityState (D + 1) :=
  densityStateTranspose (randomComplementGramFixedInput χ q)

/-- The transpose-correct complementary output with independent input. -/
noncomputable def randomComplementOutput {n D : ℕ}
    (q : (ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) × CSphere n) :
    DensityState (D + 1) :=
  randomComplementOutputFixedInput q.2 q.1

/-- The output matrix is precisely the matrix of weighted directions. -/
theorem outputMatrix_eq_weightedDirections {n D : ℕ}
    (p : ProbabilitySimplex (D + 1)) (U : Fin (D + 1) → MatrixUnitary n)
    (χ : CSphere n) :
    (randomDataOf p U).outputMatrix (WithLp.ofLp (χ : CVector n)) =
      columnsToMatrix (weightedDirections (p, fun i => unitarySphereAction (U i) χ)) := by
  ext a i
  simp [RandomUnitaryData.outputMatrix, randomDataOf, columnsToMatrix,
    weightedDirections, unitarySphereAction_apply, unitaryAction_apply]

/-- The complementary Gram matrix has the same conjugate-first orientation as `gaussianGram`. -/
theorem complementGram_eq_weightedGram {n D : ℕ}
    (p : ProbabilitySimplex (D + 1)) (U : Fin (D + 1) → MatrixUnitary n)
    (χ : CSphere n) :
    (randomDataOf p U).complementGram (WithLp.ofLp (χ : CVector n)) =
      (weightedGram (p, fun i => unitarySphereAction (U i) χ)).1 := by
  unfold RandomUnitaryData.complementGram
  rw [outputMatrix_eq_weightedDirections]
  exact (gaussianGram_eq_conjTranspose_mul _).symm

/-- The actual complementary channel output is the transpose of `weightedGram`. -/
theorem randomComplementOutput_apply {n D : ℕ}
    (p : ProbabilitySimplex (D + 1)) (U : Fin (D + 1) → MatrixUnitary n)
    (χ : CSphere n) :
    (randomDataOf p U).complementChannel.apply (vectorProjector (WithLp.ofLp (χ : CVector n))) =
      ((weightedGram (p, fun i => unitarySphereAction (U i) χ)).1)ᵀ := by
  rw [RandomUnitaryData.complementChannel_apply_vectorProjector,
    complementGram_eq_weightedGram]
  rfl

/-- Integrating a fiberwise-constant pushforward over a product gives the common target. -/
theorem map_prod_of_forall_map_eq {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → β → γ) (hf : Measurable (Function.uncurry f))
    (h : ∀ b, Measure.map (fun a => f a b) μ = τ) :
    Measure.map (Function.uncurry f) (μ.prod ν) = τ := by
  ext s hs
  rw [Measure.map_apply hf hs]
  calc
    (μ.prod ν) (Function.uncurry f ⁻¹' s) =
        ∫⁻ b, μ ((fun a => f a b) ⁻¹' s) ∂ν := by
      exact Measure.prod_apply_symm (hf hs)
    _ = ∫⁻ _b, τ s ∂ν := by
      apply lintegral_congr
      intro b
      have hfb : Measurable (fun a => f a b) :=
        hf.comp (measurable_id.prodMk measurable_const)
      rw [← Measure.map_apply hfb hs, h b]
    _ = τ s := by simp

/-- Measurability of weighted directions in the product coordinates. -/
theorem measurable_weightedDirections {n D : ℕ} :
    Measurable (weightedDirections (n := n) (D := D)) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n) =>
    Real.sqrt (q.1.1 i) • (q.2 i : CVector n))
  have hf : Continuous (fun q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n) =>
      Real.sqrt (q.1.1 i)) := Real.continuous_sqrt.comp
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  have hg : Continuous (fun q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n) =>
      (q.2 i : CVector n)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact (hf.smul hg).measurable

/-- Measurability of the weighted Gram density state. -/
theorem measurable_weightedGram {n D : ℕ} :
    Measurable (weightedGram (n := n) (D := D)) :=
  (measurable_gaussianGram.comp measurable_weightedDirections).subtype_mk

/-- Weighted polar data reconstruct the Gaussian columns up to their common radial scale. -/
theorem weightedDirections_gaussian {n D : ℕ} (z : GaussianColumnsNonzero n (D + 1)) :
    weightedDirections (normalizedSquaredLengths z.1, (columnPolar z).1) =
      fun i => (Real.sqrt (totalSquaredLength z.1))⁻¹ • z.1 i := by
  have hS : 0 < totalSquaredLength z.1 := totalSquaredLength_pos_of_nonzero z
  funext i
  have hzi : 0 < ‖z.1 i‖ := norm_pos_iff.mpr (z.2 i)
  have hsqrt : Real.sqrt ((normalizedSquaredLengths z.1).1 i) =
      ‖z.1 i‖ / Real.sqrt (totalSquaredLength z.1) := by
    rw [normalizedSquaredLengths_apply z.1 hS]
    have hsquare : ‖z.1 i‖ ^ 2 / totalSquaredLength z.1 =
        (‖z.1 i‖ / Real.sqrt (totalSquaredLength z.1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hS.le]
    rw [hsquare, Real.sqrt_sq (div_nonneg hzi.le (Real.sqrt_nonneg _))]
  change Real.sqrt ((normalizedSquaredLengths z.1).1 i) •
    (((homeomorphUnitSphereProd (CVector n) ⟨z.1 i, z.2 i⟩).1 : CSphere n) : CVector n) = _
  rw [homeomorphUnitSphereProd_apply_fst_coe, hsqrt, smul_smul]
  congr 1
  field_simp [hzi.ne', Real.sqrt_ne_zero'.mpr hS]

/-- The weighted Gram state is exactly the existing normalized Gaussian Gram state. -/
theorem weightedGram_gaussian {n D : ℕ} (z : GaussianColumnsNonzero n (D + 1)) :
    weightedGram (normalizedSquaredLengths z.1, (columnPolar z).1) =
      normalizedGaussianGram z := by
  have hS : 0 < totalSquaredLength z.1 := totalSquaredLength_pos_of_nonzero z
  apply Subtype.ext
  change gaussianGram (weightedDirections (normalizedSquaredLengths z.1, (columnPolar z).1)) =
    normalizedGramMatrix z.1
  rw [weightedDirections_gaussian]
  change gaussianGram ((Real.sqrt (totalSquaredLength z.1))⁻¹ • z.1) = normalizedGramMatrix z.1
  rw [gaussianGram_smul, normalizedGramMatrix]
  congr 1
  rw [← Complex.ofReal_inv]
  norm_cast
  rw [inv_pow, Real.sq_sqrt hS.le]

/-- The normalized-length/direction map is measurable on nonzero Gaussian columns. -/
theorem measurable_weights_directions {n D : ℕ} :
    Measurable (fun z : GaussianColumnsNonzero n (D + 1) =>
      (normalizedSquaredLengths z.1, (columnPolar z).1)) :=
  ((measurable_normalizedSquaredLengths n D).comp measurable_subtype_coe).prodMk
    (measurable_fst.comp (measurable_columnPolar n (D + 1)))

/-- Gaussian columns have the product law of Dirichlet weights and independent directions. -/
theorem gaussianColumns_map_weights_directions {n D : ℕ} (hn : 0 < n) :
    Measure.map (fun z : GaussianColumnsNonzero n (D + 1) =>
      (normalizedSquaredLengths z.1, (columnPolar z).1))
      (gaussianColumnsNonzeroMeasure n (D + 1)) = dirichletDirectionsMeasure n D := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let μ := gaussianColumnsNonzeroMeasure n (D + 1)
  have hdir : Measurable (fun z : GaussianColumnsNonzero n (D + 1) => (columnPolar z).1) :=
    measurable_fst.comp (measurable_columnPolar n (D + 1))
  have hlen : Measurable (fun z : GaussianColumnsNonzero n (D + 1) =>
      normalizedSquaredLengths z.1) :=
    (measurable_normalizedSquaredLengths n D).comp measurable_subtype_coe
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map
    hdir.aemeasurable hlen.aemeasurable).1
    (indepFun_columnDirections_normalizedSquaredLengths (N := n) (D := D) hn)
  rw [columnDirections_map hn,
    gaussianColumnsNonzeroMeasure_map_normalizedSquaredLengths hn] at hjoint
  change Measure.map (fun z : GaussianColumnsNonzero n (D + 1) =>
    (normalizedSquaredLengths z.1, (columnPolar z).1)) μ = _
  calc
    Measure.map (fun z : GaussianColumnsNonzero n (D + 1) =>
        (normalizedSquaredLengths z.1, (columnPolar z).1)) μ =
        Measure.map Prod.swap (Measure.map
          (fun z : GaussianColumnsNonzero n (D + 1) =>
            ((columnPolar z).1, normalizedSquaredLengths z.1)) μ) := by
      rw [Measure.map_map measurable_swap (hdir.prodMk hlen)]
      rfl
    _ = Measure.map Prod.swap
        ((Measure.pi fun _ : Fin (D + 1) => complexSphereMeasure n).prod
          (dirichletMeasure n D)) := by rw [hjoint]
    _ = dirichletDirectionsMeasure n D := by
      simpa only [dirichletDirectionsMeasure] using
        (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin (D + 1) =>
          complexSphereMeasure n) (ν := dirichletMeasure n D)).map_eq

/-- The Dirichlet-direction product pushes forward to normalized Gaussian Gram. -/
theorem weightedGram_map_dirichletDirections {n D : ℕ} (hn : 0 < n) :
    Measure.map weightedGram (dirichletDirectionsMeasure n D) =
      normalizedGaussianGramMeasure n D := by
  rw [← gaussianColumns_map_weights_directions hn,
    Measure.map_map measurable_weightedGram measurable_weights_directions]
  apply congrArg (fun f : GaussianColumnsNonzero n (D + 1) → DensityState (D + 1) =>
    Measure.map f (gaussianColumnsNonzeroMeasure n (D + 1)))
  funext z
  exact weightedGram_gaussian z

/-- Fixed-input direction transport is measurable. -/
theorem measurable_randomDirectionsFixedInput {n D : ℕ} (hn : 0 < n) (χ : CSphere n) :
    Measurable (randomDirectionsFixedInput (n := n) (D := D) χ) := by
  apply Measurable.prodMk measurable_fst
  apply Measurable.of_eval
  intro i
  exact (measurePreserving_unitarySphereAction hn χ).measurable.comp
    ((measurable_pi_apply i).comp measurable_snd)

/-- Joint measurability of the unitary action on a matrix unitary and a sphere point. -/
theorem measurable_unitarySphereAction_uncurried {n : ℕ} :
    Measurable (fun p : MatrixUnitary n × CSphere n => unitarySphereAction p.1 p.2) := by
  apply Continuous.measurable
  apply continuous_induced_rng.2
  change Continuous (fun p : MatrixUnitary n × CSphere n =>
    unitaryAction p.1 (p.2 : CVector n))
  simp only [unitaryAction_apply]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).comp
        (continuous_subtype_val.comp continuous_snd)))

/-- Measurability of the fixed-input complementary Gram state. -/
theorem measurable_randomComplementGramFixedInput {n D : ℕ} (hn : 0 < n) (χ : CSphere n) :
    Measurable (randomComplementGramFixedInput (n := n) (D := D) χ) :=
  measurable_weightedGram.comp (measurable_randomDirectionsFixedInput hn χ)

/-- Measurability of the complementary Gram state on the independent-input product. -/
theorem measurable_randomComplementGram {n D : ℕ} :
    Measurable (randomComplementGram (n := n) (D := D)) := by
  have hmeas : Measurable (fun q :
      (ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) × CSphere n =>
        (q.1.1, fun i => unitarySphereAction (q.1.2 i) q.2)) := by
    apply Measurable.prodMk (measurable_fst.comp measurable_fst)
    apply Measurable.of_eval
    intro i
    let g : ((ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)) × CSphere n) →
        MatrixUnitary n × CSphere n := fun q => (q.1.2 i, q.2)
    have hg : Measurable g := by
      apply Measurable.prodMk
      · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
      · exact measurable_snd
    change Measurable ((fun p : MatrixUnitary n × CSphere n =>
      unitarySphereAction p.1 p.2) ∘ g)
    exact (measurable_unitarySphereAction_uncurried (n := n)).comp hg
  exact measurable_weightedGram.comp hmeas

/-- Measurability of the fixed-input transpose-correct output. -/
theorem measurable_randomComplementOutputFixedInput {n D : ℕ} (hn : 0 < n) (χ : CSphere n) :
    Measurable (randomComplementOutputFixedInput (n := n) (D := D) χ) :=
  measurable_densityStateTranspose.comp (measurable_randomComplementGramFixedInput hn χ)

/-- Measurability of the independent-input transpose-correct output. -/
theorem measurable_randomComplementOutput {n D : ℕ} :
    Measurable (randomComplementOutput (n := n) (D := D)) :=
  measurable_densityStateTranspose.comp measurable_randomComplementGram

/-- Independent Haar unitaries applied to a fixed input have the spherical product law. -/
theorem randomDirectionsFixedInput_map {n D : ℕ} (hn : 0 < n) (χ : CSphere n) :
    Measure.map (randomDirectionsFixedInput χ) (randomUnitaryMeasure n D) =
      dirichletDirectionsMeasure n D := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hU : MeasurePreserving
      (fun (U : Fin (D + 1) → MatrixUnitary n) (i : Fin (D + 1)) =>
        unitarySphereAction (U i) χ)
      (Measure.pi fun _ : Fin (D + 1) => unitaryHaar n)
      (Measure.pi fun _ : Fin (D + 1) => complexSphereMeasure n) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_unitarySphereAction hn χ
  have hprod := (MeasurePreserving.id (dirichletMeasure n D)).prod hU
  change Measure.map (Prod.map id (fun (U : Fin (D + 1) → MatrixUnitary n)
    (i : Fin (D + 1)) => unitarySphereAction (U i) χ))
    ((dirichletMeasure n D).prod (Measure.pi fun _ : Fin (D + 1) => unitaryHaar n)) =
      (dirichletMeasure n D).prod (Measure.pi fun _ : Fin (D + 1) => complexSphereMeasure n)
  simpa only [Prod.map, id_eq] using hprod.map_eq

/-- The fixed-input complementary Gram law is independent of the chosen input vector. -/
theorem randomComplementGramFixedInput_map {n D : ℕ} (hn : 0 < n) (χ : CSphere n) :
    Measure.map (randomComplementGramFixedInput χ) (randomUnitaryMeasure n D) =
      normalizedGaussianGramMeasure n D := by
  rw [← weightedGram_map_dirichletDirections hn, ← randomDirectionsFixedInput_map hn χ,
    Measure.map_map measurable_weightedGram (measurable_randomDirectionsFixedInput hn χ)]
  rfl

/-- The independent-input complementary Gram law is normalized Gaussian Gram. -/
theorem randomComplementGram_map {n D : ℕ} (hn : 0 < n) :
    Measure.map randomComplementGram (randomUnitaryInputMeasure n D) =
      normalizedGaussianGramMeasure n D := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let f := fun (q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n))
    (χ : CSphere n) => randomComplementGramFixedInput χ q
  have hf : Measurable (Function.uncurry f) := measurable_randomComplementGram
  have h := map_prod_of_forall_map_eq (randomUnitaryMeasure n D) (complexSphereMeasure n)
    (normalizedGaussianGramMeasure n D) f hf
    (fun χ => randomComplementGramFixedInput_map hn χ)
  change Measure.map (Function.uncurry f)
    ((randomUnitaryMeasure n D).prod (complexSphereMeasure n)) =
      normalizedGaussianGramMeasure n D
  exact h

end

end Tensorization.WishartLaw
