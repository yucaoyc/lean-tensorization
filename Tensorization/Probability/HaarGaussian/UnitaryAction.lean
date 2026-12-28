module

public import Tensorization.Probability.HaarGaussian.UniformSphere
public import Tensorization.Probability.HaarGaussian.HaarUnitary
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise

noncomputable section

noncomputable def unitaryAction {N : ℕ} (U : MatrixUnitary N) :
    CVector N ≃ₗᵢ[ℂ] CVector N :=
  let e := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
  let A := e (U : CMatrix N)
  let B := e (star (U : CMatrix N))
  have hU : A ∈ unitary (CVector N →L[ℂ] CVector N) := by
    constructor
    · change star A * A = 1
      dsimp [A]
      rw [← map_star, ← map_mul, U.property.1, map_one]
    · change A * star A = 1
      dsimp [A]
      rw [← map_star, ← map_mul, U.property.2, map_one]
  { toLinearEquiv :=
      { toFun := A
        invFun := B
        map_add' := A.map_add
        map_smul' := A.map_smul
        left_inv := fun χ => by
          change B (A χ) = χ
          calc
            B (A χ) = (B * A) χ := rfl
            _ = e (star (U : CMatrix N) * (U : CMatrix N)) χ := by rw [map_mul]
            _ = χ := by rw [U.property.1, map_one, one_apply_eq_self]
        right_inv := fun χ => by
          change A (B χ) = χ
          calc
            A (B χ) = (A * B) χ := rfl
            _ = e ((U : CMatrix N) * star (U : CMatrix N)) χ := by rw [map_mul]
            _ = χ := by rw [U.property.2, map_one, one_apply_eq_self] }
    norm_map' := fun χ => ContinuousLinearMap.norm_map_of_mem_unitary hU χ }

@[simp]
theorem unitaryAction_apply {N : ℕ} (U : MatrixUnitary N) (χ : CVector N) :
    unitaryAction U χ = WithLp.toLp 2 ((U : CMatrix N).mulVec (WithLp.ofLp χ)) := by
  change (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (U : CMatrix N)) χ = _
  simpa only [WithLp.toLp_ofLp] using
    (Matrix.toEuclideanCLM_toLp (n := Fin N) (𝕜 := ℂ) (U : CMatrix N) (WithLp.ofLp χ))

@[simp]
theorem unitaryAction_symm_apply {N : ℕ} (U : MatrixUnitary N) (χ : CVector N) :
    (unitaryAction U).symm χ =
      WithLp.toLp 2 ((star (U : CMatrix N)).mulVec (WithLp.ofLp χ)) := by
  change (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (star (U : CMatrix N))) χ = _
  simpa only [WithLp.toLp_ofLp] using
    (Matrix.toEuclideanCLM_toLp (n := Fin N) (𝕜 := ℂ) (star (U : CMatrix N)) (WithLp.ofLp χ))

theorem unitaryAction_inner {N : ℕ} (U : MatrixUnitary N) (χ θ : CVector N) :
    ⟪unitaryAction U χ, unitaryAction U θ⟫_ℂ = ⟪χ, θ⟫_ℂ :=
  (unitaryAction U).inner_map_map χ θ

@[simp]
theorem unitaryAction_norm {N : ℕ} (U : MatrixUnitary N) (χ : CVector N) :
    ‖unitaryAction U χ‖ = ‖χ‖ :=
  (unitaryAction U).norm_map χ

noncomputable def unitaryRealAction {N : ℕ} (U : MatrixUnitary N) :
    CVector N ≃ₗᵢ[ℝ] CVector N where
  toLinearEquiv := (unitaryAction U).toLinearEquiv.restrictScalars ℝ
  norm_map' := (unitaryAction U).norm_map

@[simp]
theorem unitaryRealAction_apply {N : ℕ} (U : MatrixUnitary N) (χ : CVector N) :
    unitaryRealAction U χ = WithLp.toLp 2 ((U : CMatrix N).mulVec (WithLp.ofLp χ)) :=
  unitaryAction_apply U χ

@[simp]
theorem unitaryRealAction_symm_apply {N : ℕ} (U : MatrixUnitary N) (χ : CVector N) :
    (unitaryRealAction U).symm χ =
      WithLp.toLp 2 ((star (U : CMatrix N)).mulVec (WithLp.ofLp χ)) :=
  unitaryAction_symm_apply U χ

@[simp]
theorem unitaryRealAction_norm {N : ℕ} (U : MatrixUnitary N) (χ : CVector N) :
    ‖unitaryRealAction U χ‖ = ‖χ‖ :=
  (unitaryRealAction U).norm_map χ

noncomputable def linearIsometrySphereAction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] E) : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 where
  toFun χ := ⟨e χ, by
    rw [Metric.mem_sphere, dist_zero_right, e.norm_map]
    simpa only [Metric.mem_sphere, dist_zero_right] using χ.property⟩
  invFun χ := ⟨e.symm χ, by
    rw [Metric.mem_sphere, dist_zero_right, e.symm.norm_map]
    simpa only [Metric.mem_sphere, dist_zero_right] using χ.property⟩
  left_inv χ := Subtype.ext (e.symm_apply_apply χ)
  right_inv χ := Subtype.ext (e.apply_symm_apply χ)
  measurable_toFun := (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

@[simp]
theorem linearIsometrySphereAction_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] E) (χ : Metric.sphere (0 : E) 1) :
    ((linearIsometrySphereAction e χ : Metric.sphere (0 : E) 1) : E) = e χ :=
  rfl

@[simp]
theorem linearIsometrySphereAction_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] E) (χ : Metric.sphere (0 : E) 1) :
    (((linearIsometrySphereAction e).symm χ : Metric.sphere (0 : E) 1) : E) = e.symm χ :=
  rfl

noncomputable def unitarySphereAction {N : ℕ} (U : MatrixUnitary N) :
    CSphere N ≃ᵐ CSphere N :=
  linearIsometrySphereAction (unitaryRealAction U)

@[simp]
theorem unitarySphereAction_apply {N : ℕ} (U : MatrixUnitary N) (χ : CSphere N) :
    ((unitarySphereAction U χ : CSphere N) : CVector N) = unitaryAction U χ :=
  rfl

theorem cone_preimage_linearIsometrySphereAction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] E) (s : Set (Metric.sphere (0 : E) 1)) :
    Set.Ioo (0 : ℝ) 1 • ((↑) '' (linearIsometrySphereAction e ⁻¹' s)) =
      e ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨χ, hχ, rfl⟩, rfl⟩
    refine ⟨r, hr, e (χ : E), ⟨linearIsometrySphereAction e χ, hχ, rfl⟩, ?_⟩
    exact (map_smul e r (χ : E)).symm
  · rintro ⟨r, hr, _, ⟨χ, hχ, rfl⟩, hx⟩
    refine ⟨r, hr, (((linearIsometrySphereAction e).symm χ : Metric.sphere (0 : E) 1) : E),
      ⟨(linearIsometrySphereAction e).symm χ, ?_, rfl⟩, ?_⟩
    · simpa using hχ
    · apply e.injective
      simp only [linearIsometrySphereAction_symm_apply, map_smul, e.apply_symm_apply, hx]

theorem measurePreserving_sphereSurface {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (linearIsometrySphereAction e) (sphereSurface E) (sphereSurface E) := by
  refine ⟨(linearIsometrySphereAction e).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (linearIsometrySphereAction e).measurable hs]
  change (volume : Measure E).toSphere (linearIsometrySphereAction e ⁻¹' s) =
    (volume : Measure E).toSphere s
  rw [Measure.toSphere_apply' _ ((linearIsometrySphereAction e).measurable hs),
    Measure.toSphere_apply' _ hs, cone_preimage_linearIsometrySphereAction]
  congr 1
  exact (LinearIsometryEquiv.measurePreserving e).measure_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding _

noncomputable instance instIsFiniteMeasureSphereProbability (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : IsFiniteMeasure (sphereProbability E) where
  measure_univ_lt_top := by
    by_cases h : sphereSurface E Set.univ = 0
    · have hμ : sphereSurface E = 0 := Measure.measure_univ_eq_zero.mp h
      simp [sphereProbability, hμ]
    · rw [sphereProbability, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h)) (sphereSurface_univ_lt_top E)

noncomputable instance instIsOpenPosMeasureSphereProbability (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure.IsOpenPosMeasure (sphereProbability E) where
  open_pos s hs hne := by
    have hsurface : Measure.IsOpenPosMeasure (sphereSurface E) := by
      unfold sphereSurface
      infer_instance
    rw [sphereProbability, smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ne_of_lt (sphereSurface_univ_lt_top E)))
      (hs.measure_ne_zero (sphereSurface E) hne)

theorem measurePreserving_unitarySphereAction_fixed {N : ℕ} (U : MatrixUnitary N) :
    MeasurePreserving (unitarySphereAction U)
      (complexSphereMeasure N) (complexSphereMeasure N) := by
  simpa only [unitarySphereAction, sphereProbability] using
    (measurePreserving_sphereSurface (unitaryRealAction U)).smul_measure
      (sphereSurface (CVector N) Set.univ)⁻¹

private noncomputable def unitaryOfLinearIsometry {N : ℕ}
    (e : CVector N ≃ₗᵢ[ℂ] CVector N) : MatrixUnitary N :=
  ⟨LinearMap.toMatrix (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin N) ℂ).toBasis e.toLinearMap,
    LinearIsometryEquiv.toMatrix_mem_unitaryGroup e
      (EuclideanSpace.basisFun (Fin N) ℂ) (EuclideanSpace.basisFun (Fin N) ℂ)⟩

@[simp]
private theorem unitaryAction_unitaryOfLinearIsometry {N : ℕ}
    (e : CVector N ≃ₗᵢ[ℂ] CVector N) (χ : CVector N) :
    unitaryAction (unitaryOfLinearIsometry e) χ = e χ := by
  rw [unitaryAction_apply]
  apply WithLp.ofLp_injective 2
  exact LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin N) ℂ).toBasis e.toLinearMap χ

private theorem exists_orthonormalBasis_eq {N : ℕ} (χ : CSphere N) (i : Fin N) :
    ∃ b : OrthonormalBasis (Fin N) ℂ (CVector N), b i = (χ : CVector N) := by
  have hχ : ‖(χ : CVector N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using χ.property
  let v : Fin N → CVector N := fun _ => (χ : CVector N)
  have hv : Orthonormal ℂ (({i} : Set (Fin N)).domRestrict v) := by
    rw [orthonormal_subsingleton_iff]
    intro j
    exact hχ
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb i (by simp)⟩

private theorem exists_unitaryAction_eq_basis {N : ℕ} (χ : CSphere N) (i : Fin N) :
    ∃ U : MatrixUnitary N,
      unitaryAction U (χ : CVector N) = EuclideanSpace.basisFun (Fin N) ℂ i := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq χ i
  let e := b.equiv (EuclideanSpace.basisFun (Fin N) ℂ) (Equiv.refl (Fin N))
  refine ⟨unitaryOfLinearIsometry e, ?_⟩
  rw [unitaryAction_unitaryOfLinearIsometry]
  change e (χ : CVector N) = _
  rw [← hb]
  exact b.equiv_apply_basis (EuclideanSpace.basisFun (Fin N) ℂ) (Equiv.refl (Fin N)) i

theorem exists_unitarySphereAction_eq {N : ℕ} (χ θ : CSphere N) :
    ∃ U : MatrixUnitary N, unitarySphereAction U χ = θ := by
  cases N with
  | zero =>
      have hχ : ‖(χ : CVector 0)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using χ.property
      have hzero : (χ : CVector 0) = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero] at hχ
      exact (zero_ne_one hχ).elim
  | succ N =>
      let i : Fin (N + 1) := 0
      obtain ⟨U, hU⟩ := exists_unitaryAction_eq_basis χ i
      obtain ⟨V, hV⟩ := exists_unitaryAction_eq_basis θ i
      let e := (unitaryAction U).trans (unitaryAction V).symm
      refine ⟨unitaryOfLinearIsometry e, Subtype.ext ?_⟩
      change unitaryAction (unitaryOfLinearIsometry e) (χ : CVector (N + 1)) =
        (θ : CVector (N + 1))
      rw [unitaryAction_unitaryOfLinearIsometry]
      change (unitaryAction V).symm (unitaryAction U (χ : CVector (N + 1))) =
        (θ : CVector (N + 1))
      rw [hU, ← hV]
      exact (unitaryAction V).symm_apply_apply (θ : CVector (N + 1))

@[simp]
theorem unitarySphereAction_mul {N : ℕ} (U V : MatrixUnitary N) (χ : CSphere N) :
    unitarySphereAction (U * V) χ = unitarySphereAction U (unitarySphereAction V χ) := by
  apply Subtype.ext
  simp only [unitarySphereAction_apply, unitaryAction_apply, Matrix.mulVec_mulVec]
  rfl

private theorem continuous_unitaryAction {N : ℕ} :
    Continuous (fun p : MatrixUnitary N × CVector N => unitaryAction p.1 p.2) := by
  simp only [unitaryAction_apply]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N => ℂ)).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 (fun _ : Fin N => ℂ)).comp continuous_snd))

private theorem continuous_unitarySphereAction {N : ℕ} :
    Continuous (fun p : MatrixUnitary N × CSphere N => unitarySphereAction p.1 p.2) := by
  apply continuous_induced_rng.2
  change Continuous (fun p : MatrixUnitary N × CSphere N => unitaryAction p.1 (p.2 : CVector N))
  exact Continuous.comp
    (g := fun q : MatrixUnitary N × CVector N => unitaryAction q.1 q.2)
    (f := fun p : MatrixUnitary N × CSphere N => (p.1, (p.2 : CVector N)))
    continuous_unitaryAction
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private theorem measurable_unitarySphereAction_apply {N : ℕ} (χ : CSphere N) :
    Measurable (fun U : MatrixUnitary N => unitarySphereAction U χ) := by
  apply Continuous.measurable
  apply continuous_induced_rng.2
  change Continuous (fun U : MatrixUnitary N => unitaryAction U (χ : CVector N))
  exact Continuous.comp
    (g := fun q : MatrixUnitary N × CVector N => unitaryAction q.1 q.2)
    (f := fun U : MatrixUnitary N => (U, (χ : CVector N)))
    continuous_unitaryAction (continuous_id.prodMk continuous_const)

private theorem unitarySphereLaw_independent {N : ℕ} (χ θ : CSphere N) :
    Measure.map (fun U : MatrixUnitary N => unitarySphereAction U χ) (unitaryHaar N) =
      Measure.map (fun U : MatrixUnitary N => unitarySphereAction U θ) (unitaryHaar N) := by
  obtain ⟨V, hV⟩ := exists_unitarySphereAction_eq χ θ
  calc
    Measure.map (fun U : MatrixUnitary N => unitarySphereAction U χ) (unitaryHaar N) =
        Measure.map (fun U : MatrixUnitary N => unitarySphereAction U χ)
          (Measure.map (· * V) (unitaryHaar N)) := by rw [unitaryHaar_map_mul_right]
    _ = Measure.map ((fun U : MatrixUnitary N => unitarySphereAction U χ) ∘ (· * V))
          (unitaryHaar N) := by
        rw [Measure.map_map (measurable_unitarySphereAction_apply χ) (measurable_mul_const V)]
    _ = Measure.map (fun U : MatrixUnitary N => unitarySphereAction U θ) (unitaryHaar N) := by
        congr 1
        funext U
        exact (unitarySphereAction_mul U V χ).trans (congrArg (unitarySphereAction U) hV)

theorem measurePreserving_unitarySphereAction {N : ℕ} (hN : 0 < N)
    (χ : CSphere N) :
    MeasurePreserving (fun U : MatrixUnitary N => unitarySphereAction U χ)
      (unitaryHaar N) (complexSphereMeasure N) := by
  refine ⟨measurable_unitarySphereAction_apply χ, ?_⟩
  ext s hs
  have hone : (1 : CSphere N → ℝ≥0∞) = (fun _ => 1) := by
    funext θ
    exact Pi.one_apply θ
  have hmeas : Measurable (fun p : CSphere N × MatrixUnitary N =>
      s.indicator (fun _ => (1 : ℝ≥0∞)) (unitarySphereAction p.2 p.1)) := by
    refine (measurable_const.indicator hs).comp ?_
    exact (Continuous.comp
      (g := fun p : MatrixUnitary N × CSphere N => unitarySphereAction p.1 p.2)
      (f := fun p : CSphere N × MatrixUnitary N => (p.2, p.1))
      continuous_unitarySphereAction continuous_swap).measurable
  calc
    Measure.map (fun U : MatrixUnitary N => unitarySphereAction U χ) (unitaryHaar N) s =
        ∫⁻ _θ : CSphere N,
          Measure.map (fun U : MatrixUnitary N => unitarySphereAction U χ)
            (unitaryHaar N) s ∂complexSphereMeasure N := by
      rw [lintegral_const, complexSphereMeasure_univ hN, mul_one]
    _ = ∫⁻ θ : CSphere N,
          Measure.map (fun U : MatrixUnitary N => unitarySphereAction U θ)
            (unitaryHaar N) s ∂complexSphereMeasure N := by
      apply lintegral_congr
      intro θ
      rw [unitarySphereLaw_independent χ θ]
    _ = ∫⁻ θ : CSphere N, ∫⁻ U : MatrixUnitary N,
          s.indicator (fun _ => (1 : ℝ≥0∞)) (unitarySphereAction U θ)
            ∂unitaryHaar N ∂complexSphereMeasure N := by
      apply lintegral_congr
      intro θ
      rw [← lintegral_indicator_one hs]
      simpa only [← hone] using
        (lintegral_map (μ := unitaryHaar N)
          (f := s.indicator (1 : CSphere N → ℝ≥0∞))
          (measurable_const.indicator hs) (measurable_unitarySphereAction_apply θ))
    _ = ∫⁻ U : MatrixUnitary N, ∫⁻ θ : CSphere N,
          s.indicator (fun _ => (1 : ℝ≥0∞)) (unitarySphereAction U θ)
            ∂complexSphereMeasure N ∂unitaryHaar N := by
      exact lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ _U : MatrixUnitary N, complexSphereMeasure N s ∂unitaryHaar N := by
      apply lintegral_congr
      intro U
      rw [(measurePreserving_unitarySphereAction_fixed U).lintegral_comp
        (measurable_const.indicator hs)]
      simpa only [← hone] using
        (lintegral_indicator_one (μ := complexSphereMeasure N) hs)
    _ = complexSphereMeasure N s := by
      rw [lintegral_const, unitaryHaar_univ, mul_one]

theorem measurePreserving_unitaryAction_normalizedVector {N : ℕ} (hN : 0 < N)
    (χ : NormalizedVector N) :
    MeasurePreserving
      (fun U : MatrixUnitary N =>
        (normalizedVectorEquiv N).symm
          (unitarySphereAction U (normalizedVectorEquiv N χ)))
      (unitaryHaar N)
      (Measure.map (normalizedVectorEquiv N).symm (complexSphereMeasure N)) := by
  have h := measurePreserving_unitarySphereAction hN (normalizedVectorEquiv N χ)
  refine ⟨(normalizedVectorEquiv N).symm.measurable.comp h.measurable, ?_⟩
  change Measure.map ((normalizedVectorEquiv N).symm ∘
    (fun U : MatrixUnitary N => unitarySphereAction U (normalizedVectorEquiv N χ)))
      (unitaryHaar N) = Measure.map (normalizedVectorEquiv N).symm (complexSphereMeasure N)
  rw [← Measure.map_map (normalizedVectorEquiv N).symm.measurable h.measurable, h.map_eq]

end

end Tensorization.HaarGaussian
