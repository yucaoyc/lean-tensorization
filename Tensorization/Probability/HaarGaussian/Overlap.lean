module

public import Tensorization.Probability.HaarGaussian.Dirichlet
public import Tensorization.Probability.HaarGaussian.UnitaryAction
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace ClosedSubmodule Pointwise

noncomputable section

noncomputable def overlap {N : ℕ} (ψ θ : CSphere N) : ℂ :=
  ⟪(ψ : CVector N), (θ : CVector N)⟫_ℂ

noncomputable def standardSphere (n : ℕ) : CSphere (n + 1) :=
  ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℂ 0, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).orthonormal.norm_eq_one 0⟩

theorem measurable_overlap {N : ℕ} (ψ : CSphere N) :
    Measurable (overlap ψ) := by
  unfold overlap
  fun_prop

theorem overlap_standardSphere {n : ℕ} (θ : CSphere (n + 1)) :
    overlap (standardSphere n) θ = WithLp.ofLp (θ : CVector (n + 1)) 0 := by
  change ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℂ 0,
    (θ : CVector (n + 1))⟫_ℂ = _
  exact EuclideanSpace.basisFun_inner (Fin (n + 1)) ℂ (θ : CVector (n + 1)) 0

theorem overlap_unitarySphereAction {N : ℕ} (U : MatrixUnitary N) (ψ θ : CSphere N) :
    overlap (unitarySphereAction U ψ) (unitarySphereAction U θ) = overlap ψ θ := by
  exact unitaryAction_inner U (ψ : CVector N) (θ : CVector N)

theorem norm_overlap_le_one {N : ℕ} (ψ θ : CSphere N) : ‖overlap ψ θ‖ ≤ 1 := by
  have hψ : ‖(ψ : CVector N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ψ.property
  have hθ : ‖(θ : CVector N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  simpa only [overlap, hψ, hθ, mul_one] using
    (norm_inner_le_norm (𝕜 := ℂ) (ψ : CVector N) (θ : CVector N))

noncomputable def orthogonalComponent {N : ℕ} (ψ θ : CSphere N) :
    (ℂ ∙ (ψ : CVector N))ᗮ :=
  (ℂ ∙ (ψ : CVector N))ᗮ.orthogonalProjectionOnto (θ : CVector N)

theorem orthogonalComponent_coe {N : ℕ} (ψ θ : CSphere N) :
    ((orthogonalComponent ψ θ : (ℂ ∙ (ψ : CVector N))ᗮ) : CVector N) =
      (θ : CVector N) - overlap ψ θ • (ψ : CVector N) := by
  have hψ : ‖(ψ : CVector N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ψ.property
  have h := (ℂ ∙ (ψ : CVector N)).starProjection_add_starProjection_orthogonal
    (θ : CVector N)
  rw [Submodule.starProjection_unit_singleton ℂ hψ] at h
  change (ℂ ∙ (ψ : CVector N))ᗮ.starProjection (θ : CVector N) = _
  unfold overlap
  calc
    (ℂ ∙ (ψ : CVector N))ᗮ.starProjection (θ : CVector N) =
        (⟪(ψ : CVector N), (θ : CVector N)⟫_ℂ • (ψ : CVector N) +
          (ℂ ∙ (ψ : CVector N))ᗮ.starProjection (θ : CVector N)) -
          ⟪(ψ : CVector N), (θ : CVector N)⟫_ℂ • (ψ : CVector N) := by abel
    _ = _ := by rw [h]

theorem norm_orthogonalComponent_sq {N : ℕ} (ψ θ : CSphere N) :
    ‖orthogonalComponent ψ θ‖ ^ 2 = 1 - ‖overlap ψ θ‖ ^ 2 := by
  have hψ : ‖(ψ : CVector N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ψ.property
  have hθ : ‖(θ : CVector N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  have hparallel : ‖(ℂ ∙ (ψ : CVector N)).orthogonalProjectionOnto
      (θ : CVector N)‖ = ‖overlap ψ θ‖ := by
    change ‖(ℂ ∙ (ψ : CVector N)).starProjection (θ : CVector N)‖ = _
    rw [Submodule.starProjection_unit_singleton ℂ hψ, norm_smul, hψ, mul_one]
    rfl
  have h := Submodule.norm_sq_eq_add_norm_sq_projection (θ : CVector N)
    (ℂ ∙ (ψ : CVector N))
  rw [hθ, hparallel] at h
  change (1 : ℝ) ^ 2 = ‖overlap ψ θ‖ ^ 2 + ‖orthogonalComponent ψ θ‖ ^ 2 at h
  nlinarith

theorem norm_orthogonalComponent {N : ℕ} (ψ θ : CSphere N) :
    ‖orthogonalComponent ψ θ‖ = Real.sqrt (1 - ‖overlap ψ θ‖ ^ 2) := by
  rw [← norm_orthogonalComponent_sq ψ θ]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

theorem measurable_orthogonalComponent {N : ℕ} (ψ : CSphere N) :
    Measurable (orthogonalComponent ψ) := by
  exact (ℂ ∙ (ψ : CVector N))ᗮ.orthogonalProjectionOnto.continuous.measurable.comp
    measurable_subtype_coe

abbrev NondegenerateSphere {N : ℕ} (ψ : CSphere N) :=
  {θ : CSphere N // ‖overlap ψ θ‖ < 1}

noncomputable def orthogonalRemainder {N : ℕ} {ψ : CSphere N}
    (θ : NondegenerateSphere ψ) :
    Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1 := by
  let s : ℝ := Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2)
  have hs : 0 < s := by
    apply Real.sqrt_pos.2
    apply sub_pos.2
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 θ.2
  refine ⟨((s : ℂ)⁻¹ • orthogonalComponent ψ θ.1), ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_orthogonalComponent]
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  change s⁻¹ * s = 1
  exact inv_mul_cancel₀ hs.ne'

theorem orthogonalRemainder_coe {N : ℕ} {ψ : CSphere N} (θ : NondegenerateSphere ψ) :
    ((orthogonalRemainder θ : Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
      (ℂ ∙ (ψ : CVector N))ᗮ) =
      ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℝ) : ℂ)⁻¹ •
        orthogonalComponent ψ θ.1 := by
  unfold orthogonalRemainder
  rfl

theorem orthogonalRemainder_inner {N : ℕ} {ψ : CSphere N} (θ : NondegenerateSphere ψ) :
    ⟪(ψ : CVector N),
      (((orthogonalRemainder θ : Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
        (ℂ ∙ (ψ : CVector N))ᗮ) : CVector N)⟫_ℂ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (orthogonalRemainder θ).1.property

theorem measurable_orthogonalRemainder {N : ℕ} (ψ : CSphere N) :
    Measurable (orthogonalRemainder (ψ := ψ)) := by
  apply Measurable.subtype_mk
  have hs : Measurable (fun θ : NondegenerateSphere ψ =>
      (((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℝ) : ℂ)⁻¹)) := by
    apply Measurable.inv
    apply Measurable.complex_ofReal
    apply Real.continuous_sqrt.measurable.comp
    exact measurable_const.sub
      ((measurable_overlap ψ).comp measurable_subtype_coe |>.norm.pow_const 2)
  have hr : Measurable (fun θ : NondegenerateSphere ψ => orthogonalComponent ψ θ.1) :=
    (measurable_orthogonalComponent ψ).comp measurable_subtype_coe
  exact hs.smul hr

noncomputable def standardTailVector {n : ℕ} (x : CVector n) : CVector (n + 1) :=
  WithLp.toLp 2 (fun k : Fin (n + 1) =>
    Fin.cases 0 (fun j : Fin n => WithLp.ofLp x j) k)

@[simp] theorem standardTailVector_zero {n : ℕ} (x : CVector n) :
    WithLp.ofLp (standardTailVector x) 0 = 0 := rfl

@[simp] theorem standardTailVector_succ {n : ℕ} (x : CVector n) (j : Fin n) :
    WithLp.ofLp (standardTailVector x) j.succ = WithLp.ofLp x j := rfl

theorem standardTailVector_add {n : ℕ} (x y : CVector n) :
    standardTailVector (x + y) = standardTailVector x + standardTailVector y := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem standardTailVector_smul {n : ℕ} (c : ℂ) (x : CVector n) :
    standardTailVector (c • x) = c • standardTailVector x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem standardTailVector_mem {n : ℕ} (x : CVector n) :
    standardTailVector x ∈ (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  change ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℂ 0, standardTailVector x⟫_ℂ = 0
  rw [EuclideanSpace.basisFun_inner]
  exact standardTailVector_zero x

theorem norm_standardTailVector {n : ℕ} (x : CVector n) :
    ‖standardTailVector x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ]

noncomputable def standardOrthogonalEquiv (n : ℕ) :
    CVector n ≃ₗᵢ[ℂ] (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ where
  toLinearEquiv :=
    { toFun := fun x => ⟨standardTailVector x, standardTailVector_mem x⟩
      invFun := fun y => WithLp.toLp 2 (fun j : Fin n =>
        WithLp.ofLp (y : CVector (n + 1)) j.succ)
      map_add' := fun x y => Subtype.ext (standardTailVector_add x y)
      map_smul' := fun c x => Subtype.ext (standardTailVector_smul c x)
      left_inv := fun x => by
        apply WithLp.ofLp_injective 2
        funext j
        rfl
      right_inv := fun y => by
        apply Subtype.ext
        change standardTailVector (WithLp.toLp 2 (fun j : Fin n =>
          WithLp.ofLp (y : CVector (n + 1)) j.succ)) = (y : CVector (n + 1))
        apply WithLp.ofLp_injective 2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [standardTailVector_zero]
          have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
          change ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℂ 0,
            (y : CVector (n + 1))⟫_ℂ = 0 at hy
          have hy0 : WithLp.ofLp (y : CVector (n + 1)) 0 = 0 := by
            simpa only [EuclideanSpace.basisFun_inner] using hy
          exact hy0.symm
        · rfl }
  norm_map' := fun x => norm_standardTailVector x

@[simp] theorem standardOrthogonalEquiv_apply_zero {n : ℕ} (x : CVector n) :
    WithLp.ofLp ((standardOrthogonalEquiv n x : (ℂ ∙
      (standardSphere n : CVector (n + 1)))ᗮ) : CVector (n + 1)) 0 = 0 := rfl

@[simp] theorem standardOrthogonalEquiv_apply_succ {n : ℕ} (x : CVector n) (j : Fin n) :
    WithLp.ofLp ((standardOrthogonalEquiv n x : (ℂ ∙
      (standardSphere n : CVector (n + 1)))ᗮ) : CVector (n + 1)) j.succ =
      WithLp.ofLp x j := rfl

noncomputable def standardOrthogonalRealEquiv (n : ℕ) :
    CVector n ≃ₗᵢ[ℝ] (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ where
  toLinearEquiv := (standardOrthogonalEquiv n).toLinearEquiv.restrictScalars ℝ
  norm_map' := (standardOrthogonalEquiv n).norm_map

noncomputable def orthogonalUnitaryEquiv {n : ℕ} (U : MatrixUnitary (n + 1))
    (ψ : CSphere (n + 1))
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1))) :
    (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ ≃ₗᵢ[ℂ]
      (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := by
  have hspan : (ℂ ∙ (standardSphere n : CVector (n + 1))).map
      (unitaryAction U).toLinearMap = ℂ ∙ (ψ : CVector (n + 1)) := by
    rw [Submodule.map_span, Set.image_singleton]
    exact congrArg (fun v : CVector (n + 1) => ℂ ∙ v) hU
  have hcomp : (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ.map
      (unitaryAction U).toLinearMap = (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := by
    rw [Submodule.map_orthogonal_equiv, hspan]
  exact (LinearIsometryEquiv.submoduleMap
    (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ (unitaryAction U)).trans
      (LinearIsometryEquiv.ofEq _ _ hcomp)

noncomputable def orthogonalUnitaryRealEquiv {n : ℕ} (U : MatrixUnitary (n + 1))
    (ψ : CSphere (n + 1))
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1))) :
    (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ ≃ₗᵢ[ℝ]
      (ℂ ∙ (ψ : CVector (n + 1)))ᗮ where
  toLinearEquiv := (orthogonalUnitaryEquiv U ψ hU).toLinearEquiv.restrictScalars ℝ
  norm_map' := (orthogonalUnitaryEquiv U ψ hU).norm_map

noncomputable def linearIsometrySphereEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : F) 1 where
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

@[simp] theorem linearIsometrySphereEquiv_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (χ : Metric.sphere (0 : E) 1) :
    ((linearIsometrySphereEquiv e χ : Metric.sphere (0 : F) 1) : F) = e χ := rfl

@[simp] theorem linearIsometrySphereEquiv_symm_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (χ : Metric.sphere (0 : F) 1) :
    (((linearIsometrySphereEquiv e).symm χ : Metric.sphere (0 : E) 1) : E) = e.symm χ := rfl

noncomputable def orthogonalUnitarySphereEquiv {n : ℕ} (U : MatrixUnitary (n + 1))
    (ψ : CSphere (n + 1))
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1))) :
    Metric.sphere (0 : (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) 1 ≃ᵐ
      Metric.sphere (0 : (ℂ ∙ (ψ : CVector (n + 1)))ᗮ) 1 :=
  linearIsometrySphereEquiv (orthogonalUnitaryRealEquiv U ψ hU)

noncomputable def orthogonalTailEquiv (n : ℕ) (ψ : CSphere (n + 1)) :
    CVector n ≃ₗᵢ[ℂ] (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := by
  let U := Classical.choose (exists_unitarySphereAction_eq (standardSphere n) ψ)
  have hU : unitaryAction U (standardSphere n : CVector (n + 1)) =
      (ψ : CVector (n + 1)) := by
    simpa only [unitarySphereAction_apply] using congrArg
      (fun χ : CSphere (n + 1) => (χ : CVector (n + 1)))
      (Classical.choose_spec (exists_unitarySphereAction_eq (standardSphere n) ψ))
  exact (standardOrthogonalEquiv n).trans (orthogonalUnitaryEquiv U ψ hU)

noncomputable def orthogonalTailRealEquiv (n : ℕ) (ψ : CSphere (n + 1)) :
    CVector n ≃ₗᵢ[ℝ] (ℂ ∙ (ψ : CVector (n + 1)))ᗮ where
  toLinearEquiv := (orthogonalTailEquiv n ψ).toLinearEquiv.restrictScalars ℝ
  norm_map' := (orthogonalTailEquiv n ψ).norm_map

theorem nontrivial_orthogonalTail {n : ℕ} (hn : 0 < n) (ψ : CSphere (n + 1)) :
    Nontrivial (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := by
  let x : CVector n := EuclideanSpace.basisFun (Fin n) ℂ ⟨0, hn⟩
  have hx : x ≠ 0 := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.ne_zero _
  refine ⟨0, orthogonalTailEquiv n ψ x, ?_⟩
  intro h
  have hx' := congrArg (orthogonalTailEquiv n ψ).symm h
  exact hx (by simpa only [LinearIsometryEquiv.symm_apply_apply, map_zero] using hx'.symm)

theorem cone_preimage_linearIsometrySphereEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (s : Set (Metric.sphere (0 : F) 1)) :
    Set.Ioo (0 : ℝ) 1 • ((↑) '' (linearIsometrySphereEquiv e ⁻¹' s)) =
      e ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨χ, hχ, rfl⟩, rfl⟩
    refine ⟨r, hr, e (χ : E), ⟨linearIsometrySphereEquiv e χ, hχ, rfl⟩, ?_⟩
    exact (map_smul e r (χ : E)).symm
  · rintro ⟨r, hr, _, ⟨χ, hχ, rfl⟩, hx⟩
    refine ⟨r, hr, (((linearIsometrySphereEquiv e).symm χ :
      Metric.sphere (0 : E) 1) : E), ⟨(linearIsometrySphereEquiv e).symm χ, ?_, rfl⟩, ?_⟩
    · simpa using hχ
    · apply e.injective
      simp only [linearIsometrySphereEquiv_symm_apply, map_smul, e.apply_symm_apply, hx]

theorem measurePreserving_sphereSurface_equiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (linearIsometrySphereEquiv e) (sphereSurface E) (sphereSurface F) := by
  refine ⟨(linearIsometrySphereEquiv e).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (linearIsometrySphereEquiv e).measurable hs]
  change (volume : Measure E).toSphere (linearIsometrySphereEquiv e ⁻¹' s) =
    (volume : Measure F).toSphere s
  rw [Measure.toSphere_apply' _ ((linearIsometrySphereEquiv e).measurable hs),
    Measure.toSphere_apply' _ hs, cone_preimage_linearIsometrySphereEquiv]
  congr 1
  · exact_mod_cast e.toLinearEquiv.finrank_eq
  · exact (LinearIsometryEquiv.measurePreserving e).measure_preimage_emb
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding _

theorem measurePreserving_sphereProbability_equiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (linearIsometrySphereEquiv e) (sphereProbability E) (sphereProbability F) := by
  have hs := measurePreserving_sphereSurface_equiv e
  have hmass : sphereSurface E Set.univ = sphereSurface F Set.univ := by
    have h := congrArg (fun μ : Measure (Metric.sphere (0 : F) 1) => μ Set.univ) hs.map_eq
    simpa only [Measure.map_apply (linearIsometrySphereEquiv e).measurable MeasurableSet.univ,
      Set.preimage_univ] using h
  refine ⟨(linearIsometrySphereEquiv e).measurable, ?_⟩
  have h := (hs.smul_measure (sphereSurface E Set.univ)⁻¹).map_eq
  simpa only [sphereProbability, hmass] using h

theorem tensorFinEquiv_one_symm (N : ℕ) (i : Fin N) :
    tensorFinEquiv 1 N (Fin.cast (one_mul N).symm i) = (0, i) := by
  apply Prod.ext
  · apply Fin.ext
    change i.val / N = 0
    exact Nat.div_eq_of_lt i.isLt
  · apply Fin.ext
    change i.val % N = i.val
    exact Nat.mod_eq_of_lt i.isLt

noncomputable def oneMulVectorEquiv (N : ℕ) : CVector (1 * N) ≃ₗᵢ[ℂ] CVector N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (one_mul N))

noncomputable def oneMulRealEquiv (N : ℕ) : CVector (1 * N) ≃ₗᵢ[ℝ] CVector N where
  toLinearEquiv := (oneMulVectorEquiv N).toLinearEquiv.restrictScalars ℝ
  norm_map' := (oneMulVectorEquiv N).norm_map

noncomputable def columnsToVector {N : ℕ} (z : Fin N → CVector 1) : CVector N :=
  oneMulVectorEquiv N (columnsToGlobal (N := 1) (D := N) z)

noncomputable def vectorToColumns {N : ℕ} (x : CVector N) : Fin N → CVector 1 :=
  fun i => WithLp.toLp 2 (fun _ : Fin 1 => WithLp.ofLp x i)

@[simp] theorem columnsToVector_apply {N : ℕ} (z : Fin N → CVector 1) (i : Fin N) :
    WithLp.ofLp (columnsToVector z) i = WithLp.ofLp (z i) 0 := by
  change WithLp.ofLp (columnsToGlobal (N := 1) (D := N) z)
    (Fin.cast (one_mul N).symm i) = _
  rw [columnsToGlobal_apply, tensorFinEquiv_one_symm]

theorem measurable_columnsToVector (N : ℕ) : Measurable (columnsToVector (N := N)) :=
  (oneMulVectorEquiv N).continuous.measurable.comp (measurable_columnsToGlobal 1 N)

noncomputable def vectorColumnsEquiv (N : ℕ) : CVector N ≃ᵐ (Fin N → CVector 1) where
  toFun := vectorToColumns
  invFun := columnsToVector
  left_inv x := by
    apply WithLp.ofLp_injective 2
    funext i
    rw [columnsToVector_apply]
    rfl
  right_inv z := by
    funext i
    apply WithLp.ofLp_injective 2
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact columnsToVector_apply z i
  measurable_toFun := by
    change Measurable (vectorToColumns (N := N))
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun x : CVector N => WithLp.ofLp x i) :=
      (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin N → ℂ))
    exact (WithLp.measurable_toLp 2 (Fin 1 → ℂ)).comp
      (Measurable.of_eval fun _ => hi)
  measurable_invFun := measurable_columnsToVector N

@[simp] theorem vectorColumnsEquiv_apply {N : ℕ} (x : CVector N) :
    vectorColumnsEquiv N x = vectorToColumns x := rfl

@[simp] theorem vectorColumnsEquiv_symm_apply {N : ℕ} (z : Fin N → CVector 1) :
    (vectorColumnsEquiv N).symm z = columnsToVector z := rfl

theorem norm_columnsToVector_sq {N : ℕ} (z : Fin N → CVector 1) :
    ‖columnsToVector z‖ ^ 2 = totalSquaredLength z := by
  rw [columnsToVector, (oneMulVectorEquiv N).norm_map, norm_columnsToGlobal_sq]

theorem gaussianColumns_map_columnsToVector (N : ℕ) :
    Measure.map (columnsToVector (N := N)) (gaussianColumns 1 N) = complexGaussian N := by
  have hreal : Measure.map (oneMulRealEquiv N) (complexGaussian (1 * N)) =
      complexGaussian N :=
    letI : InnerProductSpace ℝ (CVector (1 * N)) := PiLp.innerProductSpace _
    letI : InnerProductSpace ℝ (CVector N) := PiLp.innerProductSpace _
    by simpa only [complexGaussian] using ProbabilityTheory.stdGaussian_map (oneMulRealEquiv N)
  have hequiv : (oneMulRealEquiv N : CVector (1 * N) → CVector N) =
      (oneMulVectorEquiv N : CVector (1 * N) → CVector N) := rfl
  rw [hequiv] at hreal
  change Measure.map (oneMulVectorEquiv N ∘ columnsToGlobal (N := 1) (D := N))
    (gaussianColumns 1 N) = _
  rw [← Measure.map_map (oneMulVectorEquiv N).continuous.measurable
    (measurable_columnsToGlobal 1 N), gaussianColumns_map_columnsToGlobal]
  exact hreal

theorem measurePreserving_unitaryAction_complexGaussian {N : ℕ} (U : MatrixUnitary N) :
    MeasurePreserving (unitaryRealAction U) (complexGaussian N) (complexGaussian N) :=
  letI : InnerProductSpace ℝ (CVector N) := PiLp.innerProductSpace _
  ⟨(unitaryRealAction U).continuous.measurable, by
    simpa only [complexGaussian] using ProbabilityTheory.stdGaussian_map (unitaryRealAction U)⟩

noncomputable def globalNonzero {N : ℕ} (hN : 0 < N) (z : GaussianColumnsNonzero 1 N) :
    ({0}ᶜ : Set (CVector N)) := by
  refine ⟨columnsToVector z.1, ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro hzero
  have hz : z.1 = vectorColumnsEquiv N 0 := by
    rw [← (vectorColumnsEquiv N).apply_symm_apply z.1]
    exact congrArg (vectorColumnsEquiv N) hzero
  have hezero : vectorColumnsEquiv N (0 : CVector N) = 0 := by
    rw [vectorColumnsEquiv_apply]
    funext i
    apply WithLp.ofLp_injective 2
    funext j
    rfl
  rw [hezero] at hz
  exact z.2 ⟨0, hN⟩ (congrFun hz ⟨0, hN⟩)

theorem measurable_globalNonzero {N : ℕ} (hN : 0 < N) :
    Measurable (globalNonzero hN) := by
  apply Measurable.subtype_mk
  exact (measurable_columnsToVector N).comp measurable_subtype_coe

theorem map_globalNonzero {N : ℕ} (hN : 0 < N) :
    Measure.map (globalNonzero hN) (gaussianColumnsNonzeroMeasure 1 N) =
      complexGaussianNonzero N := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_globalNonzero hN)]
  change Measure.map (columnsToVector ∘
    (Subtype.val : GaussianColumnsNonzero 1 N → Fin N → CVector 1))
      (gaussianColumnsNonzeroMeasure 1 N) = _
  rw [← Measure.map_map (measurable_columnsToVector N) measurable_subtype_coe,
    gaussianColumnsNonzeroMeasure_map_subtype_coe_eq zero_lt_one,
    gaussianColumns_map_columnsToVector, complexGaussianNonzero_map_subtype_coe_eq hN]

theorem map_complexDirection_globalNonzero {N : ℕ} (hN : 0 < N) :
    Measure.map (fun z : GaussianColumnsNonzero 1 N => complexDirection (globalNonzero hN z))
      (gaussianColumnsNonzeroMeasure 1 N) = complexSphereMeasure N := by
  change Measure.map (complexDirection ∘ globalNonzero hN)
    (gaussianColumnsNonzeroMeasure 1 N) = _
  rw [← Measure.map_map measurable_complexDirection (measurable_globalNonzero hN),
    map_globalNonzero hN, complexDirection_map hN]

noncomputable def tailColumns {n : ℕ} (z : GaussianColumnsNonzero 1 (n + 1)) :
    GaussianColumnsNonzero 1 n :=
  ⟨fun j => z.1 j.succ, fun j => z.2 j.succ⟩

noncomputable def firstTailNonzero {n : ℕ} (hn : 0 < n)
    (z : GaussianColumnsNonzero 1 (n + 1)) :
    ({0}ᶜ : Set (CVector 1)) × ({0}ᶜ : Set (CVector n)) :=
  (⟨z.1 0, z.2 0⟩, globalNonzero hn (tailColumns z))

theorem measurable_firstTailNonzero {n : ℕ} (hn : 0 < n) :
    Measurable (firstTailNonzero hn) := by
  have htail : Measurable (tailColumns (n := n)) := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply j.succ).comp measurable_subtype_coe
  apply Measurable.prodMk
  · exact ((measurable_pi_apply 0).comp measurable_subtype_coe).subtype_mk
  · exact (measurable_globalNonzero hn).comp htail

theorem firstTailNonzero_map {n : ℕ} (hn : 0 < n) :
    Measure.map (firstTailNonzero hn) (gaussianColumnsNonzeroMeasure 1 (n + 1)) =
      (complexGaussianNonzero 1).prod (complexGaussianNonzero n) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => CVector 1) 0
  let valPair : (({0}ᶜ : Set (CVector 1)) × ({0}ᶜ : Set (CVector n))) →
      CVector 1 × CVector n := Prod.map Subtype.val Subtype.val
  have hval : MeasurableEmbedding valPair :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).prodMap
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl)
  have he : Measure.map e (gaussianColumns 1 (n + 1)) =
      (complexGaussian 1).prod (gaussianColumns 1 n) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => complexGaussian 1) 0).map_eq
  apply hval.map_injective
  rw [Measure.map_map hval.measurable (measurable_firstTailNonzero hn)]
  change Measure.map (valPair ∘ firstTailNonzero hn)
      (gaussianColumnsNonzeroMeasure 1 (n + 1)) =
    Measure.map (Prod.map (Subtype.val : ({0}ᶜ : Set (CVector 1)) → CVector 1)
      (Subtype.val : ({0}ᶜ : Set (CVector n)) → CVector n))
        ((complexGaussianNonzero 1).prod (complexGaussianNonzero n))
  rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    complexGaussianNonzero_map_subtype_coe_eq zero_lt_one,
    complexGaussianNonzero_map_subtype_coe_eq hn]
  change Measure.map ((Prod.map id (columnsToVector (N := n))) ∘ e ∘
    (Subtype.val : GaussianColumnsNonzero 1 (n + 1) → Fin (n + 1) → CVector 1))
      (gaussianColumnsNonzeroMeasure 1 (n + 1)) = _
  calc
    Measure.map ((Prod.map id (columnsToVector (N := n))) ∘ e ∘
        (Subtype.val : GaussianColumnsNonzero 1 (n + 1) → Fin (n + 1) → CVector 1))
        (gaussianColumnsNonzeroMeasure 1 (n + 1)) =
        Measure.map (Prod.map id (columnsToVector (N := n)))
          (Measure.map e (Measure.map Subtype.val
            (gaussianColumnsNonzeroMeasure 1 (n + 1)))) := by
      rw [Measure.map_map e.measurable measurable_subtype_coe,
        Measure.map_map (measurable_id.prodMap (measurable_columnsToVector n))
          (e.measurable.comp measurable_subtype_coe)]
    _ = Measure.map (Prod.map id (columnsToVector (N := n)))
          ((complexGaussian 1).prod (gaussianColumns 1 n)) := by
      rw [gaussianColumnsNonzeroMeasure_map_subtype_coe_eq zero_lt_one, he]
    _ = (complexGaussian 1).prod (complexGaussian n) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_columnsToVector n),
        Measure.map_id, gaussianColumns_map_columnsToVector]

noncomputable def firstTailPolar {n : ℕ} (hn : 0 < n)
    (z : GaussianColumnsNonzero 1 (n + 1)) :
    (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ)) :=
  (homeomorphUnitSphereProd (CVector 1) (firstTailNonzero hn z).1,
   homeomorphUnitSphereProd (CVector n) (firstTailNonzero hn z).2)

theorem map_polar_prod {n : ℕ} (hn : 0 < n) :
    Measure.map (fun p : ({0}ᶜ : Set (CVector 1)) × ({0}ᶜ : Set (CVector n)) =>
      (homeomorphUnitSphereProd (CVector 1) p.1,
       homeomorphUnitSphereProd (CVector n) p.2))
      ((complexGaussianNonzero 1).prod (complexGaussianNonzero n)) =
        ((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
          ((complexSphereMeasure n).prod (complexRadiusMeasure n)) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  change Measure.map (Prod.map (homeomorphUnitSphereProd (CVector 1))
    (homeomorphUnitSphereProd (CVector n)))
      ((complexGaussianNonzero 1).prod (complexGaussianNonzero n)) = _
  rw [← Measure.map_prod_map _ _ (homeomorphUnitSphereProd (CVector 1)).measurable
    (homeomorphUnitSphereProd (CVector n)).measurable,
    complexGaussianNonzero_map_polar zero_lt_one, complexGaussianNonzero_map_polar hn]

theorem firstTailPolar_map {n : ℕ} (hn : 0 < n) :
    Measure.map (firstTailPolar hn) (gaussianColumnsNonzeroMeasure 1 (n + 1)) =
      ((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
        ((complexSphereMeasure n).prod (complexRadiusMeasure n)) := by
  change Measure.map ((Prod.map (homeomorphUnitSphereProd (CVector 1))
    (homeomorphUnitSphereProd (CVector n))) ∘ firstTailNonzero hn)
      (gaussianColumnsNonzeroMeasure 1 (n + 1)) = _
  rw [← Measure.map_map
    ((homeomorphUnitSphereProd (CVector 1)).measurable.prodMap
      (homeomorphUnitSphereProd (CVector n)).measurable)
    (measurable_firstTailNonzero hn), firstTailNonzero_map hn]
  exact map_polar_prod hn

theorem gaussianColumnsNonzeroMeasure_map_firstNormalizedSquaredLength {n : ℕ} (hn : 0 < n) :
    Measure.map (fun z : GaussianColumnsNonzero 1 (n + 1) =>
      (normalizedSquaredLengths z.1).1 0) (gaussianColumnsNonzeroMeasure 1 (n + 1)) =
        betaMeasure 1 n := by
  have h := gaussianColumns_map_firstNormalizedSquaredLength
    (N := 1) (D := n) (by norm_num) hn
  have h' : Measure.map (fun z : Fin (n + 1) → CVector 1 =>
      (normalizedSquaredLengths z).1 0) (gaussianColumns 1 (n + 1)) = betaMeasure 1 n := by
    simpa only [Nat.cast_one, one_mul] using h
  rw [← h', ← gaussianColumnsNonzeroMeasure_map_subtype_coe_eq
    (N := 1) (D := n + 1) (by norm_num),
    Measure.map_map (measurable_firstNormalizedSquaredLength 1 n) measurable_subtype_coe]
  rfl

theorem overlap_globalDirection_sq {n : ℕ} (z : GaussianColumnsNonzero 1 (n + 1)) :
    ‖overlap (standardSphere n) (complexDirection (globalNonzero (Nat.succ_pos n) z))‖ ^ 2 =
      (normalizedSquaredLengths z.1).1 0 := by
  have hz : 0 < totalSquaredLength z.1 := totalSquaredLength_pos_of_nonzero z
  rw [normalizedSquaredLengths_apply z.1 hz 0, overlap_standardSphere]
  have hR : 0 < ‖columnsToVector z.1‖ :=
    norm_pos_iff.mpr (globalNonzero (Nat.succ_pos n) z).2
  change ‖WithLp.ofLp ((complexDirection (globalNonzero (Nat.succ_pos n) z) :
    CSphere (n + 1)) : CVector (n + 1)) 0‖ ^ 2 = _
  rw [complexDirection, homeomorphUnitSphereProd_apply_fst_coe]
  simp only [globalNonzero, PiLp.smul_apply, norm_smul,
    Real.norm_of_nonneg hR.le, columnsToVector_apply, norm_inv]
  rw [← norm_columnsToVector_sq z.1, mul_pow]
  change ‖columnsToVector z.1‖⁻¹ ^ 2 * ‖WithLp.ofLp (z.1 0) 0‖ ^ 2 =
    ‖z.1 0‖ ^ 2 / ‖columnsToVector z.1‖ ^ 2
  have hz0 : ‖z.1 0‖ ^ 2 = ‖WithLp.ofLp (z.1 0) 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [← hz0]
  field_simp [hR.ne']

theorem standard_overlap_beta {n : ℕ} (hn : 0 < n) :
    Measure.map (fun θ : CSphere (n + 1) => ‖overlap (standardSphere n) θ‖ ^ 2)
      (complexSphereMeasure (n + 1)) = betaMeasure 1 n := by
  have hf : Measurable (fun θ : CSphere (n + 1) =>
      ‖overlap (standardSphere n) θ‖ ^ 2) := by
    unfold overlap
    fun_prop
  have hdir : Measurable (fun z : GaussianColumnsNonzero 1 (n + 1) =>
      complexDirection (globalNonzero (Nat.succ_pos n) z)) :=
    measurable_complexDirection.comp (measurable_globalNonzero (Nat.succ_pos n))
  calc
    Measure.map (fun θ : CSphere (n + 1) => ‖overlap (standardSphere n) θ‖ ^ 2)
        (complexSphereMeasure (n + 1)) =
      Measure.map (fun θ : CSphere (n + 1) => ‖overlap (standardSphere n) θ‖ ^ 2)
        (Measure.map (fun z : GaussianColumnsNonzero 1 (n + 1) =>
          complexDirection (globalNonzero (Nat.succ_pos n) z))
          (gaussianColumnsNonzeroMeasure 1 (n + 1))) := by
        rw [map_complexDirection_globalNonzero (Nat.succ_pos n)]
    _ = Measure.map ((fun θ : CSphere (n + 1) => ‖overlap (standardSphere n) θ‖ ^ 2) ∘
        (fun z : GaussianColumnsNonzero 1 (n + 1) =>
          complexDirection (globalNonzero (Nat.succ_pos n) z)))
        (gaussianColumnsNonzeroMeasure 1 (n + 1)) := by
      rw [Measure.map_map hf hdir]
    _ = Measure.map (fun z : GaussianColumnsNonzero 1 (n + 1) =>
        (normalizedSquaredLengths z.1).1 0) (gaussianColumnsNonzeroMeasure 1 (n + 1)) := by
      apply Measure.map_congr
      exact ae_of_all _ fun z => overlap_globalDirection_sq z
    _ = betaMeasure 1 n := gaussianColumnsNonzeroMeasure_map_firstNormalizedSquaredLength hn

theorem overlap_beta_succ {n : ℕ} (hn : 0 < n) (ψ : CSphere (n + 1)) :
    Measure.map (fun θ : CSphere (n + 1) => ‖overlap ψ θ‖ ^ 2)
      (complexSphereMeasure (n + 1)) = betaMeasure 1 n := by
  obtain ⟨U, hU⟩ := exists_unitarySphereAction_eq ψ (standardSphere n)
  let F : CSphere (n + 1) → ℝ := fun θ => ‖overlap (standardSphere n) θ‖ ^ 2
  let G : CSphere (n + 1) → ℝ := fun θ => ‖overlap ψ θ‖ ^ 2
  have hF : Measurable F := by
    dsimp only [F]
    unfold overlap
    fun_prop
  have hFG : F ∘ unitarySphereAction U = G := by
    funext θ
    have hov := overlap_unitarySphereAction U ψ θ
    rw [hU] at hov
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hov
  have hmap : Measure.map (unitarySphereAction U) (complexSphereMeasure (n + 1)) =
      complexSphereMeasure (n + 1) := (measurePreserving_unitarySphereAction_fixed U).map_eq
  calc
    Measure.map G (complexSphereMeasure (n + 1)) =
        Measure.map (F ∘ unitarySphereAction U) (complexSphereMeasure (n + 1)) :=
      congrArg (fun H : CSphere (n + 1) → ℝ =>
        Measure.map H (complexSphereMeasure (n + 1))) hFG.symm
    _ = Measure.map F (Measure.map (unitarySphereAction U)
        (complexSphereMeasure (n + 1))) :=
      (Measure.map_map hF (unitarySphereAction U).measurable).symm
    _ = Measure.map F (complexSphereMeasure (n + 1)) :=
      congrArg (Measure.map F) hmap
    _ = betaMeasure 1 n := standard_overlap_beta hn

@[simp] theorem two_sub_one {R : Type*} [Ring R] : (2 : R) - 1 = 1 := by
  norm_num

theorem complexSphereMeasure_map_norm_overlap_sq {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    Measure.map (fun θ : CSphere N => ‖overlap ψ θ‖ ^ 2) (complexSphereMeasure N) =
      betaMeasure 1 (N - 1) := by
  cases N with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact overlap_beta_succ hn ψ

theorem norm_overlap_one (ψ θ : CSphere 1) : ‖overlap ψ θ‖ = 1 := by
  obtain ⟨U, hU⟩ := exists_unitarySphereAction_eq ψ (standardSphere 0)
  have hov := overlap_unitarySphereAction U ψ θ
  rw [hU] at hov
  rw [← hov, overlap_standardSphere]
  have hθ : ‖((unitarySphereAction U θ : CSphere 1) : CVector 1)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (unitarySphereAction U θ).property
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  have h := EuclideanSpace.norm_sq_eq ((unitarySphereAction U θ : CSphere 1) : CVector 1)
  rw [hθ] at h
  simpa using h.symm

theorem ae_norm_overlap_lt_one {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    ∀ᵐ θ ∂complexSphereMeasure N, ‖overlap ψ θ‖ < 1 := by
  have hf : Measurable (fun θ : CSphere N => ‖overlap ψ θ‖ ^ 2) := by
    unfold overlap
    fun_prop
  have hpre : {θ : CSphere N | ‖overlap ψ θ‖ = 1} =
      (fun θ : CSphere N => ‖overlap ψ θ‖ ^ 2) ⁻¹' {1} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [h]
      norm_num
    · intro h
      nlinarith [norm_nonneg (overlap ψ θ)]
  have hnull : complexSphereMeasure N {θ | ‖overlap ψ θ‖ = 1} = 0 := by
    rw [hpre, ← Measure.map_apply hf (measurableSet_singleton 1),
      complexSphereMeasure_map_norm_overlap_sq hN]
    rw [betaMeasure]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton 1)
  have hac : {θ : CSphere N | ‖overlap ψ θ‖ = 1}ᶜ ∈ ae (complexSphereMeasure N) :=
    compl_mem_ae_iff.2 hnull
  filter_upwards [hac] with θ hθ
  exact lt_of_le_of_ne (norm_overlap_le_one ψ θ) hθ

theorem measurableSet_nondegenerateSphere {N : ℕ} (ψ : CSphere N) :
    MeasurableSet {θ : CSphere N | ‖overlap ψ θ‖ < 1} := by
  exact measurableSet_lt (measurable_overlap ψ).norm measurable_const

noncomputable def nondegenerateSphereMeasure {N : ℕ} (ψ : CSphere N) :
    Measure (NondegenerateSphere ψ) := (complexSphereMeasure N).comap Subtype.val

theorem nondegenerateSphereMeasure_map_subtype_coe_restrict {N : ℕ} (ψ : CSphere N) :
    Measure.map (Subtype.val : NondegenerateSphere ψ → CSphere N)
      (nondegenerateSphereMeasure ψ) =
        (complexSphereMeasure N).restrict {θ : CSphere N | ‖overlap ψ θ‖ < 1} := by
  exact map_comap_subtype_coe (measurableSet_nondegenerateSphere ψ) (complexSphereMeasure N)

theorem nondegenerateSphereMeasure_map_subtype_coe {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    Measure.map (Subtype.val : NondegenerateSphere ψ → CSphere N) (nondegenerateSphereMeasure ψ) =
      complexSphereMeasure N := by
  change Measure.map (Subtype.val : NondegenerateSphere ψ → CSphere N)
    ((complexSphereMeasure N).comap Subtype.val) = _
  refine (map_comap_subtype_coe (measurableSet_nondegenerateSphere ψ)
    (complexSphereMeasure N)).trans ?_
  exact Measure.restrict_eq_self_of_ae_mem (ae_norm_overlap_lt_one hN ψ)

theorem nondegenerateSphereMeasure_univ {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    nondegenerateSphereMeasure ψ Set.univ = 1 := by
  have h := congrArg (fun μ : Measure (CSphere N) => μ Set.univ)
    (nondegenerateSphereMeasure_map_subtype_coe hN ψ)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    complexSphereMeasure_univ (by omega : 0 < N)] at h
  exact h

noncomputable instance instIsProbabilityMeasureNondegenerateSphereMeasure
    {N : ℕ} [NeZero (N - 1)] (ψ : CSphere N) :
    IsProbabilityMeasure (nondegenerateSphereMeasure ψ) where
  measure_univ := nondegenerateSphereMeasure_univ (by
    have h : 0 < N - 1 := Nat.pos_of_ne_zero (NeZero.ne (N - 1))
    omega) ψ

noncomputable def firstTailVector {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    CVector (n + 1) :=
  WithLp.toLp 2 (fun k : Fin (n + 1) => Fin.cases
    ((p.1.2 : ℝ) • WithLp.ofLp (p.1.1 : CVector 1) 0)
    (fun j : Fin n => (p.2.2 : ℝ) • WithLp.ofLp (p.2.1 : CVector n) j) k)

@[simp] theorem firstTailVector_zero {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    WithLp.ofLp (firstTailVector p) 0 =
      (p.1.2 : ℝ) • WithLp.ofLp (p.1.1 : CVector 1) 0 := rfl

@[simp] theorem firstTailVector_succ {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) (j : Fin n) :
    WithLp.ofLp (firstTailVector p) j.succ =
      (p.2.2 : ℝ) • WithLp.ofLp (p.2.1 : CVector n) j := rfl

theorem norm_firstTailVector_sq {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    ‖firstTailVector p‖ ^ 2 = (p.1.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 := by
  have hu₀ : ‖(p.1.1 : CVector 1)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.1.1.property
  have huₜ : ‖(p.2.1 : CVector n)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.2.1.property
  have h₀ : ‖WithLp.ofLp (p.1.1 : CVector 1) 0‖ = 1 := by
    have h := EuclideanSpace.norm_sq_eq (p.1.1 : CVector 1)
    rw [hu₀] at h
    have h₀sq : ‖WithLp.ofLp (p.1.1 : CVector 1) 0‖ ^ 2 = 1 := by
      simpa using h.symm
    nlinarith [norm_nonneg (WithLp.ofLp (p.1.1 : CVector 1) 0)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [firstTailVector_zero, firstTailVector_succ, norm_smul, Real.norm_eq_abs,
    abs_of_pos p.1.2.property, abs_of_pos p.2.2.property]
  rw [h₀, mul_one]
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [← EuclideanSpace.norm_sq_eq, huₜ]
  norm_num

theorem firstTailVector_ne_zero {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    firstTailVector p ≠ 0 := by
  intro h
  have hn := norm_firstTailVector_sq p
  rw [h, norm_zero] at hn
  have hr₀ := sq_pos_of_pos p.1.2.property
  have hrₜ := sq_nonneg (p.2.2 : ℝ)
  nlinarith

theorem measurable_firstTailVector {n : ℕ} :
    Measurable (firstTailVector (n := n)) := by
  apply (WithLp.measurable_toLp 2 (Fin (n + 1) → ℂ)).comp
  apply Measurable.of_eval
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · exact (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).smul
      ((measurable_pi_apply 0).comp
        (((WithLp.measurable_ofLp 2 (Fin 1 → ℂ)).comp measurable_subtype_coe).comp
          (measurable_fst.comp measurable_fst)))
  · exact (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).smul
      ((measurable_pi_apply j).comp
        (((WithLp.measurable_ofLp 2 (Fin n → ℂ)).comp measurable_subtype_coe).comp
          (measurable_fst.comp measurable_snd)))

noncomputable def firstTailSphere {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    CSphere (n + 1) :=
  complexDirection ⟨firstTailVector p, firstTailVector_ne_zero p⟩

theorem measurable_firstTailSphere {n : ℕ} :
    Measurable (firstTailSphere (n := n)) :=
  measurable_complexDirection.comp (measurable_firstTailVector.subtype_mk)

theorem firstTailSphere_coe {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    ((firstTailSphere p : CSphere (n + 1)) : CVector (n + 1)) =
      ‖firstTailVector p‖⁻¹ • firstTailVector p := by
  exact homeomorphUnitSphereProd_apply_fst_coe (CVector (n + 1))
    ⟨firstTailVector p, firstTailVector_ne_zero p⟩

theorem norm_firstTailVector_pos {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    0 < ‖firstTailVector p‖ := norm_pos_iff.mpr (firstTailVector_ne_zero p)

theorem sqrt_firstTailRadii {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) = ‖firstTailVector p‖ := by
  rw [← norm_firstTailVector_sq p, Real.sqrt_sq (norm_nonneg _)]

theorem overlap_firstTailSphere_complex {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    overlap (standardSphere n) (firstTailSphere p) =
      ((p.1.2 : ℝ) / Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)) •
        WithLp.ofLp (p.1.1 : CVector 1) 0 := by
  rw [overlap_standardSphere, firstTailSphere_coe, sqrt_firstTailRadii]
  simp only [PiLp.smul_apply, firstTailVector_zero, smul_smul]
  congr 1
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

theorem overlap_firstTailSphere {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    ‖overlap (standardSphere n) (firstTailSphere p)‖ ^ 2 =
      (p.1.2 : ℝ) ^ 2 / ((p.1.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) := by
  have hu₀ : ‖(p.1.1 : CVector 1)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.1.1.property
  have h := EuclideanSpace.norm_sq_eq (p.1.1 : CVector 1)
  rw [hu₀] at h
  have h₀sq : ‖WithLp.ofLp (p.1.1 : CVector 1) 0‖ ^ 2 = 1 := by
    simpa using h.symm
  rw [overlap_firstTailSphere_complex, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg p.1.2.property.le (Real.sqrt_nonneg _)), mul_pow,
    h₀sq, mul_one, div_pow, Real.sq_sqrt (by positivity)]

theorem firstTailSphere_nondegenerate {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    ‖overlap (standardSphere n) (firstTailSphere p)‖ < 1 := by
  have hden : 0 < (p.1.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 := by
    nlinarith [sq_pos_of_pos p.1.2.property, sq_nonneg (p.2.2 : ℝ)]
  have hsq : ‖overlap (standardSphere n) (firstTailSphere p)‖ ^ 2 < 1 := by
    rw [overlap_firstTailSphere]
    exact (div_lt_one hden).2 (by nlinarith [sq_pos_of_pos p.2.2.property])
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa only [one_pow] using hsq)

theorem sqrt_one_sub_overlap_firstTailSphere {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    Real.sqrt (1 - ‖overlap (standardSphere n) (firstTailSphere p)‖ ^ 2) =
      (p.2.2 : ℝ) / ‖firstTailVector p‖ := by
  have hnorm := norm_firstTailVector_sq p
  have hR := norm_firstTailVector_pos p
  rw [← Real.sqrt_sq (div_nonneg p.2.2.property.le hR.le)]
  congr 1
  rw [overlap_firstTailSphere, ← hnorm, div_pow]
  field_simp [hR.ne']
  nlinarith

theorem orthogonalRemainder_ambient_coe {N : ℕ} {ψ : CSphere N}
    (θ : NondegenerateSphere ψ) :
    (((orthogonalRemainder θ : Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
      (ℂ ∙ (ψ : CVector N))ᗮ) : CVector N) =
      ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℝ) : ℂ)⁻¹ •
        ((θ.1 : CVector N) - overlap ψ θ.1 • (ψ : CVector N)) := by
  rw [orthogonalRemainder_coe]
  change ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℝ) : ℂ)⁻¹ •
    ((orthogonalComponent ψ θ.1 : (ℂ ∙ (ψ : CVector N))ᗮ) : CVector N) = _
  rw [orthogonalComponent_coe]

theorem orthogonalRemainder_firstTailSphere {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    orthogonalRemainder (ψ := standardSphere n)
      ⟨firstTailSphere p, firstTailSphere_nondegenerate p⟩ =
        linearIsometrySphereEquiv (standardOrthogonalRealEquiv n) p.2.1 := by
  have hR := norm_firstTailVector_pos p
  have hr := p.2.2.property
  apply Subtype.ext
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext k
  change _ = WithLp.ofLp (standardTailVector (p.2.1 : CVector n)) k
  rw [orthogonalRemainder_ambient_coe, firstTailSphere_coe,
    sqrt_one_sub_overlap_firstTailSphere, overlap_firstTailSphere_complex,
    sqrt_firstTailRadii]
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [standardSphere, EuclideanSpace.basisFun_apply, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]
  · simp only [PiLp.smul_apply, PiLp.sub_apply, firstTailVector_succ,
      standardTailVector_succ, standardSphere, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte, smul_zero, sub_zero]
    simp only [← mul_smul]
    have hratio : ‖firstTailVector p‖⁻¹ * (p.2.2 : ℝ) =
        (p.2.2 : ℝ) / ‖firstTailVector p‖ := by
      field_simp [hR.ne']
    have hs : (p.2.2 : ℝ) / ‖firstTailVector p‖ ≠ 0 :=
      div_ne_zero hr.ne' hR.ne'
    rw [hratio, smul_comm, ← smul_assoc, Complex.real_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_smul]

theorem measurable_firstTailPolar {n : ℕ} (hn : 0 < n) :
    Measurable (firstTailPolar hn) := by
  apply Measurable.prodMk
  · exact (homeomorphUnitSphereProd (CVector 1)).measurable.comp
      (measurable_fst.comp (measurable_firstTailNonzero hn))
  · exact (homeomorphUnitSphereProd (CVector n)).measurable.comp
      (measurable_snd.comp (measurable_firstTailNonzero hn))

theorem firstTailVector_reconstruct {n : ℕ} (hn : 0 < n)
    (z : GaussianColumnsNonzero 1 (n + 1)) :
    firstTailVector (firstTailPolar hn z) = columnsToVector z.1 := by
  have hfirst : ((firstTailNonzero hn z).1 : CVector 1) =
      (firstTailPolar hn z).1.2.1 • (firstTailPolar hn z).1.1.1 := by
    have h := homeomorphUnitSphereProd_symm_apply_coe (CVector 1)
      (homeomorphUnitSphereProd (CVector 1) (firstTailNonzero hn z).1)
    simpa only [firstTailPolar, Homeomorph.symm_apply_apply] using h
  have htail : ((firstTailNonzero hn z).2 : CVector n) =
      (firstTailPolar hn z).2.2.1 • (firstTailPolar hn z).2.1.1 := by
    have h := homeomorphUnitSphereProd_symm_apply_coe (CVector n)
      (homeomorphUnitSphereProd (CVector n) (firstTailNonzero hn z).2)
    simpa only [firstTailPolar, Homeomorph.symm_apply_apply] using h
  apply WithLp.ofLp_injective 2
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [firstTailVector_zero, columnsToVector_apply]
    have h := congrArg (fun x : CVector 1 => WithLp.ofLp x 0) hfirst
    simpa only [firstTailNonzero, PiLp.smul_apply] using h.symm
  · rw [firstTailVector_succ, columnsToVector_apply]
    have h := congrArg (fun x : CVector n => WithLp.ofLp x j) htail
    simpa only [firstTailNonzero, globalNonzero, columnsToVector_apply,
      tailColumns, PiLp.smul_apply] using h.symm

theorem firstTailSphere_map {n : ℕ} (hn : 0 < n) :
    Measure.map (fun p => (⟨firstTailSphere p, firstTailSphere_nondegenerate p⟩ :
      NondegenerateSphere (standardSphere n)))
      (Measure.map (firstTailPolar hn) (gaussianColumnsNonzeroMeasure 1 (n + 1))) =
        nondegenerateSphereMeasure (standardSphere n) := by
  have hS : Measurable (fun p => (⟨firstTailSphere p, firstTailSphere_nondegenerate p⟩ :
      NondegenerateSphere (standardSphere n))) := measurable_firstTailSphere.subtype_mk
  apply (MeasurableEmbedding.subtype_coe
    (measurableSet_nondegenerateSphere (standardSphere n))).map_injective
  refine (Measure.map_map (measurable_subtype_coe : Measurable
    (Subtype.val : NondegenerateSphere (standardSphere n) → CSphere (n + 1))) hS).trans ?_
  rw [nondegenerateSphereMeasure_map_subtype_coe (by omega)]
  change Measure.map firstTailSphere
    (Measure.map (firstTailPolar hn) (gaussianColumnsNonzeroMeasure 1 (n + 1))) = _
  rw [Measure.map_map measurable_firstTailSphere (measurable_firstTailPolar hn)]
  have hdir (z : GaussianColumnsNonzero 1 (n + 1)) :
      firstTailSphere (firstTailPolar hn z) =
        complexDirection (globalNonzero (Nat.succ_pos n) z) := by
    apply congrArg complexDirection
    apply Subtype.ext
    exact firstTailVector_reconstruct hn z
  calc
    Measure.map (firstTailSphere ∘ firstTailPolar hn)
        (gaussianColumnsNonzeroMeasure 1 (n + 1)) =
      Measure.map (fun z : GaussianColumnsNonzero 1 (n + 1) =>
        complexDirection (globalNonzero (Nat.succ_pos n) z))
        (gaussianColumnsNonzeroMeasure 1 (n + 1)) := by
          apply Measure.map_congr
          exact ae_of_all _ hdir
    _ = complexSphereMeasure (n + 1) := map_complexDirection_globalNonzero (Nat.succ_pos n)

theorem standard_orthogonalRemainder_map {n : ℕ} (hn : 0 < n) :
    Measure.map (orthogonalRemainder (ψ := standardSphere n))
      (nondegenerateSphereMeasure (standardSphere n)) =
        sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hsphereOne : complexSphereMeasure 1 Set.univ = 1 :=
    complexSphereMeasure_univ (by norm_num)
  have hsphereTail : complexSphereMeasure n Set.univ = 1 := complexSphereMeasure_univ hn
  have hradiusOne : complexRadiusMeasure 1 Set.univ = 1 :=
    complexRadiusMeasure_univ (by norm_num)
  have hradiusTail : complexRadiusMeasure n Set.univ = 1 := complexRadiusMeasure_univ hn
  have hfirstMass : ((complexSphereMeasure 1).prod (complexRadiusMeasure 1)) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, hsphereOne, hradiusOne, mul_one]
  have htailMass : ((complexSphereMeasure n).prod (complexRadiusMeasure n)) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, hsphereTail, hradiusTail, mul_one]
  have htail : Measure.map (fun p => p.2.1)
      (Measure.map (firstTailPolar hn) (gaussianColumnsNonzeroMeasure 1 (n + 1))) =
        complexSphereMeasure n := by
    rw [firstTailPolar_map hn]
    change Measure.map (Prod.fst ∘ Prod.snd)
      ((((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
        ((complexSphereMeasure n).prod (complexRadiusMeasure n)))) = _
    rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      hfirstMass, one_smul, Measure.map_fst_prod, hradiusTail, one_smul]
  have htailTransport :
      Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
        (complexSphereMeasure n) =
          sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ :=
    letI : InnerProductSpace ℝ (CVector n) :=
      PiLp.innerProductSpace (fun _ : Fin n => ℂ)
    haveI := nontrivial_orthogonalTail hn (standardSphere n)
    (measurePreserving_sphereProbability_equiv (standardOrthogonalRealEquiv n)).map_eq
  have hS : Measurable (fun p => (⟨firstTailSphere p, firstTailSphere_nondegenerate p⟩ :
      NondegenerateSphere (standardSphere n))) := measurable_firstTailSphere.subtype_mk
  calc
    Measure.map (orthogonalRemainder (ψ := standardSphere n))
        (nondegenerateSphereMeasure (standardSphere n)) =
      Measure.map (orthogonalRemainder (ψ := standardSphere n))
        (Measure.map (fun p => (⟨firstTailSphere p, firstTailSphere_nondegenerate p⟩ :
          NondegenerateSphere (standardSphere n)))
          (Measure.map (firstTailPolar hn) (gaussianColumnsNonzeroMeasure 1 (n + 1)))) := by
            rw [firstTailSphere_map hn]
    _ = Measure.map ((orthogonalRemainder (ψ := standardSphere n)) ∘
        (fun p => (⟨firstTailSphere p, firstTailSphere_nondegenerate p⟩ :
          NondegenerateSphere (standardSphere n))))
        (Measure.map (firstTailPolar hn) (gaussianColumnsNonzeroMeasure 1 (n + 1))) :=
      Measure.map_map (measurable_orthogonalRemainder (standardSphere n)) hS
    _ = Measure.map (fun p => linearIsometrySphereEquiv
        (standardOrthogonalRealEquiv n) p.2.1)
        (Measure.map (firstTailPolar hn) (gaussianColumnsNonzeroMeasure 1 (n + 1))) := by
      apply Measure.map_congr
      exact ae_of_all _ fun p => orthogonalRemainder_firstTailSphere p
    _ = Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
        (Measure.map (fun p => p.2.1)
          (Measure.map (firstTailPolar hn) (gaussianColumnsNonzeroMeasure 1 (n + 1)))) := by
      simpa only [Function.comp_def] using
        (Measure.map_map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n)).measurable
          (measurable_fst.comp measurable_snd)).symm
    _ = Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
        (complexSphereMeasure n) := congrArg _ htail
    _ = sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ := htailTransport

noncomputable def polarFactorRegroup (n : ℕ) :
    (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ)) ≃ᵐ
      ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) × CSphere n :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm

@[simp] theorem polarFactorRegroup_apply {n : ℕ}
    (p : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ))) :
    polarFactorRegroup n p = ((p.1, p.2.2), p.2.1) := rfl

theorem measurePreserving_polarFactorRegroup (n : ℕ) :
    MeasurePreserving (polarFactorRegroup n)
      (((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
        ((complexSphereMeasure n).prod (complexRadiusMeasure n)))
      ((((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
        (complexRadiusMeasure n)).prod (complexSphereMeasure n)) := by
  cases n with
  | zero =>
      have hEmpty : IsEmpty ({0}ᶜ : Set (CVector 0)) :=
        ⟨fun x => x.property (Subsingleton.elim _ _)⟩
      have hr : complexRadiusMeasure 0 = 0 := by
        rw [complexRadiusMeasure,
          show complexGaussianNonzero 0 = 0 from
            @Measure.eq_zero_of_isEmpty _ _ hEmpty _, Measure.map_zero]
      simp only [hr, Measure.prod_zero, Measure.zero_prod]
      exact ⟨(polarFactorRegroup 0).measurable, by simp⟩
  | succ n =>
      have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      have hswap : MeasurePreserving (Prod.map id Prod.swap)
          (((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
            ((complexSphereMeasure (n + 1)).prod (complexRadiusMeasure (n + 1))))
          (((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
            ((complexRadiusMeasure (n + 1)).prod (complexSphereMeasure (n + 1)))) :=
        MeasurePreserving.prod (MeasurePreserving.id _) Measure.measurePreserving_swap
      have hassoc : MeasurePreserving
          (MeasurableEquiv.prodAssoc.symm :
            (CSphere 1 × Set.Ioi (0 : ℝ)) ×
              (Set.Ioi (0 : ℝ) × CSphere (n + 1)) ≃ᵐ _)
          (((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
            ((complexRadiusMeasure (n + 1)).prod (complexSphereMeasure (n + 1))))
          ((((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
            (complexRadiusMeasure (n + 1))).prod (complexSphereMeasure (n + 1))) :=
        MeasurePreserving.symm MeasurableEquiv.prodAssoc
          (measurePreserving_prodAssoc _ _ _)
      exact hassoc.comp hswap

private theorem indepFun_map_iff_transport {Ω Ω' β β' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β] [MeasurableSpace β']
    (e : Ω → Ω') (μ : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure (Measure.map e μ)] (F : Ω' → β) (G : Ω' → β')
    (he : Measurable e) (hF : Measurable F) (hG : Measurable G) :
    IndepFun F G (Measure.map e μ) ↔ IndepFun (F ∘ e) (G ∘ e) μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map
      (hF.comp he).aemeasurable (hG.comp he).aemeasurable]
  rw [Measure.map_map (hF.prodMk hG) he,
    Measure.map_map hF he, Measure.map_map hG he]
  simp only [Function.comp_def]

theorem standard_indepFun_overlap_orthogonalRemainder {n : ℕ} (hn : 0 < n) :
    IndepFun (fun θ : NondegenerateSphere (standardSphere n) =>
      overlap (standardSphere n) θ.1)
      (orthogonalRemainder (ψ := standardSphere n))
      (nondegenerateSphereMeasure (standardSphere n)) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let S : (CSphere 1 × Set.Ioi (0 : ℝ)) × (CSphere n × Set.Ioi (0 : ℝ)) →
      NondegenerateSphere (standardSphere n) :=
    fun p => ⟨firstTailSphere p, firstTailSphere_nondegenerate p⟩
  let φ : ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) → ℂ := fun q =>
    ((q.1.2 : ℝ) / Real.sqrt ((q.1.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) •
      WithLp.ofLp (q.1.1 : CVector 1) 0
  let G : CSphere n → Metric.sphere
      (0 : (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) 1 :=
    linearIsometrySphereEquiv (standardOrthogonalRealEquiv n)
  let E : GaussianColumnsNonzero 1 (n + 1) →
      ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) × CSphere n :=
    fun z => polarFactorRegroup n (firstTailPolar hn z)
  have hS : Measurable S := measurable_firstTailSphere.subtype_mk
  have hφ : Measurable φ := by
    dsimp only [φ]
    fun_prop
  have hG : Measurable G := (linearIsometrySphereEquiv
    (standardOrthogonalRealEquiv n)).measurable
  have hE : Measurable E :=
    (polarFactorRegroup n).measurable.comp (measurable_firstTailPolar hn)
  have hfactor : IndepFun
      (φ ∘ (fun q : ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) × CSphere n => q.1))
      (G ∘ (fun q : ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) × CSphere n => q.2))
      ((((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
        (complexRadiusMeasure n)).prod (complexSphereMeasure n)) :=
    letI : InnerProductSpace ℝ (CVector n) :=
      PiLp.innerProductSpace (fun _ : Fin n => ℂ)
    haveI := nontrivial_orthogonalTail hn (standardSphere n)
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).comp hφ hG
  have hE_map : Measure.map E (gaussianColumnsNonzeroMeasure 1 (n + 1)) =
      ((((complexSphereMeasure 1).prod (complexRadiusMeasure 1)).prod
        (complexRadiusMeasure n)).prod (complexSphereMeasure n)) := by
    change Measure.map ((polarFactorRegroup n) ∘ (firstTailPolar hn))
      (gaussianColumnsNonzeroMeasure 1 (n + 1)) = _
    rw [← Measure.map_map (polarFactorRegroup n).measurable (measurable_firstTailPolar hn),
      firstTailPolar_map hn, (measurePreserving_polarFactorRegroup n).map_eq]
  have hfactorE : IndepFun
      (φ ∘ (fun q : ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) × CSphere n => q.1))
      (G ∘ (fun q : ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) × CSphere n => q.2))
      (Measure.map E (gaussianColumnsNonzeroMeasure 1 (n + 1))) := by
    rwa [hE_map]
  have hz := (indepFun_map_iff_transport E (gaussianColumnsNonzeroMeasure 1 (n + 1))
    (φ ∘ (fun q : ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) × CSphere n => q.1))
    (G ∘ (fun q : ((CSphere 1 × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ)) × CSphere n => q.2))
    hE (hφ.comp measurable_fst) (hG.comp measurable_snd)).1 hfactorE
  have hz' : IndepFun
      ((fun θ : NondegenerateSphere (standardSphere n) => overlap (standardSphere n) θ.1) ∘
        (S ∘ firstTailPolar hn))
      ((orthogonalRemainder (ψ := standardSphere n)) ∘ (S ∘ firstTailPolar hn))
      (gaussianColumnsNonzeroMeasure 1 (n + 1)) := by
    apply hz.congr
    · apply ae_of_all _
      intro z
      change φ (polarFactorRegroup n (firstTailPolar hn z)).1 =
        overlap (standardSphere n) (firstTailSphere (firstTailPolar hn z))
      simpa only [polarFactorRegroup_apply, φ] using
        (overlap_firstTailSphere_complex (firstTailPolar hn z)).symm
    · apply ae_of_all _
      intro z
      change G (polarFactorRegroup n (firstTailPolar hn z)).2 =
        orthogonalRemainder (S (firstTailPolar hn z))
      simpa only [polarFactorRegroup_apply, G, S] using
        (orthogonalRemainder_firstTailSphere (firstTailPolar hn z)).symm
  have hSP_map : Measure.map (S ∘ firstTailPolar hn)
      (gaussianColumnsNonzeroMeasure 1 (n + 1)) =
        nondegenerateSphereMeasure (standardSphere n) := by
    rw [← Measure.map_map hS (measurable_firstTailPolar hn)]
    exact firstTailSphere_map hn
  have hfinal := (indepFun_map_iff_transport (S ∘ firstTailPolar hn)
    (gaussianColumnsNonzeroMeasure 1 (n + 1))
    (fun θ : NondegenerateSphere (standardSphere n) => overlap (standardSphere n) θ.1)
    (orthogonalRemainder (ψ := standardSphere n))
    (hS.comp (measurable_firstTailPolar hn))
    ((measurable_overlap (standardSphere n)).comp measurable_subtype_coe)
    (measurable_orthogonalRemainder (standardSphere n))).2 hz'
  rw [hSP_map] at hfinal
  exact hfinal

theorem standard_overlap_orthogonalRemainder_map {n : ℕ} (hn : 0 < n) :
    Measure.map (fun θ : NondegenerateSphere (standardSphere n) =>
      (overlap (standardSphere n) θ.1, orthogonalRemainder θ))
      (nondegenerateSphereMeasure (standardSphere n)) =
      (Measure.map (overlap (standardSphere n)) (complexSphereMeasure (n + 1))).prod
        (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) := by
  have hjoint :=
    letI : IsProbabilityMeasure (nondegenerateSphereMeasure (standardSphere n)) :=
      ⟨nondegenerateSphereMeasure_univ (by omega) (standardSphere n)⟩
    (indepFun_iff_map_prod_eq_prod_map_map
      ((measurable_overlap (standardSphere n)).comp measurable_subtype_coe).aemeasurable
      (measurable_orthogonalRemainder (standardSphere n)).aemeasurable).1
        (standard_indepFun_overlap_orthogonalRemainder hn)
  simp only [Function.comp_def] at hjoint
  have hover : Measure.map (fun θ : NondegenerateSphere (standardSphere n) =>
      overlap (standardSphere n) θ.1) (nondegenerateSphereMeasure (standardSphere n)) =
        Measure.map (overlap (standardSphere n)) (complexSphereMeasure (n + 1)) := by
    rw [← nondegenerateSphereMeasure_map_subtype_coe (by omega) (standardSphere n),
      Measure.map_map (measurable_overlap (standardSphere n)) measurable_subtype_coe]
    simp only [Function.comp_def]
  rw [hover, standard_orthogonalRemainder_map hn] at hjoint
  exact hjoint

noncomputable def nondegenerateSphereUnitary {n : ℕ} (U : MatrixUnitary (n + 1))
    {ψ : CSphere (n + 1)}
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1))) :
    NondegenerateSphere (standardSphere n) ≃ᵐ NondegenerateSphere ψ where
  toFun θ := ⟨unitarySphereAction U θ.1, by
    have hUs : unitarySphereAction U (standardSphere n) = ψ := Subtype.ext hU
    have h := overlap_unitarySphereAction U (standardSphere n) θ.1
    rw [hUs] at h
    change ‖overlap ψ (unitarySphereAction U θ.1)‖ < 1
    rw [h]
    exact θ.2⟩
  invFun θ := ⟨(unitarySphereAction U).symm θ.1, by
    have hUs : unitarySphereAction U (standardSphere n) = ψ := Subtype.ext hU
    have h := overlap_unitarySphereAction U (standardSphere n)
      ((unitarySphereAction U).symm θ.1)
    rw [hUs, MeasurableEquiv.apply_symm_apply] at h
    change ‖overlap (standardSphere n) ((unitarySphereAction U).symm θ.1)‖ < 1
    rw [← h]
    exact θ.2⟩
  left_inv θ := Subtype.ext ((unitarySphereAction U).symm_apply_apply θ.1)
  right_inv θ := Subtype.ext ((unitarySphereAction U).apply_symm_apply θ.1)
  measurable_toFun := ((unitarySphereAction U).measurable.comp
    measurable_subtype_coe).subtype_mk
  measurable_invFun := ((unitarySphereAction U).symm.measurable.comp
    measurable_subtype_coe).subtype_mk

@[simp] theorem nondegenerateSphereUnitary_apply {n : ℕ} (U : MatrixUnitary (n + 1))
    {ψ : CSphere (n + 1)}
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1)))
    (θ : NondegenerateSphere (standardSphere n)) :
    (nondegenerateSphereUnitary U hU θ).1 = unitarySphereAction U θ.1 := rfl

@[simp] theorem nondegenerateSphereUnitary_symm_apply {n : ℕ} (U : MatrixUnitary (n + 1))
    {ψ : CSphere (n + 1)}
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1)))
    (θ : NondegenerateSphere ψ) :
    ((nondegenerateSphereUnitary U hU).symm θ).1 = (unitarySphereAction U).symm θ.1 := rfl

theorem measurePreserving_nondegenerateSphereUnitary {n : ℕ} (U : MatrixUnitary (n + 1))
    {ψ : CSphere (n + 1)}
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1))) :
    MeasurePreserving (nondegenerateSphereUnitary U hU)
      (nondegenerateSphereMeasure (standardSphere n)) (nondegenerateSphereMeasure ψ) := by
  have hUs : unitarySphereAction U (standardSphere n) = ψ := Subtype.ext hU
  have hpre : (unitarySphereAction U) ⁻¹' {θ : CSphere (n + 1) | ‖overlap ψ θ‖ < 1} =
      {θ : CSphere (n + 1) | ‖overlap (standardSphere n) θ‖ < 1} := by
    ext θ
    have h := overlap_unitarySphereAction U (standardSphere n) θ
    rw [hUs] at h
    change (‖overlap ψ (unitarySphereAction U θ)‖ < 1) ↔ _
    rw [h]
    simp only [Set.mem_ofPred_eq]
  refine ⟨(nondegenerateSphereUnitary U hU).measurable, ?_⟩
  apply (MeasurableEmbedding.subtype_coe (measurableSet_nondegenerateSphere ψ)).map_injective
  refine (Measure.map_map (measurable_subtype_coe : Measurable
    (Subtype.val : NondegenerateSphere ψ → CSphere (n + 1)))
    (nondegenerateSphereUnitary U hU).measurable).trans ?_
  have hcomp : (Subtype.val ∘ nondegenerateSphereUnitary U hU) =
      (unitarySphereAction U) ∘
        (Subtype.val : NondegenerateSphere (standardSphere n) → CSphere (n + 1)) := by
    funext θ
    exact nondegenerateSphereUnitary_apply U hU θ
  rw [hcomp]
  rw [← Measure.map_map (unitarySphereAction U).measurable measurable_subtype_coe,
    nondegenerateSphereMeasure_map_subtype_coe_restrict,
    nondegenerateSphereMeasure_map_subtype_coe_restrict, ← hpre,
    ← Measure.restrict_map (unitarySphereAction U).measurable
      (measurableSet_nondegenerateSphere ψ),
    (measurePreserving_unitarySphereAction_fixed U).map_eq]

theorem orthogonalRemainder_unitary {n : ℕ} (U : MatrixUnitary (n + 1))
    {ψ : CSphere (n + 1)}
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1)))
    (θ : NondegenerateSphere (standardSphere n)) :
    orthogonalUnitarySphereEquiv U ψ hU (orthogonalRemainder θ) =
      orthogonalRemainder (nondegenerateSphereUnitary U hU θ) := by
  have hUs : unitarySphereAction U (standardSphere n) = ψ := Subtype.ext hU
  have hov : overlap ψ (nondegenerateSphereUnitary U hU θ).1 =
      overlap (standardSphere n) θ.1 := by
    have h := overlap_unitarySphereAction U (standardSphere n) θ.1
    rw [hUs] at h
    simpa only [nondegenerateSphereUnitary_apply] using h
  apply Subtype.ext
  apply Subtype.ext
  change unitaryAction U (((orthogonalRemainder θ : Metric.sphere
    (0 : (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) 1) :
      (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) : CVector (n + 1)) = _
  rw [orthogonalRemainder_ambient_coe, orthogonalRemainder_ambient_coe, hov,
    map_smul, map_sub, map_smul, hU]
  simp only [nondegenerateSphereUnitary_apply, unitarySphereAction_apply]

theorem orthogonalRemainder_map {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    Measure.map (orthogonalRemainder (ψ := ψ)) (nondegenerateSphereMeasure ψ) =
      sphereProbability (ℂ ∙ (ψ : CVector N))ᗮ := by
  cases N with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    let U : MatrixUnitary (n + 1) := Classical.choose
      (exists_unitarySphereAction_eq (standardSphere n) ψ)
    have hUs : unitarySphereAction U (standardSphere n) = ψ := by
      exact Classical.choose_spec (exists_unitarySphereAction_eq (standardSphere n) ψ)
    have hU : unitaryAction U (standardSphere n : CVector (n + 1)) =
        (ψ : CVector (n + 1)) := by
      have h := congrArg (fun χ : CSphere (n + 1) => (χ : CVector (n + 1))) hUs
      simpa only [unitarySphereAction_apply] using h
    have htransports :
        (Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
          (complexSphereMeasure n) =
            sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) ∧
        (Measure.map (linearIsometrySphereEquiv (orthogonalTailRealEquiv n ψ))
          (complexSphereMeasure n) = sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ) :=
      letI : InnerProductSpace ℝ (CVector n) :=
        PiLp.innerProductSpace (fun _ : Fin n => ℂ)
      haveI := nontrivial_orthogonalTail hn ψ
      ⟨((measurePreserving_sphereProbability_equiv (standardOrthogonalRealEquiv n)).map_eq),
        ((measurePreserving_sphereProbability_equiv (orthogonalTailRealEquiv n ψ)).map_eq)⟩
    have hcompTransport : Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
        (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) =
          sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := by
      calc
        Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
            (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) =
          Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
            (Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
              (complexSphereMeasure n)) := by rw [htransports.1]
        _ = Measure.map ((orthogonalUnitarySphereEquiv U ψ hU) ∘
            (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n)))
            (complexSphereMeasure n) :=
          Measure.map_map (orthogonalUnitarySphereEquiv U ψ hU).measurable
            (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n)).measurable
        _ = Measure.map (linearIsometrySphereEquiv (orthogonalTailRealEquiv n ψ))
            (complexSphereMeasure n) := by
          congr 1
        _ = sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := htransports.2
    calc
      Measure.map (orthogonalRemainder (ψ := ψ)) (nondegenerateSphereMeasure ψ) =
        Measure.map (orthogonalRemainder (ψ := ψ))
          (Measure.map (nondegenerateSphereUnitary U hU)
            (nondegenerateSphereMeasure (standardSphere n))) := by
              rw [(measurePreserving_nondegenerateSphereUnitary U hU).map_eq]
      _ = Measure.map ((orthogonalRemainder (ψ := ψ)) ∘
          (nondegenerateSphereUnitary U hU))
          (nondegenerateSphereMeasure (standardSphere n)) :=
        Measure.map_map (measurable_orthogonalRemainder ψ)
          (nondegenerateSphereUnitary U hU).measurable
      _ = Measure.map ((orthogonalUnitarySphereEquiv U ψ hU) ∘
          (orthogonalRemainder (ψ := standardSphere n)))
          (nondegenerateSphereMeasure (standardSphere n)) := by
        apply Measure.map_congr
        exact ae_of_all _ fun θ => (orthogonalRemainder_unitary U hU θ).symm
      _ = Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
          (Measure.map (orthogonalRemainder (ψ := standardSphere n))
            (nondegenerateSphereMeasure (standardSphere n))) := by
        rw [Measure.map_map (orthogonalUnitarySphereEquiv U ψ hU).measurable
          (measurable_orthogonalRemainder (standardSphere n))]
      _ = Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
          (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) := by
        rw [standard_orthogonalRemainder_map hn]
      _ = sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := hcompTransport

private theorem overlap_orthogonalRemainder_map_unitary {n : ℕ} (hn : 0 < n)
    (ψ : CSphere (n + 1)) (U : MatrixUnitary (n + 1))
    (hU : unitaryAction U (standardSphere n : CVector (n + 1)) = (ψ : CVector (n + 1)))
    (hcompTransport : Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
      (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) =
        sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ) :
    Measure.map (fun θ : NondegenerateSphere ψ => (overlap ψ θ.1, orthogonalRemainder θ))
      (nondegenerateSphereMeasure ψ) =
      (Measure.map (overlap ψ) (complexSphereMeasure (n + 1))).prod
        (sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ) := by
  have hUs : unitarySphereAction U (standardSphere n) = ψ := Subtype.ext hU
  have hov : (overlap ψ) ∘ (unitarySphereAction U) = overlap (standardSphere n) := by
    funext θ
    have h := overlap_unitarySphereAction U (standardSphere n) θ
    rw [hUs] at h
    exact h
  have hover : Measure.map (overlap ψ) (complexSphereMeasure (n + 1)) =
      Measure.map (overlap (standardSphere n)) (complexSphereMeasure (n + 1)) := by
    calc
      Measure.map (overlap ψ) (complexSphereMeasure (n + 1)) =
        Measure.map (overlap ψ) (Measure.map (unitarySphereAction U)
          (complexSphereMeasure (n + 1))) := by
            rw [(measurePreserving_unitarySphereAction_fixed U).map_eq]
      _ = Measure.map ((overlap ψ) ∘ (unitarySphereAction U))
          (complexSphereMeasure (n + 1)) :=
        Measure.map_map (measurable_overlap ψ) (unitarySphereAction U).measurable
      _ = Measure.map (overlap (standardSphere n)) (complexSphereMeasure (n + 1)) := by
        rw [hov]
  have hstd := standard_overlap_orthogonalRemainder_map hn
  have hpair : Measurable (fun θ : NondegenerateSphere ψ =>
      (overlap ψ θ.1, orthogonalRemainder θ)) :=
    ((measurable_overlap ψ).comp measurable_subtype_coe).prodMk
      (measurable_orthogonalRemainder ψ)
  calc
    Measure.map (fun θ : NondegenerateSphere ψ => (overlap ψ θ.1, orthogonalRemainder θ))
        (nondegenerateSphereMeasure ψ) =
      Measure.map (fun θ : NondegenerateSphere ψ => (overlap ψ θ.1, orthogonalRemainder θ))
        (Measure.map (nondegenerateSphereUnitary U hU)
          (nondegenerateSphereMeasure (standardSphere n))) := by
            rw [(measurePreserving_nondegenerateSphereUnitary U hU).map_eq]
    _ = Measure.map ((fun θ : NondegenerateSphere ψ =>
        (overlap ψ θ.1, orthogonalRemainder θ)) ∘ (nondegenerateSphereUnitary U hU))
        (nondegenerateSphereMeasure (standardSphere n)) :=
      Measure.map_map hpair (nondegenerateSphereUnitary U hU).measurable
    _ = Measure.map ((Prod.map id (orthogonalUnitarySphereEquiv U ψ hU)) ∘
        (fun θ : NondegenerateSphere (standardSphere n) =>
          (overlap (standardSphere n) θ.1, orthogonalRemainder θ)))
        (nondegenerateSphereMeasure (standardSphere n)) := by
      apply Measure.map_congr
      apply ae_of_all _
      intro θ
      apply Prod.ext
      · have h := overlap_unitarySphereAction U (standardSphere n) θ.1
        rw [hUs] at h
        exact h
      · exact (orthogonalRemainder_unitary U hU θ).symm
    _ = Measure.map (Prod.map id (orthogonalUnitarySphereEquiv U ψ hU))
        (Measure.map (fun θ : NondegenerateSphere (standardSphere n) =>
          (overlap (standardSphere n) θ.1, orthogonalRemainder θ))
          (nondegenerateSphereMeasure (standardSphere n))) := by
      simpa only [Function.comp_def] using
        (Measure.map_map (measurable_id.prodMap
          (orthogonalUnitarySphereEquiv U ψ hU).measurable)
          (((measurable_overlap (standardSphere n)).comp measurable_subtype_coe).prodMk
            (measurable_orthogonalRemainder (standardSphere n)))).symm
    _ = Measure.map (Prod.map id (orthogonalUnitarySphereEquiv U ψ hU))
        ((Measure.map (overlap (standardSphere n)) (complexSphereMeasure (n + 1))).prod
          (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ)) := by
      rw [hstd]
    _ = (Measure.map id (Measure.map (overlap (standardSphere n))
          (complexSphereMeasure (n + 1)))).prod
        (Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
          (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ)) :=
      (Measure.map_prod_map _ _ measurable_id
        (orthogonalUnitarySphereEquiv U ψ hU).measurable).symm
    _ = (Measure.map (overlap ψ) (complexSphereMeasure (n + 1))).prod
        (sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ) := by
      rw [Measure.map_id, hcompTransport, hover]

theorem indepFun_overlap_orthogonalRemainder {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    IndepFun (fun θ : NondegenerateSphere ψ => overlap ψ θ.1)
      (orthogonalRemainder (ψ := ψ)) (nondegenerateSphereMeasure ψ) := by
  cases N with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    let U : MatrixUnitary (n + 1) := Classical.choose
      (exists_unitarySphereAction_eq (standardSphere n) ψ)
    have hUs : unitarySphereAction U (standardSphere n) = ψ := by
      exact Classical.choose_spec (exists_unitarySphereAction_eq (standardSphere n) ψ)
    have hU : unitaryAction U (standardSphere n : CVector (n + 1)) =
        (ψ : CVector (n + 1)) := by
      have h := congrArg (fun χ : CSphere (n + 1) => (χ : CVector (n + 1))) hUs
      simpa only [unitarySphereAction_apply] using h
    have htransports :
        (Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
          (complexSphereMeasure n) =
            sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) ∧
        (Measure.map (linearIsometrySphereEquiv (orthogonalTailRealEquiv n ψ))
          (complexSphereMeasure n) = sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ) :=
      letI : InnerProductSpace ℝ (CVector n) :=
        PiLp.innerProductSpace (fun _ : Fin n => ℂ)
      haveI := nontrivial_orthogonalTail hn ψ
      ⟨((measurePreserving_sphereProbability_equiv (standardOrthogonalRealEquiv n)).map_eq),
        ((measurePreserving_sphereProbability_equiv (orthogonalTailRealEquiv n ψ)).map_eq)⟩
    have hcompTransport : Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
        (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) =
          sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := by
      calc
        Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
            (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) =
          Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
            (Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
              (complexSphereMeasure n)) := by rw [htransports.1]
        _ = Measure.map ((orthogonalUnitarySphereEquiv U ψ hU) ∘
            (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n)))
            (complexSphereMeasure n) :=
          Measure.map_map (orthogonalUnitarySphereEquiv U ψ hU).measurable
            (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n)).measurable
        _ = Measure.map (linearIsometrySphereEquiv (orthogonalTailRealEquiv n ψ))
            (complexSphereMeasure n) := by congr 1
        _ = sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := htransports.2
    have hjoint := overlap_orthogonalRemainder_map_unitary hn ψ U hU hcompTransport
    have hover : Measure.map (fun θ : NondegenerateSphere ψ => overlap ψ θ.1)
        (nondegenerateSphereMeasure ψ) = Measure.map (overlap ψ) (complexSphereMeasure (n + 1)) := by
      rw [← nondegenerateSphereMeasure_map_subtype_coe (by omega) ψ,
        Measure.map_map (measurable_overlap ψ) measurable_subtype_coe]
      simp only [Function.comp_def]
    have hsource : IsProbabilityMeasure (nondegenerateSphereMeasure ψ) :=
      ⟨nondegenerateSphereMeasure_univ (by omega) ψ⟩
    have hiff :=
      letI := hsource
      indepFun_iff_map_prod_eq_prod_map_map (μ := nondegenerateSphereMeasure ψ)
        ((measurable_overlap ψ).comp measurable_subtype_coe).aemeasurable
        (measurable_orthogonalRemainder ψ).aemeasurable
    apply hiff.2
    simp only [Function.comp_def]
    rw [hjoint, hover, orthogonalRemainder_map (by omega) ψ]

theorem overlap_orthogonalRemainder_map {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    Measure.map (fun θ : NondegenerateSphere ψ =>
      (overlap ψ θ.1, orthogonalRemainder θ)) (nondegenerateSphereMeasure ψ) =
      (Measure.map (overlap ψ) (complexSphereMeasure N)).prod
        (sphereProbability (ℂ ∙ (ψ : CVector N))ᗮ) := by
  cases N with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    let U : MatrixUnitary (n + 1) := Classical.choose
      (exists_unitarySphereAction_eq (standardSphere n) ψ)
    have hUs : unitarySphereAction U (standardSphere n) = ψ := by
      exact Classical.choose_spec (exists_unitarySphereAction_eq (standardSphere n) ψ)
    have hU : unitaryAction U (standardSphere n : CVector (n + 1)) =
        (ψ : CVector (n + 1)) := by
      have h := congrArg (fun χ : CSphere (n + 1) => (χ : CVector (n + 1))) hUs
      simpa only [unitarySphereAction_apply] using h
    have htransports :
        (Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
          (complexSphereMeasure n) =
            sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) ∧
        (Measure.map (linearIsometrySphereEquiv (orthogonalTailRealEquiv n ψ))
          (complexSphereMeasure n) = sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ) :=
      letI : InnerProductSpace ℝ (CVector n) :=
        PiLp.innerProductSpace (fun _ : Fin n => ℂ)
      haveI := nontrivial_orthogonalTail hn ψ
      ⟨((measurePreserving_sphereProbability_equiv (standardOrthogonalRealEquiv n)).map_eq),
        ((measurePreserving_sphereProbability_equiv (orthogonalTailRealEquiv n ψ)).map_eq)⟩
    have hcompTransport : Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
        (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) =
          sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := by
      calc
        Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
            (sphereProbability (ℂ ∙ (standardSphere n : CVector (n + 1)))ᗮ) =
          Measure.map (orthogonalUnitarySphereEquiv U ψ hU)
            (Measure.map (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n))
              (complexSphereMeasure n)) := by rw [htransports.1]
        _ = Measure.map ((orthogonalUnitarySphereEquiv U ψ hU) ∘
            (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n)))
            (complexSphereMeasure n) :=
          Measure.map_map (orthogonalUnitarySphereEquiv U ψ hU).measurable
            (linearIsometrySphereEquiv (standardOrthogonalRealEquiv n)).measurable
        _ = Measure.map (linearIsometrySphereEquiv (orthogonalTailRealEquiv n ψ))
            (complexSphereMeasure n) := by congr 1
        _ = sphereProbability (ℂ ∙ (ψ : CVector (n + 1)))ᗮ := htransports.2
    exact overlap_orthogonalRemainder_map_unitary hn ψ U hU hcompTransport

/-- Exact normalization for the first Beta shape parameter equal to one. -/
theorem one_div_beta_one {b : ℝ} (hb : 0 < b) : 1 / beta 1 b = b := by
  unfold beta
  rw [Real.Gamma_one, one_mul, show 1 + b = b + 1 by ring, Real.Gamma_add_one hb.ne']
  have hG : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  field_simp

theorem betaPDF_one_succ {n : ℕ} {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    betaPDF 1 (n + 1) x = ENNReal.ofReal ((n + 1 : ℝ) * (1 - x) ^ n) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [betaPDF_of_pos_lt_one hx hx1, one_div_beta_one hn]
  simp only [sub_self, Real.rpow_zero, mul_one, add_sub_cancel_right,
    Real.rpow_natCast]

theorem integral_one_sub_pow_tail {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫ x in Set.Ioo (t ^ 2) 1, (n + 1 : ℝ) * (1 - x) ^ n =
      (1 - t ^ 2) ^ (n + 1) := by
  have ha : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) 1]
  simp [integral_pow]
  field_simp

/-- Exact Beta-density tail integral, with no spherical concentration input. -/
theorem beta_one_tail {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    betaMeasure 1 (n + 1) {x : ℝ | t ^ 2 < x} =
      ENNReal.ofReal ((1 - t ^ 2) ^ (n + 1)) := by
  have ha : t ^ 2 < 1 := by nlinarith [sq_nonneg t]
  have hnonneg : 0 ≤ (n + 1 : ℝ) := by positivity
  have hfi : IntegrableOn (fun x : ℝ => (n + 1 : ℝ) * (1 - x) ^ n)
      (Set.Ioo (t ^ 2) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
    exact (by fun_prop : Continuous fun x : ℝ => (n + 1 : ℝ) * (1 - x) ^ n).intervalIntegrable _ _
  change betaMeasure 1 (n + 1) (Set.Ioi (t ^ 2)) = _
  rw [betaMeasure_apply_Ioo _ _ measurableSet_Ioi, setLIntegral_indicator measurableSet_Ioi]
  have hset : Set.Ioi (t ^ 2) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (t ^ 2) 1 := by
    ext x
    constructor
    · rintro ⟨hxt, hx0, hx1⟩
      exact ⟨hxt, hx1⟩
    · intro hx
      exact ⟨hx.1, lt_of_le_of_lt (sq_nonneg t) hx.1, hx.2⟩
  rw [hset]
  calc
    (∫⁻ x in Set.Ioo (t ^ 2) 1, betaPDF 1 (n + 1) x) =
        ∫⁻ x in Set.Ioo (t ^ 2) 1, ENNReal.ofReal ((n + 1 : ℝ) * (1 - x) ^ n) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      exact betaPDF_one_succ (lt_of_le_of_lt (sq_nonneg t) hx.1) hx.2
    _ = ENNReal.ofReal (∫ x in Set.Ioo (t ^ 2) 1, (n + 1 : ℝ) * (1 - x) ^ n) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hfi
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg hnonneg (pow_nonneg (sub_nonneg.2 hx.2.le) _)
    _ = ENNReal.ofReal ((1 - t ^ 2) ^ (n + 1)) := by
      exact congrArg ENNReal.ofReal (integral_one_sub_pow_tail ht0 ht1)

theorem overlap_tail_one_lt_one (ψ : CSphere 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    complexSphereMeasure 1 {θ | t < ‖overlap ψ θ‖} =
      ENNReal.ofReal ((1 - t ^ 2) ^ (1 - 1)) := by
  have ht : |t| < 1 := by
    rw [abs_of_nonneg ht0]
    exact ht1
  have hevent : {θ : CSphere 1 | t < ‖overlap ψ θ‖} = Set.univ := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, norm_overlap_one]
    simpa only [abs_of_nonneg ht0] using ht
  rw [hevent, complexSphereMeasure_univ (by norm_num)]
  simp

/-- Complete exact spherical-overlap tail for `0 < N` and `0 ≤ t < 1`. -/
theorem complexSphereMeasure_overlap_tail {N : ℕ} (hN : 0 < N) (ψ : CSphere N)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    complexSphereMeasure N {θ | t < ‖overlap ψ θ‖} =
      ENNReal.ofReal ((1 - t ^ 2) ^ (N - 1)) := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact overlap_tail_one_lt_one ψ ht0 ht1
    | succ n =>
      have hN' : 1 < n + 2 := by omega
      have hf : Measurable (fun θ : CSphere (n + 2) => ‖overlap ψ θ‖ ^ 2) := by
        unfold overlap
        fun_prop
      have hpre : {θ : CSphere (n + 2) | t < ‖overlap ψ θ‖} =
          (fun θ : CSphere (n + 2) => ‖overlap ψ θ‖ ^ 2) ⁻¹' Set.Ioi (t ^ 2) := by
        ext θ
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        exact (sq_lt_sq₀ ht0 (norm_nonneg _)).symm
      calc
        complexSphereMeasure (n + 2) {θ | t < ‖overlap ψ θ‖} =
            complexSphereMeasure (n + 2)
              ((fun θ : CSphere (n + 2) => ‖overlap ψ θ‖ ^ 2) ⁻¹' Set.Ioi (t ^ 2)) := by
          rw [hpre]
        _ = Measure.map (fun θ : CSphere (n + 2) => ‖overlap ψ θ‖ ^ 2)
            (complexSphereMeasure (n + 2)) (Set.Ioi (t ^ 2)) := by
          rw [Measure.map_apply hf measurableSet_Ioi]
        _ = betaMeasure 1 (((n + 2 : ℕ) : ℝ) - 1) (Set.Ioi (t ^ 2)) := by
          rw [complexSphereMeasure_map_norm_overlap_sq hN']
        _ = betaMeasure 1 (n + 1) (Set.Ioi (t ^ 2)) := by
          have hparam : ((n + 2 : ℕ) : ℝ) - 1 = (n + 1 : ℝ) := by
            push_cast
            ring
          rw [hparam]
        _ = ENNReal.ofReal ((1 - t ^ 2) ^ (n + 1)) := beta_one_tail ht0 ht1
        _ = ENNReal.ofReal ((1 - t ^ 2) ^ (n + 2 - 1)) := by simp

/-- Complete closed-range spherical-overlap tail for `1 < N` and `0 ≤ t ≤ 1`. -/
theorem complexSphereMeasure_overlap_tail_of_one_lt {N : ℕ} (hN : 1 < N) (ψ : CSphere N)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    complexSphereMeasure N {θ | t < ‖overlap ψ θ‖} =
      ENNReal.ofReal ((1 - t ^ 2) ^ (N - 1)) := by
  by_cases ht : t < 1
  · exact complexSphereMeasure_overlap_tail (by omega) ψ ht0 ht
  · have hteq : t = 1 := le_antisymm ht1 (le_of_not_gt ht)
    subst t
    have hevent : {θ : CSphere N | (1 : ℝ) < ‖overlap ψ θ‖} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_lt_of_ge (norm_overlap_le_one ψ θ)
    rw [hevent]
    have hpow : 0 < N - 1 := by omega
    simp [hpow.ne']

/-- At `N = 1, t = 1`, the strict event is empty although Lean's `0 ^ 0` is one. -/
theorem overlap_tail_one_one_counterexample (ψ : CSphere 1) :
    complexSphereMeasure 1 {θ | (1 : ℝ) < ‖overlap ψ θ‖} = 0 ∧
      ENNReal.ofReal ((1 - (1 : ℝ) ^ 2) ^ (1 - 1)) = 1 := by
  constructor
  · have hevent : {θ : CSphere 1 | (1 : ℝ) < ‖overlap ψ θ‖} = ∅ := by
      ext θ
      simp [norm_overlap_one]
    rw [hevent]
    simp
  · norm_num

end

end Tensorization.HaarGaussian
