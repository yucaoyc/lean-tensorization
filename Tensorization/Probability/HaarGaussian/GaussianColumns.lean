module

public import Tensorization.Probability.HaarGaussian.GaussianPolar
public import Tensorization.Core.Matrix
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.ProductMeasure

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

abbrev gaussianColumns (N D : ℕ) : Measure (Fin D → CVector N) :=
  Measure.pi (fun _ : Fin D => complexGaussian N)

abbrev GaussianColumnsNonzero (N D : ℕ) :=
  {z : Fin D → CVector N // ∀ j, z j ≠ 0}

noncomputable def gaussianColumnsNonzeroMeasure (N D : ℕ) :
    Measure (GaussianColumnsNonzero N D) :=
  (gaussianColumns N D).comap Subtype.val

theorem measurePreserving_gaussianColumns_eval (N D : ℕ) (j : Fin D) :
    MeasurePreserving (Function.eval j) (gaussianColumns N D) (complexGaussian N) :=
  measurePreserving_eval (fun _ : Fin D => complexGaussian N) j

theorem iIndepFun_gaussianColumns (N D : ℕ) :
    iIndepFun (fun j (z : Fin D → CVector N) => z j) (gaussianColumns N D) :=
  iIndepFun_pi (fun _ => aemeasurable_id)

theorem iIndepFun_gaussianSquaredLengths (N D : ℕ) :
    iIndepFun (fun j (z : Fin D → CVector N) => ‖z j‖ ^ 2) (gaussianColumns N D) :=
  (iIndepFun_gaussianColumns N D).comp (fun _ x => ‖x‖ ^ 2)
    (fun _ => measurable_norm.pow_const 2)

theorem gaussianColumns_eventually_nonzero {N D : ℕ} (hN : 0 < N) :
    ∀ᵐ z ∂gaussianColumns N D, ∀ j, z j ≠ 0 := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact ae_all_iff.2 fun j => Measure.ae_eval_ne (fun _ : Fin D => complexGaussian N) j 0

theorem gaussianColumnsNonzeroMeasure_map_subtype_coe_eq {N D : ℕ} (hN : 0 < N) :
    Measure.map (Subtype.val : GaussianColumnsNonzero N D → Fin D → CVector N)
      (gaussianColumnsNonzeroMeasure N D) = gaussianColumns N D := by
  have hS : MeasurableSet {z : Fin D → CVector N | ∀ j, z j ≠ 0} := by
    rw [show {z : Fin D → CVector N | ∀ j, z j ≠ 0} =
      Set.univ.pi (fun _ : Fin D => ({0}ᶜ : Set (CVector N))) by ext z; simp]
    exact MeasurableSet.pi Set.countable_univ (fun _ _ => (measurableSet_singleton 0).compl)
  calc
    Measure.map (Subtype.val : GaussianColumnsNonzero N D → Fin D → CVector N)
        (gaussianColumnsNonzeroMeasure N D) =
        (gaussianColumns N D).restrict {z | ∀ j, z j ≠ 0} :=
      map_comap_subtype_coe hS _
    _ = gaussianColumns N D :=
      Measure.restrict_eq_self_of_ae_mem (gaussianColumns_eventually_nonzero hN)

theorem gaussianColumnsNonzeroMeasure_univ {N D : ℕ} (hN : 0 < N) :
    gaussianColumnsNonzeroMeasure N D Set.univ = 1 := by
  have h := congrArg (fun μ : Measure (Fin D → CVector N) => μ Set.univ)
    (gaussianColumnsNonzeroMeasure_map_subtype_coe_eq hN)
  simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using h

noncomputable instance instIsProbabilityMeasureGaussianColumnsNonzero
    (N D : ℕ) [NeZero N] : IsProbabilityMeasure (gaussianColumnsNonzeroMeasure N D) where
  measure_univ := gaussianColumnsNonzeroMeasure_univ (Nat.pos_of_ne_zero (NeZero.ne N))

noncomputable def nonzeroColumnsPiEquiv (N D : ℕ) : GaussianColumnsNonzero N D ≃ᵐ
    (Fin D → ({0}ᶜ : Set (CVector N))) where
  toFun z j := ⟨z.1 j, by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using z.2 j⟩
  invFun x := ⟨fun j => (x j).1, fun j => by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using (x j).2⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv x := by funext j; apply Subtype.ext; rfl
  measurable_toFun := Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (Measurable.of_eval fun j =>
    measurable_subtype_coe.comp (measurable_pi_apply j)).subtype_mk

noncomputable def columnPolar {N D : ℕ} (z : GaussianColumnsNonzero N D) :
    (Fin D → CSphere N) × (Fin D → Set.Ioi (0 : ℝ)) :=
  (fun j => (homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩).1,
   fun j => (homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩).2)

noncomputable def columnPolarEquiv (N D : ℕ) : GaussianColumnsNonzero N D ≃ᵐ
    (Fin D → CSphere N) × (Fin D → Set.Ioi (0 : ℝ)) :=
  (nonzeroColumnsPiEquiv N D).trans
    ((MeasurableEquiv.piCongrRight fun _ : Fin D =>
      (homeomorphUnitSphereProd (CVector N)).toMeasurableEquiv).trans
        (MeasurableEquiv.arrowProdEquivProdArrow (CSphere N) (Set.Ioi (0 : ℝ)) (Fin D)))

theorem columnPolarEquiv_apply (N D : ℕ) (z : GaussianColumnsNonzero N D) :
    columnPolarEquiv N D z = columnPolar z := rfl

theorem measurable_columnPolar (N D : ℕ) : Measurable (columnPolar (N := N) (D := D)) := by
  have hfun : (columnPolar (N := N) (D := D)) = columnPolarEquiv N D := by
    funext z
    exact (columnPolarEquiv_apply N D z).symm
  rw [hfun]
  exact (columnPolarEquiv N D).measurable

theorem map_nonzeroColumns_subtypePi {N D : ℕ} :
    Measure.map (nonzeroColumnsPiEquiv N D) (gaussianColumnsNonzeroMeasure N D) =
      Measure.pi (fun _ : Fin D => complexGaussianNonzero N) := by
  let e := nonzeroColumnsPiEquiv N D
  have hS : MeasurableSet {z : Fin D → CVector N | ∀ j, z j ≠ 0} := by
    rw [show {z : Fin D → CVector N | ∀ j, z j ≠ 0} =
      Set.univ.pi (fun _ : Fin D => ({0}ᶜ : Set (CVector N))) by ext z; simp]
    exact MeasurableSet.pi Set.countable_univ (fun _ _ => (measurableSet_singleton 0).compl)
  let valPi : (Fin D → ({0}ᶜ : Set (CVector N))) → (Fin D → CVector N) := fun f j => (f j).1
  have hval : MeasurableEmbedding valPi := by
    have he : valPi = Subtype.val ∘ e.symm := rfl
    rw [he]
    exact (MeasurableEmbedding.subtype_coe hS).comp e.symm.measurableEmbedding
  apply hval.map_injective
  change Measure.map valPi (Measure.map e (gaussianColumnsNonzeroMeasure N D)) = _
  rw [Measure.map_map hval.measurable e.measurable]
  have hcomp : valPi ∘ e =
      (Subtype.val : GaussianColumnsNonzero N D → Fin D → CVector N) := rfl
  rw [hcomp]
  change Measure.map (Subtype.val : GaussianColumnsNonzero N D → Fin D → CVector N)
    ((gaussianColumns N D).comap Subtype.val) = _
  refine (map_comap_subtype_coe hS (gaussianColumns N D)).trans ?_
  change (gaussianColumns N D).restrict {z | ∀ j, z j ≠ 0} =
    Measure.map (fun f j => (f j).1) (Measure.pi fun _ : Fin D => complexGaussianNonzero N)
  rw [show {z : Fin D → CVector N | ∀ j, z j ≠ 0} =
    Set.univ.pi (fun _ : Fin D => ({0}ᶜ : Set (CVector N))) by ext z; simp]
  have hmp : MeasurePreserving (fun f j => (f j).1)
      (Measure.pi fun _ : Fin D => complexGaussianNonzero N)
      (Measure.pi fun _ : Fin D => (complexGaussian N).restrict {0}ᶜ) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ =>
      ⟨measurable_subtype_coe, complexGaussianNonzero_map_subtype_coe N⟩
  exact (Measure.restrict_pi_pi (fun _ : Fin D => complexGaussian N)
    (fun _ => ({0}ᶜ : Set (CVector N)))).trans hmp.map_eq.symm

theorem map_nonzeroColumns_polarPairs {N D : ℕ} (hN : 0 < N) :
    Measure.map (fun z : GaussianColumnsNonzero N D =>
      fun j => homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩)
      (gaussianColumnsNonzeroMeasure N D) =
        Measure.pi (fun _ : Fin D => (complexSphereMeasure N).prod (complexRadiusMeasure N)) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hpolar : MeasurePreserving (fun x : (Fin D → ({0}ᶜ : Set (CVector N))) =>
      fun j => homeomorphUnitSphereProd (CVector N) (x j))
      (Measure.pi fun _ : Fin D => complexGaussianNonzero N)
      (Measure.pi fun _ : Fin D => (complexSphereMeasure N).prod (complexRadiusMeasure N)) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ =>
      ⟨(homeomorphUnitSphereProd (CVector N)).measurable, complexGaussianNonzero_map_polar hN⟩
  change Measure.map ((fun x : (Fin D → ({0}ᶜ : Set (CVector N))) =>
    fun j => homeomorphUnitSphereProd (CVector N) (x j)) ∘ (nonzeroColumnsPiEquiv N D))
    (gaussianColumnsNonzeroMeasure N D) = _
  rw [← Measure.map_map hpolar.measurable
    (nonzeroColumnsPiEquiv N D).measurable, map_nonzeroColumns_subtypePi]
  exact hpolar.map_eq

theorem columnPolar_map {N D : ℕ} (hN : 0 < N) :
    Measure.map (columnPolar (N := N) (D := D)) (gaussianColumnsNonzeroMeasure N D) =
      (Measure.pi fun _ : Fin D => complexSphereMeasure N).prod
        (Measure.pi fun _ : Fin D => complexRadiusMeasure N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have harrow := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
    (CSphere N) (Set.Ioi (0 : ℝ)) (Fin D)
    (fun _ => complexSphereMeasure N) (fun _ => complexRadiusMeasure N)
  have hpairmeas : Measurable (fun z : GaussianColumnsNonzero N D =>
      fun j => homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩) := by
    apply Measurable.of_eval
    intro j
    exact (homeomorphUnitSphereProd (CVector N)).measurable.comp
      (((measurable_pi_apply j).comp measurable_subtype_coe).subtype_mk)
  change Measure.map ((MeasurableEquiv.arrowProdEquivProdArrow
    (CSphere N) (Set.Ioi (0 : ℝ)) (Fin D)) ∘
      (fun z : GaussianColumnsNonzero N D =>
        fun j => homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩))
    (gaussianColumnsNonzeroMeasure N D) = _
  rw [← Measure.map_map harrow.measurable hpairmeas, map_nonzeroColumns_polarPairs hN]
  exact harrow.map_eq

theorem columnDirections_map {N D : ℕ} (hN : 0 < N) :
    Measure.map (fun z : GaussianColumnsNonzero N D => (columnPolar z).1)
      (gaussianColumnsNonzeroMeasure N D) =
        Measure.pi (fun _ : Fin D => complexSphereMeasure N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  change Measure.map (Prod.fst ∘ columnPolar) (gaussianColumnsNonzeroMeasure N D) = _
  rw [← Measure.map_map measurable_fst (measurable_columnPolar N D),
    columnPolar_map hN, Measure.map_fst_prod, measure_univ, one_smul]

theorem columnRadii_map {N D : ℕ} (hN : 0 < N) :
    Measure.map (fun z : GaussianColumnsNonzero N D => (columnPolar z).2)
      (gaussianColumnsNonzeroMeasure N D) =
        Measure.pi (fun _ : Fin D => complexRadiusMeasure N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  change Measure.map (Prod.snd ∘ columnPolar) (gaussianColumnsNonzeroMeasure N D) = _
  rw [← Measure.map_map measurable_snd (measurable_columnPolar N D),
    columnPolar_map hN, Measure.map_snd_prod, measure_univ, one_smul]

theorem columnDirection_map {N D : ℕ} (hN : 0 < N) (j : Fin D) :
    Measure.map (fun z : GaussianColumnsNonzero N D => (columnPolar z).1 j)
      (gaussianColumnsNonzeroMeasure N D) = complexSphereMeasure N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  change Measure.map (Function.eval j ∘ (fun z : GaussianColumnsNonzero N D =>
    (columnPolar z).1)) (gaussianColumnsNonzeroMeasure N D) = _
  exact ((measurePreserving_eval (fun _ : Fin D => complexSphereMeasure N) j).comp
    ⟨measurable_fst.comp (measurable_columnPolar N D), columnDirections_map hN⟩).map_eq

theorem columnRadius_map {N D : ℕ} (hN : 0 < N) (j : Fin D) :
    Measure.map (fun z : GaussianColumnsNonzero N D => (columnPolar z).2 j)
      (gaussianColumnsNonzeroMeasure N D) = complexRadiusMeasure N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  change Measure.map (Function.eval j ∘ (fun z : GaussianColumnsNonzero N D =>
    (columnPolar z).2)) (gaussianColumnsNonzeroMeasure N D) = _
  exact ((measurePreserving_eval (fun _ : Fin D => complexRadiusMeasure N) j).comp
    ⟨measurable_snd.comp (measurable_columnPolar N D), columnRadii_map hN⟩).map_eq

theorem columnPolarPair_map {N D : ℕ} (hN : 0 < N) (j : Fin D) :
    Measure.map (fun z : GaussianColumnsNonzero N D =>
      homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩)
      (gaussianColumnsNonzeroMeasure N D) =
        (complexSphereMeasure N).prod (complexRadiusMeasure N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hpairmeas : Measurable (fun z : GaussianColumnsNonzero N D =>
      fun j => homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩) := by
    apply Measurable.of_eval
    intro j
    exact (homeomorphUnitSphereProd (CVector N)).measurable.comp
      (((measurable_pi_apply j).comp measurable_subtype_coe).subtype_mk)
  change Measure.map (Function.eval j ∘ (fun z : GaussianColumnsNonzero N D =>
    fun j => homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩))
    (gaussianColumnsNonzeroMeasure N D) = _
  exact ((measurePreserving_eval (fun _ : Fin D =>
    (complexSphereMeasure N).prod (complexRadiusMeasure N)) j).comp
      ⟨hpairmeas, map_nonzeroColumns_polarPairs hN⟩).map_eq

theorem iIndepFun_columnDirections {N D : ℕ} (hN : 0 < N) :
    iIndepFun (fun j (z : GaussianColumnsNonzero N D) => (columnPolar z).1 j)
      (gaussianColumnsNonzeroMeasure N D) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  apply (iIndepFun_iff_map_fun_eq_pi_map fun j =>
    ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_columnPolar N D))).aemeasurable).2
  change Measure.map (fun z : GaussianColumnsNonzero N D => (columnPolar z).1)
    (gaussianColumnsNonzeroMeasure N D) = _
  rw [columnDirections_map hN]
  congr 1
  funext j
  exact (columnDirection_map hN j).symm

theorem iIndepFun_columnRadii {N D : ℕ} (hN : 0 < N) :
    iIndepFun (fun j (z : GaussianColumnsNonzero N D) => (columnPolar z).2 j)
      (gaussianColumnsNonzeroMeasure N D) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  apply (iIndepFun_iff_map_fun_eq_pi_map fun j =>
    ((measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_columnPolar N D))).aemeasurable).2
  change Measure.map (fun z : GaussianColumnsNonzero N D => (columnPolar z).2)
    (gaussianColumnsNonzeroMeasure N D) = _
  rw [columnRadii_map hN]
  congr 1
  funext j
  exact (columnRadius_map hN j).symm

theorem iIndepFun_columnPolarPairs {N D : ℕ} (hN : 0 < N) :
    iIndepFun (fun j (z : GaussianColumnsNonzero N D) =>
      homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩)
      (gaussianColumnsNonzeroMeasure N D) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hpairmeas : Measurable (fun z : GaussianColumnsNonzero N D =>
      fun j => homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩) := by
    apply Measurable.of_eval
    intro j
    exact (homeomorphUnitSphereProd (CVector N)).measurable.comp
      (((measurable_pi_apply j).comp measurable_subtype_coe).subtype_mk)
  apply (iIndepFun_iff_map_fun_eq_pi_map fun j =>
    ((measurable_pi_apply j).comp hpairmeas).aemeasurable).2
  change Measure.map (fun z : GaussianColumnsNonzero N D =>
    fun j => homeomorphUnitSphereProd (CVector N) ⟨z.1 j, z.2 j⟩)
    (gaussianColumnsNonzeroMeasure N D) = _
  rw [map_nonzeroColumns_polarPairs hN]
  congr 1
  funext j
  exact (columnPolarPair_map hN j).symm

theorem indepFun_columnDirections_columnRadii {N D : ℕ} (hN : 0 < N) :
    IndepFun (fun z : GaussianColumnsNonzero N D => (columnPolar z).1)
      (fun z => (columnPolar z).2) (gaussianColumnsNonzeroMeasure N D) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fst.comp (measurable_columnPolar N D)).aemeasurable
    (measurable_snd.comp (measurable_columnPolar N D)).aemeasurable).2
  change Measure.map (columnPolar (N := N) (D := D))
    (gaussianColumnsNonzeroMeasure N D) =
      (Measure.map (fun z : GaussianColumnsNonzero N D => (columnPolar z).1)
        (gaussianColumnsNonzeroMeasure N D)).prod
      (Measure.map (fun z : GaussianColumnsNonzero N D => (columnPolar z).2)
        (gaussianColumnsNonzeroMeasure N D))
  rw [columnPolar_map hN, columnDirections_map hN, columnRadii_map hN]

theorem indepFun_columnDirections_columnSquaredLengths {N D : ℕ} (hN : 0 < N) :
    IndepFun (fun z : GaussianColumnsNonzero N D => (columnPolar z).1)
      (fun z j => ‖z.1 j‖ ^ 2) (gaussianColumnsNonzeroMeasure N D) := by
  have h := (indepFun_columnDirections_columnRadii (N := N) (D := D) hN).comp
    measurable_id (Measurable.of_eval fun j =>
      (measurable_subtype_coe.comp (measurable_pi_apply j)).pow_const 2)
  change IndepFun (fun z : GaussianColumnsNonzero N D => (columnPolar z).1)
    (fun z j => ((columnPolar z).2 j : ℝ) ^ 2)
    (gaussianColumnsNonzeroMeasure N D) at h
  have hr : (fun z : GaussianColumnsNonzero N D =>
      fun j => ((columnPolar z).2 j : ℝ) ^ 2) = (fun z j => ‖z.1 j‖ ^ 2) := by
    funext z j
    exact congrArg (· ^ 2) (homeomorphUnitSphereProd_apply_snd_coe (CVector N)
      ⟨z.1 j, z.2 j⟩)
  rw [hr] at h
  exact h

def tensorRealIndexEquiv (N D : ℕ) :
    Fin D × (Fin N × Fin 2) ≃ Fin (N * D) × Fin 2 where
  toFun p := ((tensorFinEquiv N D).symm (p.2.1, p.1), p.2.2)
  invFun q := ((tensorFinEquiv N D q.1).2, ((tensorFinEquiv N D q.1).1, q.2))
  left_inv p := by
    rcases p with ⟨j, i, b⟩
    simp
  right_inv q := by
    rcases q with ⟨k, b⟩
    simp

noncomputable def columnsRealCoordinates (N D : ℕ) :
    (Fin D → CVector N) ≃ᵐ (Fin (N * D) × Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ : Fin D => complexCoordinates N) |>.trans
    ((MeasurableEquiv.curry (Fin D) (Fin N × Fin 2) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (N * D) × Fin 2 => ℝ)
        (tensorRealIndexEquiv N D)))

noncomputable def columnsToGlobal {N D : ℕ} (z : Fin D → CVector N) : CVector (N * D) :=
  WithLp.toLp 2 fun k =>
    WithLp.ofLp (z ((tensorFinEquiv N D k).2)) ((tensorFinEquiv N D k).1)

def totalSquaredLength {N D : ℕ} (z : Fin D → CVector N) : ℝ :=
  ∑ j, ‖z j‖ ^ 2

@[simp] theorem columnsToGlobal_apply {N D : ℕ} (z : Fin D → CVector N)
    (k : Fin (N * D)) :
    WithLp.ofLp (columnsToGlobal z) k =
      WithLp.ofLp (z ((tensorFinEquiv N D k).2)) ((tensorFinEquiv N D k).1) := rfl

theorem columnsRealCoordinates_apply (N D : ℕ) (z : Fin D → CVector N)
    (k : Fin (N * D)) (b : Fin 2) :
    columnsRealCoordinates N D z (k, b) =
      Complex.orthonormalBasisOneI.repr
        (WithLp.ofLp (z ((tensorFinEquiv N D k).2)) ((tensorFinEquiv N D k).1)) b := by
  obtain ⟨⟨j, i, b'⟩, hp⟩ := (tensorRealIndexEquiv N D).surjective (k, b)
  cases hp
  simp only [columnsRealCoordinates, MeasurableEquiv.coe_trans, Function.comp_apply]
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin (N * D) × Fin 2 => ℝ)
    (tensorRealIndexEquiv N D)) _ (tensorRealIndexEquiv N D (j, i, b')) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp only [Equiv.apply_symm_apply]
  change complexCoordinates N (z j) (i, b') = _
  exact complexCoordinates_apply N (z j) i b'

theorem complexCoordinates_columnsToGlobal (N D : ℕ) (z : Fin D → CVector N) :
    complexCoordinates (N * D) (columnsToGlobal z) = columnsRealCoordinates N D z := by
  funext q
  rcases q with ⟨k, b⟩
  rw [complexCoordinates_apply, columnsRealCoordinates_apply, columnsToGlobal_apply]

theorem measurable_columnsToGlobal (N D : ℕ) :
    Measurable (columnsToGlobal (N := N) (D := D)) := by
  have hfun : (columnsToGlobal (N := N) (D := D)) = fun z =>
      (complexCoordinates (N * D)).symm (columnsRealCoordinates N D z) := by
    funext z
    apply (complexCoordinates (N * D)).injective
    rw [MeasurableEquiv.apply_symm_apply, complexCoordinates_columnsToGlobal]
  rw [hfun]
  exact (complexCoordinates (N * D)).symm.measurable.comp
    (columnsRealCoordinates N D).measurable

theorem gaussianColumns_map_coordinates (N D : ℕ) :
    Measure.map (MeasurableEquiv.piCongrRight fun _ : Fin D => complexCoordinates N)
      (gaussianColumns N D) =
        Measure.pi (fun _ : Fin D => Measure.pi fun _ : Fin N × Fin 2 => gaussianReal 0 1) := by
  change Measure.map (fun z j => complexCoordinates N (z j)) (gaussianColumns N D) = _
  rw [gaussianColumns,
    Measure.pi_map_pi (fun _ => (complexCoordinates N).measurable.aemeasurable)]
  congr 1
  funext j
  exact complexGaussian_map_coordinates N

theorem measurePi_map_curry_symm (N D : ℕ) :
    Measure.map (MeasurableEquiv.curry (Fin D) (Fin N × Fin 2) ℝ).symm
      (Measure.pi (fun _ : Fin D => Measure.pi fun _ : Fin N × Fin 2 => gaussianReal 0 1)) =
        Measure.pi (fun _ : Fin D × (Fin N × Fin 2) => gaussianReal 0 1) := by
  simpa only [Measure.infinitePi_eq_pi] using
    (Measure.infinitePi_map_curry_symm
      (X := ℝ) (fun _ : Fin D => fun _ : Fin N × Fin 2 => gaussianReal 0 1))

theorem measurePi_map_tensorRealIndex (N D : ℕ) :
    Measure.map (MeasurableEquiv.piCongrLeft (fun _ : Fin (N * D) × Fin 2 => ℝ)
      (tensorRealIndexEquiv N D))
      (Measure.pi (fun _ : Fin D × (Fin N × Fin 2) => gaussianReal 0 1)) =
        Measure.pi (fun _ : Fin (N * D) × Fin 2 => gaussianReal 0 1) :=
  Measure.pi_map_piCongrLeft (tensorRealIndexEquiv N D) (fun _ => gaussianReal 0 1)

theorem gaussianColumns_map_realCoordinates (N D : ℕ) :
    Measure.map (columnsRealCoordinates N D) (gaussianColumns N D) =
      Measure.pi (fun _ : Fin (N * D) × Fin 2 => gaussianReal 0 1) := by
  rw [columnsRealCoordinates, MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans,
    Function.comp_assoc, ← Measure.map_map (MeasurableEquiv.piCongrLeft _ _).measurable
      ((MeasurableEquiv.curry _ _ _).symm.measurable.comp
        (MeasurableEquiv.piCongrRight _).measurable),
    ← Measure.map_map (MeasurableEquiv.curry _ _ _).symm.measurable
      (MeasurableEquiv.piCongrRight _).measurable,
    gaussianColumns_map_coordinates, measurePi_map_curry_symm, measurePi_map_tensorRealIndex]

theorem gaussianColumns_map_columnsToGlobal (N D : ℕ) :
    Measure.map (columnsToGlobal (N := N) (D := D)) (gaussianColumns N D) =
      complexGaussian (N * D) := by
  apply (complexCoordinates (N * D)).map_measurableEquiv_injective
  rw [Measure.map_map (complexCoordinates (N * D)).measurable
    (measurable_columnsToGlobal N D)]
  simp only [Function.comp_def, complexCoordinates_columnsToGlobal]
  rw [gaussianColumns_map_realCoordinates, complexGaussian_map_coordinates]

theorem norm_columnsToGlobal_sq {N D : ℕ} (z : Fin D → CVector N) :
    ‖columnsToGlobal z‖ ^ 2 = totalSquaredLength z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [columnsToGlobal_apply]
  have hsum := (tensorFinEquiv N D).sum_comp
    (fun p : Fin N × Fin D => ‖WithLp.ofLp (z p.2) p.1‖ ^ 2)
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  unfold totalSquaredLength
  simp_rw [EuclideanSpace.norm_sq_eq]

theorem measurable_totalSquaredLength (N D : ℕ) :
    Measurable (totalSquaredLength (N := N) (D := D)) := by
  unfold totalSquaredLength
  fun_prop

lemma sq_image_Ioi : (fun x : ℝ => x ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    change 0 < r ^ 2
    exact pow_pos (Set.mem_Ioi.1 hr) _
  · intro hx
    exact ⟨Real.sqrt x, Real.sqrt_pos.2 hx, Real.sq_sqrt hx.le⟩

lemma sq_injOn_Ioi : Set.InjOn (fun x : ℝ => x ^ 2) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h := congrArg Real.sqrt hxy
  simpa only [Real.sqrt_sq hx.le, Real.sqrt_sq hy.le] using h

lemma lintegral_sq_Ioi (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal |(2 : ℝ) * x| * g (x ^ 2) =
      ∫⁻ y in Set.Ioi 0, g y := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun x : ℝ => x ^ 2) (f' := fun x => 2 * x) measurableSet_Ioi
    (fun x _hx => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    sq_injOn_Ioi g
  rw [sq_image_Ioi] at h
  exact h.symm

lemma lintegral_indicator_Ioi_of_neg {g : ℝ → ℝ≥0∞}
    (hg : ∀ x < 0, g x = 0) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ x in Set.Ioi 0, s.indicator g x = ∫⁻ x in s, g x := by
  rw [← lintegral_indicator (μ := volume) hs]
  rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
  rw [← lintegral_add_compl (μ := volume) _ measurableSet_Ici]
  have hzero : ∫⁻ x in (Set.Ici (0 : ℝ))ᶜ, s.indicator g x = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ici.compl]
    · rw [lintegral_zero]
    · intro x hx
      simp only [Set.mem_compl_iff, Set.mem_Ici, not_le] at hx
      simp [hg x hx]
  rw [hzero, add_zero]

lemma map_sq_withDensity_Ioi (f g : ℝ → ℝ≥0∞) (c : ℝ≥0∞)
    (hfg : ∀ x ∈ Set.Ioi (0 : ℝ),
      f x = c * (ENNReal.ofReal |(2 : ℝ) * x| * g (x ^ 2)))
    (hg : ∀ x < 0, g x = 0) (hgmeas : Measurable g) :
    Measure.map (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ 2)
      ((volume.comap Subtype.val).withDensity (fun r => f r.1)) =
        c • volume.withDensity g := by
  ext s hs
  have hmap : Measurable (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ 2) :=
    measurable_subtype_coe.pow_const 2
  rw [Measure.map_apply hmap hs, withDensity_apply _ (hmap hs),
    setLIntegral_subtype measurableSet_Ioi]
  have himage : Subtype.val '' ((fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ 2) ⁻¹' s) =
      Set.Ioi 0 ∩ (fun x : ℝ => x ^ 2) ⁻¹' s := by
    ext x
    simp [and_comm]
  have hind := (setLIntegral_indicator (μ := volume) (t := Set.Ioi 0)
    (s := (fun x : ℝ => x ^ 2) ⁻¹' s) ((measurable_id.pow_const 2) hs) f).symm
  rw [himage, Set.inter_comm, hind]
  trans ∫⁻ x in Set.Ioi (0 : ℝ),
    c * (ENNReal.ofReal |(2 : ℝ) * x| * s.indicator g (x ^ 2))
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    by_cases hxs : x ^ 2 ∈ s
    · have hxpre : x ∈ (fun x : ℝ => x ^ 2) ⁻¹' s := hxs
      rw [Set.indicator_of_mem hxpre]
      dsimp only
      rw [Set.indicator_of_mem hxs, hfg x hx]
    · have hxpre : x ∉ (fun x : ℝ => x ^ 2) ⁻¹' s := hxs
      rw [Set.indicator_of_notMem hxpre]
      dsimp only
      rw [Set.indicator_of_notMem hxs]
      simp
  have hconst : ∫⁻ x in Set.Ioi (0 : ℝ),
      c * (ENNReal.ofReal |(2 : ℝ) * x| * s.indicator g (x ^ 2)) =
        c * ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal |(2 : ℝ) * x| * s.indicator g (x ^ 2) := by
    exact lintegral_const_mul _ (by fun_prop)
  rw [hconst, lintegral_sq_Ioi, lintegral_indicator_Ioi_of_neg hg hs]
  simp [withDensity_apply _ hs, smul_eq_mul]

noncomputable def complexGaussianRadialDensity (N : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (x ^ (2 * N - 1)) * ENNReal.ofReal (Real.exp (-x ^ 2 / 2))

noncomputable def gammaSquareFactor (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (N - 1) * Real.Gamma N

theorem complexGaussianRadialMeasure_eq_withDensity (N : ℕ) :
    complexGaussianRadialMeasure N =
      (volume.comap Subtype.val).withDensity
        (fun r => complexGaussianRadialDensity N r.1) := by
  rw [complexGaussianRadialMeasure, Measure.volumeIoiPow,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  rfl

lemma gammaSquareRealAlgebra (n : ℕ) {x : ℝ} :
    x ^ (2 * n + 1) = (2 : ℝ) ^ n * (2 * x) *
      (((1 / 2 : ℝ) ^ ((n + 1 : ℕ) : ℝ)) * (x ^ 2) ^ (((n + 1 : ℕ) : ℝ) - 1)) := by
  have hexp : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast, Real.rpow_natCast, ← pow_mul]
  field_simp
  ring_nf
  have hhalf : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    x * x ^ (n * 2) = x * x ^ (n * 2) * 1 := (mul_one _).symm
    _ = x * x ^ (n * 2) * ((1 / 2 : ℝ) ^ n * 2 ^ n) := by rw [hhalf]
    _ = x * x ^ (n * 2) * (1 / 2 : ℝ) ^ n * 2 ^ n := by ring

lemma complexGaussianRadialDensityReal_eq_factor (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (2 * n + 1) * Real.exp (-x ^ 2 / 2) =
      ((2 : ℝ) ^ n * Real.Gamma (n + 1)) *
        (|(2 : ℝ) * x| *
          (((1 / 2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) / Real.Gamma (n + 1)) *
            (x ^ 2) ^ (((n + 1 : ℕ) : ℝ) - 1) *
              Real.exp (-((1 / 2 : ℝ) * (x ^ 2))))) := by
  have hexp : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  have halg := gammaSquareRealAlgebra n (x := x)
  rw [hexp, Real.rpow_natCast, Real.rpow_natCast] at halg ⊢
  rw [abs_of_pos (mul_pos zero_lt_two hx)]
  have hG : Real.Gamma (n + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n + 1)).ne'
  calc
    x ^ (2 * n + 1) * Real.exp (-x ^ 2 / 2) =
        ((2 : ℝ) ^ n * (2 * x) *
          (((1 / 2 : ℝ) ^ (n + 1)) * (x ^ 2) ^ n)) * Real.exp (-x ^ 2 / 2) := by
            rw [← halg]
    _ = (2 : ℝ) ^ n * Real.Gamma (n + 1) *
        (2 * x *
          (((1 / 2 : ℝ) ^ (n + 1) / Real.Gamma (n + 1)) *
            (x ^ 2) ^ n * Real.exp (-((1 / 2 : ℝ) * (x ^ 2))))) := by
          field_simp [hG]

lemma complexGaussianRadialDensity_eq_factor {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : 0 < x) :
    complexGaussianRadialDensity N x = ENNReal.ofReal (gammaSquareFactor N) *
      (ENNReal.ofReal |(2 : ℝ) * x| * gammaPDF N (1 / 2) (x ^ 2)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [complexGaussianRadialDensity, gammaSquareFactor, hexp, Nat.succ_sub_one,
    gammaPDF_of_nonneg (sq_nonneg x)]
  have hreal := complexGaussianRadialDensityReal_eq_factor n hx
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  simp only [Nat.cast_succ] at hreal ⊢
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).2 hreal

lemma gammaSquareFactor_pos {N : ℕ} (hN : 0 < N) : 0 < gammaSquareFactor N := by
  unfold gammaSquareFactor
  have hG : 0 < Real.Gamma (N : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast hN)
  positivity

theorem map_sq_complexGaussianRadialMeasure {N : ℕ} (hN : 0 < N) :
    Measure.map (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ 2)
      (complexGaussianRadialMeasure N) =
        ENNReal.ofReal (gammaSquareFactor N) • gammaMeasure N (1 / 2) := by
  rw [complexGaussianRadialMeasure_eq_withDensity, gammaMeasure]
  apply map_sq_withDensity_Ioi
  · intro x hx
    exact complexGaussianRadialDensity_eq_factor hN (Set.mem_Ioi.1 hx)
  · intro x hx
    exact gammaPDF_of_neg hx
  · exact (measurable_gammaPDFReal _ _).ennreal_ofReal

theorem map_sq_complexRadiusMeasure_scaled {N : ℕ} (hN : 0 < N) :
    Measure.map (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ 2) (complexRadiusMeasure N) =
      ((ENNReal.ofReal (complexGaussianNormalizer N) * sphereSurface (CVector N) Set.univ) *
        ENNReal.ofReal (gammaSquareFactor N)) • gammaMeasure N (1 / 2) := by
  rw [complexRadiusMeasure_eq_scaled hN,
    Measure.map_smul _ (measurable_subtype_coe.pow_const 2).aemeasurable,
    map_sq_complexGaussianRadialMeasure hN, smul_smul]

theorem map_sq_complexRadiusMeasure {N : ℕ} (hN : 0 < N) :
    Measure.map (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ 2) (complexRadiusMeasure N) =
      gammaMeasure N (1 / 2) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hfactor : (ENNReal.ofReal (complexGaussianNormalizer N) *
      sphereSurface (CVector N) Set.univ) * ENNReal.ofReal (gammaSquareFactor N) = 1 := by
    have hmass := congrArg (fun μ : Measure ℝ => μ Set.univ)
      (map_sq_complexRadiusMeasure_scaled hN)
    have : IsProbabilityMeasure (gammaMeasure (N : ℝ) (1 / 2)) :=
      isProbabilityMeasure_gammaMeasure (by exact_mod_cast hN) (by norm_num)
    rw [Measure.map_apply (measurable_subtype_coe.pow_const 2) MeasurableSet.univ,
      Set.preimage_univ, complexRadiusMeasure_univ hN] at hmass
    have hg : gammaMeasure (N : ℝ) (1 / 2) Set.univ = 1 := measure_univ
    rw [smul_apply, hg, smul_eq_mul, mul_one] at hmass
    exact hmass.symm
  rw [map_sq_complexRadiusMeasure_scaled hN, hfactor, one_smul]

theorem map_norm_sq_complexGaussian {N : ℕ} (hN : 0 < N) :
    Measure.map (fun x : CVector N => ‖x‖ ^ 2) (complexGaussian N) =
      gammaMeasure N (1 / 2) := by
  rw [← map_sq_complexRadiusMeasure hN, ← complexGaussianNonzero_map_subtype_coe_eq hN,
    complexRadiusMeasure, Measure.map_map (by fun_prop) measurable_complexRadius,
    Measure.map_map (by fun_prop) measurable_subtype_coe]
  congr 1
  funext x
  simp [complexRadius, homeomorphUnitSphereProd_apply_snd_coe]

theorem gaussianColumns_map_totalSquaredLength {N D : ℕ} (hND : 0 < N * D) :
    Measure.map (totalSquaredLength (N := N) (D := D)) (gaussianColumns N D) =
      gammaMeasure (N * D) (1 / 2) := by
  rw [← Nat.cast_mul]
  rw [← map_norm_sq_complexGaussian hND,
    ← gaussianColumns_map_columnsToGlobal N D,
    Measure.map_map (by fun_prop) (measurable_columnsToGlobal N D)]
  congr 1
  funext z
  exact (norm_columnsToGlobal_sq z).symm

end

end Tensorization.HaarGaussian
