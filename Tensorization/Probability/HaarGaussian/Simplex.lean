module

public import Tensorization.Probability.HaarGaussian.Types
public import Tensorization.Probability.HaarGaussian.GaussianPolar
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

noncomputable section

abbrev SimplexChart (D : ℕ) :=
  {x : Fin D → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def simplexComplete {D : ℕ} (x : Fin D → ℝ) : Fin (D + 1) → ℝ :=
  Fin.snoc x (1 - ∑ i, x i)

@[simp] theorem simplexComplete_castSucc {D : ℕ} (x : Fin D → ℝ) (i : Fin D) :
    simplexComplete x i.castSucc = x i := by simp [simplexComplete]

@[simp] theorem simplexComplete_last {D : ℕ} (x : Fin D → ℝ) :
    simplexComplete x (Fin.last D) = 1 - ∑ i, x i := by simp [simplexComplete]

@[simp] theorem sum_simplexComplete {D : ℕ} (x : Fin D → ℝ) :
    ∑ i, simplexComplete x i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [simplexComplete]

noncomputable def simplexChartEquiv (D : ℕ) : SimplexChart D ≃ᵐ ProbabilitySimplex (D + 1) where
  toFun x := ⟨simplexComplete x.1, by
    refine ⟨?_, sum_simplexComplete x.1⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [simplexComplete_last]
      exact sub_nonneg.2 x.2.2
    · intro j
      simp only [simplexComplete_castSucc]
      exact x.2.1 j⟩
  invFun p := ⟨fun i => p.1 i.castSucc, by
    refine ⟨fun i => p.2.1 _, ?_⟩
    change (∑ i : Fin D, p.1 i.castSucc) ≤ 1
    have hsum := p.2.2
    rw [Fin.sum_univ_castSucc] at hsum
    linarith [p.2.1 (Fin.last D)]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact simplexComplete_castSucc x.1 i
  right_inv p := by
    apply Subtype.ext
    funext i
    change simplexComplete (fun j => p.1 j.castSucc) i = p.1 i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hsum := p.2.2
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [simplexComplete_last]
      linarith
    · simp only [simplexComplete_castSucc]
  measurable_toFun := by
    apply Measurable.subtype_mk
    apply measurable_pi_iff.2
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hsum : Measurable (fun x : SimplexChart D => ∑ j, x.1 j) :=
        Finset.measurable_sum Finset.univ fun j _ =>
          (measurable_pi_apply j).comp measurable_subtype_coe
      have hm : Measurable (fun x : SimplexChart D => (1 : ℝ) - ∑ j, x.1 j) :=
        measurable_const.sub hsum
      simpa only [simplexComplete_last] using hm
    · have hm : Measurable (fun x : SimplexChart D => x.1 j) :=
        (measurable_pi_apply j).comp measurable_subtype_coe
      simpa only [simplexComplete_castSucc] using hm
  measurable_invFun := by
    apply Measurable.subtype_mk
    exact Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_subtype_coe

noncomputable def simplexChartMeasure (D : ℕ) : Measure (SimplexChart D) :=
  (volume : Measure (Fin D → ℝ)).comap Subtype.val

noncomputable def simplexReference (D : ℕ) : Measure (ProbabilitySimplex (D + 1)) :=
  Measure.map (simplexChartEquiv D) (simplexChartMeasure D)

theorem simplexReference_zero : simplexReference 0 Set.univ = 1 := by
  rw [simplexReference, Measure.map_apply (simplexChartEquiv 0).measurable MeasurableSet.univ]
  simp only [Set.preimage_univ, simplexChartMeasure]
  have hS : MeasurableSet {x : Fin 0 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
    have hnonneg : MeasurableSet {x : Fin 0 → ℝ | ∀ i, 0 ≤ x i} := by
      rw [show {x : Fin 0 → ℝ | ∀ i, 0 ≤ x i} =
        Set.univ.pi (fun _ => Set.Ici (0 : ℝ)) by ext x; simp]
      exact MeasurableSet.univ_pi (fun _ => measurableSet_Ici)
    exact hnonneg.inter
      (measurableSet_le (by fun_prop : Measurable fun x : Fin 0 → ℝ => ∑ i, x i)
        (measurable_const : Measurable fun _ : Fin 0 → ℝ => (1 : ℝ)))
  calc
    (volume.comap (Subtype.val : SimplexChart 0 → (Fin 0 → ℝ))) Set.univ =
        volume (Subtype.val '' (Set.univ : Set (SimplexChart 0))) :=
      comap_subtype_coe_apply hS _ _
    _ = 1 := by
      rw [MeasureTheory.Measure.volume_pi_eq_dirac (ι := Fin 0) (α := fun _ => ℝ)]
      simp

instance instSubsingletonProbabilitySimplexZero : Subsingleton (ProbabilitySimplex (0 + 1)) := by
  constructor
  intro p q
  apply Subtype.ext
  funext i
  have hp := p.2.2
  have hq := q.2.2
  rw [Fin.sum_univ_one] at hp hq
  have hi : i = 0 := by omega
  subst hi
  rw [hp, hq]

def simplexClosedChart (D : ℕ) : Set (Fin D → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def simplexOpenChart (D : ℕ) : Set (Fin D → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

theorem measurableSet_simplexClosedChart (D : ℕ) :
    MeasurableSet (simplexClosedChart D) := by
  have hnonneg : MeasurableSet {x : Fin D → ℝ | ∀ i, 0 ≤ x i} := by
    rw [show {x : Fin D → ℝ | ∀ i, 0 ≤ x i} =
      Set.univ.pi (fun _ => Set.Ici (0 : ℝ)) by
      ext x
      simp only [Set.mem_univ_pi, Set.mem_Ici, Set.mem_ofPred_eq]]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ici
  exact hnonneg.inter
    (measurableSet_le (by fun_prop : Measurable fun x : Fin D → ℝ => ∑ i, x i)
      (measurable_const : Measurable fun _ : Fin D → ℝ => (1 : ℝ)))

theorem measurableSet_simplexOpenChart (D : ℕ) :
    MeasurableSet (simplexOpenChart D) := by
  have hpos : MeasurableSet {x : Fin D → ℝ | ∀ i, 0 < x i} := by
    rw [show {x : Fin D → ℝ | ∀ i, 0 < x i} =
      Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)) by
      ext x
      simp only [Set.mem_univ_pi, Set.mem_Ioi, Set.mem_ofPred_eq]]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  exact hpos.inter
    (measurableSet_lt (by fun_prop : Measurable fun x : Fin D → ℝ => ∑ i, x i)
      (measurable_const : Measurable fun _ : Fin D → ℝ => (1 : ℝ)))

def simplexSum (D : ℕ) : (Fin D → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]

@[simp] theorem simplexSum_apply {D : ℕ} (x : Fin D → ℝ) :
    simplexSum D x = ∑ i, x i := rfl

def simplexSumOne (D : ℕ) (i : Fin D) : AffineSubspace ℝ (Fin D → ℝ) :=
  AffineSubspace.mk' (Pi.single i 1) (LinearMap.ker (simplexSum D))

theorem simplexSumOne_eq {D : ℕ} (i : Fin D) :
    (simplexSumOne D i : Set (Fin D → ℝ)) = {x | ∑ j, x j = 1} := by
  ext x
  change simplexSum D (x - Pi.single i 1) = 0 ↔ ∑ j, x j = 1
  have hs : (∑ j, (Pi.single i (1 : ℝ)) j) = 1 := by simp
  simp [map_sub, simplexSum_apply, hs, sub_eq_zero]

theorem simplexSumOne_null {D : ℕ} (i : Fin D) :
    volume {x : Fin D → ℝ | ∑ j, x j = 1} = 0 := by
  rw [← simplexSumOne_eq i]
  apply Measure.addHaar_affineSubspace volume (simplexSumOne D i)
  intro htop
  have hnot : (0 : Fin D → ℝ) ∉ simplexSumOne D i := by
    intro hz
    have hz' : (0 : Fin D → ℝ) ∈ {x | ∑ j, x j = 1} := by
      rw [← simplexSumOne_eq i]
      exact hz
    simp at hz'
  exact hnot (by rw [htop]; exact Set.mem_univ _)

theorem simplexChart_open_ae (D : ℕ) :
    ∀ᵐ x : Fin D → ℝ, x ∈ simplexClosedChart D ↔ x ∈ simplexOpenChart D := by
  by_cases hD : 0 < D
  · have hcoord : ∀ᵐ x : Fin D → ℝ, ∀ i, x i ≠ 0 := by
      apply ae_all_iff.2
      intro i
      exact Measure.ae_eval_ne (fun _ : Fin D => volume) i 0
    let i : Fin D := ⟨0, hD⟩
    have hsum : ∀ᵐ x : Fin D → ℝ, ∑ j, x j ≠ 1 := by
      have hnull := simplexSumOne_null i
      exact compl_mem_ae_iff.2 hnull
    filter_upwards [hcoord, hsum] with x hx hxs
    constructor
    · rintro ⟨hnonneg, hle⟩
      exact ⟨fun j => lt_of_le_of_ne (hnonneg j) (Ne.symm (hx j)),
        lt_of_le_of_ne hle hxs⟩
    · rintro ⟨hpos, hlt⟩
      exact ⟨fun j => (hpos j).le, hlt.le⟩
  · have hzero : D = 0 := Nat.eq_zero_of_not_pos hD
    subst D
    simp [simplexClosedChart, simplexOpenChart]

theorem simplexReference_withDensity (D : ℕ)
    (f : ProbabilitySimplex (D + 1) → ℝ≥0∞) (hf : Measurable f) :
    (simplexReference D).withDensity f =
      Measure.map (simplexChartEquiv D)
        ((simplexChartMeasure D).withDensity (f ∘ simplexChartEquiv D)) := by
  have h := map_withDensity_of_measurePreserving
    (μ := simplexChartMeasure D) (ν := simplexReference D) (simplexChartEquiv D)
    ⟨(simplexChartEquiv D).measurable, rfl⟩
    (f ∘ simplexChartEquiv D) (hf.comp (simplexChartEquiv D).measurable)
  simpa only [Function.comp_def, MeasurableEquiv.apply_symm_apply] using h.symm

end

end Tensorization.HaarGaussian
