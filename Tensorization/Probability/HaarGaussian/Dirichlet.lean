module

public import Tensorization.Probability.HaarGaussian.Simplex
public import Tensorization.Probability.HaarGaussian.GaussianColumns
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.HaarGaussian

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

noncomputable def dirichletConstant (N D : ℕ) : ℝ :=
  Real.Gamma (N * (D + 1)) / (Real.Gamma N) ^ (D + 1)

noncomputable def dirichletDensity {D : ℕ} (N : ℕ) (p : ProbabilitySimplex (D + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (dirichletConstant N D * ∏ i, p.1 i ^ (N - 1))

noncomputable def dirichletMeasure (N D : ℕ) : Measure (ProbabilitySimplex (D + 1)) :=
  (simplexReference D).withDensity (dirichletDensity N)

abbrev gammaVector (N K : ℕ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ => gammaMeasure N (1 / 2)

noncomputable instance instIsProbabilityMeasureGammaVector
    (N K : ℕ) [NeZero N] : IsProbabilityMeasure (gammaVector N K) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let _ : IsProbabilityMeasure (gammaMeasure (N : ℝ) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hN (by norm_num)
  exact Measure.pi.instIsProbabilityMeasure _

theorem measurable_dirichletDensity (N : ℕ) {D : ℕ} :
    Measurable (dirichletDensity (D := D) N) := by
  apply Measurable.ennreal_ofReal
  apply Measurable.const_mul
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_pi_apply i).comp measurable_subtype_coe |>.pow_const (N - 1)

theorem dirichletMeasure_apply (N D : ℕ) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) :
    dirichletMeasure N D s = ∫⁻ p in s, dirichletDensity N p ∂simplexReference D := by
  rw [dirichletMeasure, withDensity_apply _ hs]

theorem dirichletConstant_one (D : ℕ) :
    dirichletConstant 1 D = (Nat.factorial D : ℝ) := by
  simp [dirichletConstant, Real.Gamma_nat_eq_factorial]

theorem integrable_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  refine ⟨(stronglyMeasurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => gammaPDFReal_nonneg ha hr x)]
  change (∫⁻ x, gammaPDF a r x) < ∞
  rw [lintegral_gammaPDF_eq_one ha hr]
  exact ENNReal.one_lt_top

theorem gammaMeasure_apply_eq_ofReal_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (s : Set ℝ) (hs : MeasurableSet s) :
    gammaMeasure a r s = ENNReal.ofReal (∫ x in s, gammaPDFReal a r x) := by
  rw [gammaMeasure, withDensity_apply _ hs]
  simp only [gammaPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_gammaPDFReal ha hr).restrict
    (ae_of_all _ fun x => gammaPDFReal_nonneg ha hr x)]

theorem measurePi_gammaMeasure_withDensity {ι : Type*} [Fintype ι]
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Measure.pi (fun _ : ι => gammaMeasure a r) =
      (Measure.pi fun _ : ι => volume).withDensity
        (fun x => ∏ i, gammaPDF a r (x i)) := by
  let _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ fun i _ => hs i),
    Measure.restrict_pi_pi]
  have hprod : (fun x : ι → ℝ => ∏ i, gammaPDF a r (x i)) =
      fun x => ENNReal.ofReal (∏ i, gammaPDFReal a r (x i)) := by
    funext x
    simp only [gammaPDF]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _hi => gammaPDFReal_nonneg ha hr (x i)]
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_eq_prod,
      ENNReal.ofReal_prod_of_nonneg fun i _hi =>
        integral_nonneg fun _ => gammaPDFReal_nonneg ha hr _]
    apply Finset.prod_congr rfl
    intro i _hi
    exact (gammaMeasure_apply_eq_ofReal_integral ha hr (s i) (hs i)).symm
  · exact Integrable.fintype_prod fun i => (integrable_gammaPDFReal ha hr).restrict
  · exact ae_of_all _ fun x =>
      Finset.prod_nonneg fun i _hi => gammaPDFReal_nonneg ha hr (x i)

theorem gammaMeasure_singleton (a r x : ℝ) : gammaMeasure a r {x} = 0 := by
  rw [gammaMeasure]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

theorem gammaMeasure_Iio_zero (a r : ℝ) : gammaMeasure a r (Set.Iio 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun x hx => gammaPDF_of_neg hx

theorem gammaMeasure_Iic_zero (a r : ℝ) : gammaMeasure a r (Set.Iic 0) = 0 := by
  rw [show Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} by ext x; simp]
  rw [measure_union_null (gammaMeasure_Iio_zero a r) (gammaMeasure_singleton a r 0)]

theorem gammaPi_eventually_pos {ι : Type*} [Fintype ι] {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ x ∂(Measure.pi fun _ : ι => gammaMeasure a r), ∀ i, 0 < x i := by
  let _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hnull : NullSingletonClass (gammaMeasure a r) :=
    ⟨fun x => gammaMeasure_singleton a r x⟩
  let _ : NullSingletonClass (gammaMeasure a r) := hnull
  apply ae_all_iff.2
  intro i
  have hne : ∀ᵐ x ∂(Measure.pi fun _ : ι => gammaMeasure a r), x i ≠ 0 :=
    Measure.ae_eval_ne (fun _ : ι => gammaMeasure a r) i 0
  have hnonneg : ∀ᵐ x ∂(Measure.pi fun _ : ι => gammaMeasure a r), 0 ≤ x i := by
    have hpre : (Measure.pi fun _ : ι => gammaMeasure a r) {x | x i < 0} = 0 := by
      rw [show {x : ι → ℝ | x i < 0} = Function.eval i ⁻¹' Set.Iio 0 by rfl]
      exact Measure.pi_eval_preimage_null _ (gammaMeasure_Iio_zero a r)
    have hc : {x : ι → ℝ | x i < 0}ᶜ ∈ ae (Measure.pi fun _ : ι => gammaMeasure a r) :=
      compl_mem_ae_iff.2 hpre
    filter_upwards [hc] with x hx
    exact le_of_not_gt hx
  filter_upwards [hne, hnonneg] with x hx0 hxnonneg
  exact lt_of_le_of_ne hxnonneg (Ne.symm hx0)

theorem gammaVector_eventually_pos {N K : ℕ} (hN : 0 < N) :
    ∀ᵐ x ∂gammaVector N K, ∀ i, 0 < x i := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  exact gammaPi_eventually_pos hNreal (by norm_num : (0 : ℝ) < 1 / 2)

theorem integrableOn_gammaRadial {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-(r * x))) (Set.Ioi 0) := by
  have hG : r ^ a / Real.Gamma a ≠ 0 := by
    exact div_ne_zero (Real.rpow_pos_of_pos hr _).ne' (Real.Gamma_pos_of_pos ha).ne'
  have h : IntegrableOn (fun x => (r ^ a / Real.Gamma a)⁻¹ * gammaPDFReal a r x)
      (Set.Ioi 0) :=
    (integrable_gammaPDFReal ha hr).const_mul (r ^ a / Real.Gamma a)⁻¹ |>.restrict
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  simp only [gammaPDFReal, (Set.mem_Ioi.1 hx).le, ↓reduceIte]
  field_simp [hG, (Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hr _).ne']

theorem lintegral_gammaRadial {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x ^ (a - 1) * Real.exp (-(r * x))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_gammaRadial ha hr)]
  · exact congrArg ENNReal.ofReal (Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.1 hx).le _) (Real.exp_pos _).le

def coneMap {D : ℕ} (z : Fin (D + 1) → ℝ) : Fin (D + 1) → ℝ :=
  Fin.snoc (fun (i : Fin D) => z (Fin.last D) * z (Fin.castSucc i))
    (z (Fin.last D) * (1 - ∑ i : Fin D, z (Fin.castSucc i)))

def coneSource (D : ℕ) : Set (Fin (D + 1) → ℝ) :=
  {z | 0 < z (Fin.last D) ∧ (∀ i : Fin D, 0 < z (Fin.castSucc i)) ∧
    ∑ i : Fin D, z (Fin.castSucc i) < 1}

def positiveOrthant (D : ℕ) : Set (Fin (D + 1) → ℝ) :=
  {x | ∀ i, 0 < x i}

def coneInverse {D : ℕ} (x : Fin (D + 1) → ℝ) : Fin (D + 1) → ℝ :=
  Fin.snoc (fun (i : Fin D) => x (Fin.castSucc i) / ∑ j, x j) (∑ j, x j)

@[simp] theorem coneMap_castSucc {D : ℕ} (z : Fin (D + 1) → ℝ) (i : Fin D) :
    coneMap z (Fin.castSucc i) = z (Fin.last D) * z (Fin.castSucc i) := by simp [coneMap]

@[simp] theorem coneMap_last {D : ℕ} (z : Fin (D + 1) → ℝ) :
    coneMap z (Fin.last D) = z (Fin.last D) * (1 - ∑ i, z (Fin.castSucc i)) := by
  simp [coneMap]

@[simp] theorem coneInverse_castSucc {D : ℕ} (x : Fin (D + 1) → ℝ) (i : Fin D) :
    coneInverse x (Fin.castSucc i) = x (Fin.castSucc i) / ∑ j, x j := by simp [coneInverse]

@[simp] theorem coneInverse_last {D : ℕ} (x : Fin (D + 1) → ℝ) :
    coneInverse x (Fin.last D) = ∑ j, x j := by simp [coneInverse]

theorem sum_coneMap {D : ℕ} (z : Fin (D + 1) → ℝ) :
    ∑ i, coneMap z i = z (Fin.last D) := by
  rw [Fin.sum_univ_castSucc]
  simp only [coneMap_castSucc, coneMap_last, ← Finset.mul_sum]
  ring

theorem coneMap_mem {D : ℕ} {z : Fin (D + 1) → ℝ} (hz : z ∈ coneSource D) :
    coneMap z ∈ positiveOrthant D := by
  change 0 < z (Fin.last D) ∧ (∀ i : Fin D, 0 < z (Fin.castSucc i)) ∧
    ∑ i : Fin D, z (Fin.castSucc i) < 1 at hz
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coneMap_last]
    exact mul_pos hz.1 (sub_pos.2 hz.2.2)
  · simp only [coneMap_castSucc]
    exact mul_pos hz.1 (hz.2.1 j)

theorem coneInverse_mem {D : ℕ} {x : Fin (D + 1) → ℝ} (hx : x ∈ positiveOrthant D) :
    coneInverse x ∈ coneSource D := by
  change ∀ i, 0 < x i at hx
  have hsum : 0 < ∑ j, x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  change 0 < coneInverse x (Fin.last D) ∧ (∀ i : Fin D, 0 < coneInverse x (Fin.castSucc i)) ∧
    ∑ i : Fin D, coneInverse x (Fin.castSucc i) < 1
  simp only [coneInverse_last, coneInverse_castSucc]
  refine ⟨hsum, fun i => div_pos (hx _) hsum, ?_⟩
  rw [← Finset.sum_div]
  rw [Fin.sum_univ_castSucc] at hsum ⊢
  have hlast : 0 < x (Fin.last D) := hx _
  apply (div_lt_iff₀ hsum).2
  nlinarith

theorem coneInverse_coneMap {D : ℕ} {z : Fin (D + 1) → ℝ} (hz : z ∈ coneSource D) :
    coneInverse (coneMap z) = z := by
  change 0 < z (Fin.last D) ∧ (∀ i : Fin D, 0 < z (Fin.castSucc i)) ∧
    ∑ i : Fin D, z (Fin.castSucc i) < 1 at hz
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coneInverse_last, sum_coneMap]
  · simp only [coneInverse_castSucc, sum_coneMap, coneMap_castSucc]
    exact mul_div_cancel_left₀ _ hz.1.ne'

theorem coneMap_coneInverse {D : ℕ} {x : Fin (D + 1) → ℝ} (hx : x ∈ positiveOrthant D) :
    coneMap (coneInverse x) = x := by
  change ∀ i, 0 < x i at hx
  have hsum : 0 < ∑ j, x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coneMap_last, coneInverse_last]
    rw [Fin.sum_univ_castSucc]
    simp only [coneInverse_castSucc, ← Finset.sum_div]
    field_simp
    rw [Fin.sum_univ_castSucc]
    ring
  · simp only [coneMap_castSucc, coneInverse_last, coneInverse_castSucc]
    exact mul_div_cancel₀ _ hsum.ne'

theorem coneMap_injOn (D : ℕ) : Set.InjOn (coneMap (D := D)) (coneSource D) :=
  fun _ hz _ hw h => by
    rw [← coneInverse_coneMap hz, ← coneInverse_coneMap hw, h]

theorem coneMap_image (D : ℕ) : coneMap '' coneSource D = positiveOrthant D := by
  apply Set.Subset.antisymm
  · rintro x ⟨z, hz, rfl⟩
    exact coneMap_mem hz
  · intro x hx
    exact ⟨coneInverse x, coneInverse_mem hx, coneMap_coneInverse hx⟩

def coneShear {D : ℕ} (z : Fin (D + 1) → ℝ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  fun i j => Fin.lastCases
    (Fin.lastCases (1 - ∑ k : Fin D, z (Fin.castSucc k)) (fun _ => -1) j)
    (fun i' => Fin.lastCases (z (Fin.castSucc i')) (fun j' => if i' = j' then 1 else 0) j) i

def coneScale {D : ℕ} (z : Fin (D + 1) → ℝ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  Matrix.diagonal (Fin.snoc (fun _ => z (Fin.last D)) 1)

def coneJacobian {D : ℕ} (z : Fin (D + 1) → ℝ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  coneShear z * coneScale z

@[simp] theorem coneJacobian_castSucc_castSucc {D : ℕ} (z : Fin (D + 1) → ℝ)
    (i j : Fin D) :
    coneJacobian z (Fin.castSucc i) (Fin.castSucc j) = if i = j then z (Fin.last D) else 0 := by
  by_cases h : i = j <;>
    simp [coneJacobian, coneShear, coneScale, Matrix.mul_diagonal, h]

@[simp] theorem coneJacobian_castSucc_last {D : ℕ} (z : Fin (D + 1) → ℝ) (i : Fin D) :
    coneJacobian z (Fin.castSucc i) (Fin.last D) = z (Fin.castSucc i) := by
  simp [coneJacobian, coneShear, coneScale, Matrix.mul_diagonal]

@[simp] theorem coneJacobian_last_castSucc {D : ℕ} (z : Fin (D + 1) → ℝ) (j : Fin D) :
    coneJacobian z (Fin.last D) (Fin.castSucc j) = -z (Fin.last D) := by
  simp [coneJacobian, coneShear, coneScale, Matrix.mul_diagonal]

@[simp] theorem coneJacobian_last_last {D : ℕ} (z : Fin (D + 1) → ℝ) :
    coneJacobian z (Fin.last D) (Fin.last D) = 1 - ∑ k, z (Fin.castSucc k) := by
  simp [coneJacobian, coneShear, coneScale, Matrix.mul_diagonal]

theorem det_coneScale {D : ℕ} (z : Fin (D + 1) → ℝ) :
    (coneScale z).det = z (Fin.last D) ^ D := by
  rw [coneScale, Matrix.det_diagonal, Fin.prod_snoc]
  simp

def coneRowSum {D : ℕ} (z : Fin (D + 1) → ℝ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  (coneShear z).updateRow (Fin.last D) (fun j => ∑ k : Fin (D + 1), coneShear z k j)

@[simp] theorem coneRowSum_castSucc_castSucc {D : ℕ} (z : Fin (D + 1) → ℝ)
    (i j : Fin D) :
    coneRowSum z (Fin.castSucc i) (Fin.castSucc j) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [coneRowSum, coneShear, h]

@[simp] theorem coneRowSum_castSucc_last {D : ℕ} (z : Fin (D + 1) → ℝ) (i : Fin D) :
    coneRowSum z (Fin.castSucc i) (Fin.last D) = z (Fin.castSucc i) := by
  simp [coneRowSum, coneShear]

@[simp] theorem coneRowSum_last_castSucc {D : ℕ} (z : Fin (D + 1) → ℝ) (j : Fin D) :
    coneRowSum z (Fin.last D) (Fin.castSucc j) = 0 := by
  simp [coneRowSum, coneShear, Fin.sum_univ_castSucc]

@[simp] theorem coneRowSum_last_last {D : ℕ} (z : Fin (D + 1) → ℝ) :
    coneRowSum z (Fin.last D) (Fin.last D) = 1 := by
  simp [coneRowSum, coneShear, Fin.sum_univ_castSucc]

theorem coneRowSum_isUpperTriangular {D : ℕ} (z : Fin (D + 1) → ℝ) :
    (coneRowSum z).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  revert hij
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro hij
      exact (lt_irrefl _ hij).elim
    · intro _hij
      simp
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro hij
      exact (not_lt_of_ge (Fin.le_last _) hij).elim
    · intro hij
      have hne : i' ≠ j' := by
        intro h
        subst h
        exact (lt_irrefl _ hij)
      simp [hne]

theorem det_coneRowSum {D : ℕ} (z : Fin (D + 1) → ℝ) :
    (coneRowSum z).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (coneRowSum_isUpperTriangular z)]
  apply Finset.prod_eq_one
  intro i _hi
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem det_coneShear {D : ℕ} (z : Fin (D + 1) → ℝ) :
    (coneShear z).det = 1 := by
  have h := Matrix.det_updateRow_sum (coneShear z) (Fin.last D) (fun _ => 1)
  simp only [one_smul] at h
  have hrow : (∑ x : Fin (D + 1), coneShear z x) =
      (fun j => ∑ k : Fin (D + 1), coneShear z k j) := by
    funext j
    exact Finset.sum_apply j Finset.univ (fun k => coneShear z k)
  rw [hrow] at h
  rw [← det_coneRowSum (z := z)]
  simpa [coneRowSum] using h.symm

theorem det_coneJacobian {D : ℕ} (z : Fin (D + 1) → ℝ) :
    (coneJacobian z).det = z (Fin.last D) ^ D := by
  rw [coneJacobian, Matrix.det_mul, det_coneShear, det_coneScale, one_mul]

noncomputable def coneDeriv {D : ℕ} (z : Fin (D + 1) → ℝ) :
    (Fin (D + 1) → ℝ) →L[ℝ] (Fin (D + 1) → ℝ) :=
  (Matrix.toLin' (coneJacobian z)).toContinuousLinearMap

theorem coneDeriv_apply_castSucc {D : ℕ} (z w : Fin (D + 1) → ℝ) (i : Fin D) :
    coneDeriv z w (Fin.castSucc i) =
      z (Fin.last D) * w (Fin.castSucc i) + z (Fin.castSucc i) * w (Fin.last D) := by
  simp [coneDeriv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

theorem coneDeriv_apply_last {D : ℕ} (z w : Fin (D + 1) → ℝ) :
    coneDeriv z w (Fin.last D) =
      (1 - ∑ i : Fin D, z (Fin.castSucc i)) * w (Fin.last D) -
        z (Fin.last D) * ∑ i : Fin D, w (Fin.castSucc i) := by
  change (Matrix.toLin' (coneJacobian z)) w (Fin.last D) = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, coneJacobian_last_castSucc,
    coneJacobian_last_last]
  rw [← Finset.mul_sum]
  ring

theorem det_coneDeriv {D : ℕ} (z : Fin (D + 1) → ℝ) :
    (coneDeriv z).det = z (Fin.last D) ^ D := by
  rw [coneDeriv, LinearMap.det_toContinuousLinearMap, ← Matrix.toLin_eq_toLin',
    LinearMap.det_toLin, coneJacobian, Matrix.det_mul, det_coneShear, det_coneScale, one_mul]

theorem hasFDerivAt_coneMap {D : ℕ} (z : Fin (D + 1) → ℝ) :
    HasFDerivAt coneMap (coneDeriv z) z := by
  apply hasFDerivAt_pi'.2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hsum : HasFDerivAt (fun w : (Fin (D + 1) → ℝ) => ∑ j : Fin D, w (Fin.castSucc j))
        (∑ j : Fin D, (ContinuousLinearMap.proj (R := ℝ) (Fin.castSucc j) :
          (Fin (D + 1) → ℝ) →L[ℝ] ℝ)) z := by
      simpa using (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        hasFDerivAt_apply (Fin.castSucc j) z)
    have hprod := (hasFDerivAt_apply (Fin.last D) z).mul
      ((hasFDerivAt_const (x := z) (c := (1 : ℝ))).sub hsum)
    convert hprod using 1
    · ext w
      simp [coneMap]
    · ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        coneDeriv_apply_last, add_apply, smul_apply, sub_apply, smul_eq_mul]
      simp only [sum_apply, Pi.sub_apply, zero_apply, ContinuousLinearMap.proj_apply]
      ring
  · have hj : HasFDerivAt (fun w : (Fin (D + 1) → ℝ) => w (Fin.castSucc j))
        (ContinuousLinearMap.proj (R := ℝ) (Fin.castSucc j)) z :=
      hasFDerivAt_apply (Fin.castSucc j) z
    have hprod := (hasFDerivAt_apply (Fin.last D) z).mul hj
    convert hprod using 1
    · ext w
      simp [coneMap]
    · ext w
      simp [coneDeriv_apply_castSucc, mul_comm]

theorem measurableSet_coneSource (D : ℕ) : MeasurableSet (coneSource D) := by
  rw [show coneSource D = {z : Fin (D + 1) → ℝ | 0 < z (Fin.last D)} ∩
    ({z : Fin (D + 1) → ℝ | ∀ i : Fin D, 0 < z (Fin.castSucc i)} ∩
      {z : Fin (D + 1) → ℝ | ∑ i : Fin D, z (Fin.castSucc i) < 1}) by
    ext z
    simp only [coneSource, Set.mem_inter_iff, Set.mem_ofPred_eq]]
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const (measurable_pi_apply _)
  apply MeasurableSet.inter
  · rw [show {z : Fin (D + 1) → ℝ | ∀ i : Fin D, 0 < z (Fin.castSucc i)} =
      ⋂ i : Fin D, {z : Fin (D + 1) → ℝ | 0 < z (Fin.castSucc i)} by
      ext z
      simp]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (measurable_pi_apply (Fin.castSucc i))
  · exact measurableSet_lt
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply (Fin.castSucc i)) measurable_const

theorem measurableSet_positiveOrthant (D : ℕ) : MeasurableSet (positiveOrthant D) := by
  rw [show positiveOrthant D = Set.univ.pi fun _ : Fin (D + 1) => Set.Ioi (0 : ℝ) by
    ext x
    simp [positiveOrthant]]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi

theorem lintegral_coneMap (D : ℕ) (g : (Fin (D + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x in positiveOrthant D, g x =
      ∫⁻ z in coneSource D, ENNReal.ofReal (z (Fin.last D) ^ D) * g (coneMap z) := by
  rw [← coneMap_image D, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (by exact measurableSet_coneSource D)
    (fun z hz => (hasFDerivAt_coneMap z).hasFDerivWithinAt)
    (coneMap_injOn D)]
  apply setLIntegral_congr_fun (measurableSet_coneSource D)
  intro z hz
  change 0 < z (Fin.last D) ∧ (∀ i : Fin D, 0 < z (Fin.castSucc i)) ∧
    ∑ i : Fin D, z (Fin.castSucc i) < 1 at hz
  dsimp only
  rw [det_coneDeriv, abs_of_pos (pow_pos hz.1 D)]

theorem natPow_sub_one_eq_rpow {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (N - 1) = x ^ ((N : ℝ) - 1) := by
  have _hx : 0 ≤ x := hx
  have hcast : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN]
    simp
  rw [hcast, Real.rpow_natCast]

theorem gammaProductReal_eq {N D : ℕ} (hN : 0 < N)
    {x : Fin (D + 1) → ℝ} (hx : ∀ i, 0 < x i) :
    (∏ i, gammaPDFReal N (1 / 2) (x i)) =
      (((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) ^ (D + 1)) *
        (∏ i, x i ^ ((N : ℝ) - 1)) *
          Real.exp (-((1 / 2 : ℝ) * ∑ i, x i)) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [gammaPDFReal, (hx _).le, ↓reduceIte]
  rw [show (fun i => (1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N * x i ^ ((N : ℝ) - 1) *
      Real.exp (-((1 / 2 : ℝ) * x i))) = fun i =>
        ((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) *
          (x i ^ ((N : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * x i))) by
    funext i
    ring]
  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
  ring

theorem transformedMonomial {N D : ℕ} (hN : 0 < N)
    {y : Fin D → ℝ} (hy : ∀ i, 0 < y i) {s : ℝ} (hs : 0 < s)
    (hlast : 0 < 1 - ∑ i, y i) :
    (s ^ D) * (∏ i : Fin (D + 1),
      (Fin.snoc (fun i : Fin D => s * y i) (s * (1 - ∑ i, y i)) i) ^ ((N : ℝ) - 1)) =
      s ^ (((N : ℝ) * (D + 1)) - 1) *
        (∏ i : Fin (D + 1), (Fin.snoc y (1 - ∑ i, y i) i) ^ ((N : ℝ) - 1)) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [show (∏ i : Fin D, (s * y i) ^ ((N : ℝ) - 1)) =
      (s ^ ((N : ℝ) - 1)) ^ D * ∏ i, y i ^ ((N : ℝ) - 1) by
    simp_rw [Real.mul_rpow hs.le (hy _).le, Finset.prod_mul_distrib]
    simp]
  have hlastpow : (s * (1 - ∑ i, y i)) ^ ((N : ℝ) - 1) =
      s ^ ((N : ℝ) - 1) * (1 - ∑ i, y i) ^ ((N : ℝ) - 1) :=
    Real.mul_rpow hs.le hlast.le
  rw [hlastpow]
  have hpow : ((s ^ ((N : ℝ) - 1)) ^ D) * (s ^ ((N : ℝ) - 1)) =
      s ^ (((N : ℝ) - 1) * (D + 1)) := by
    rw [← Real.rpow_natCast (s ^ ((N : ℝ) - 1)) D]
    rw [← Real.rpow_mul hs.le]
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hexp : D + (((N : ℝ) - 1) * (D + 1)) = (N : ℝ) * (D + 1) - 1 := by
    ring
  set P := ∏ i : Fin D, y i ^ ((N : ℝ) - 1)
  set Q := (1 - ∑ i, y i) ^ ((N : ℝ) - 1)
  calc
    s ^ D * (((s ^ ((N : ℝ) - 1)) ^ D * P) *
        (s ^ ((N : ℝ) - 1) * Q)) =
        (s ^ D * ((s ^ ((N : ℝ) - 1)) ^ D * s ^ ((N : ℝ) - 1))) * (P * Q) := by
      ring
    _ = (s ^ D * s ^ (((N : ℝ) - 1) * (D + 1))) * (P * Q) := by rw [hpow]
    _ = s ^ (((N : ℝ) * (D + 1)) - 1) * (P * Q) := by
      rw [show s ^ D = s ^ (D : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_add hs, hexp]

theorem normalizer_cancellation {N D : ℕ} (hN : 0 < N) :
    (((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) ^ (D + 1)) *
      ((1 / (1 / 2 : ℝ)) ^ ((N : ℝ) * (D + 1)) * Real.Gamma (N * (D + 1))) =
        dirichletConstant N D := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hG : Real.Gamma N ≠ 0 := (Real.Gamma_pos_of_pos hNreal).ne'
  rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) (D + 1)]
  rw [Real.div_rpow (Real.rpow_nonneg hr.le _)
    (Real.Gamma_nonneg_of_nonneg hNreal.le)]
  rw [← Real.rpow_mul hr.le]
  rw [Real.div_rpow zero_le_one hr.le]
  simp only [Real.one_rpow]
  unfold dirichletConstant
  field_simp [hG, (Real.rpow_pos_of_pos hr _).ne']
  rw [show (N : ℝ) * ((D + 1 : ℕ) : ℝ) = N * (D + 1) by norm_cast]
  simp only [Real.rpow_natCast]
  ring

def simplexVertex (D : ℕ) : ProbabilitySimplex (D + 1) :=
  ⟨Pi.single 0 1, by
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hi : i = 0 <;> simp [hi]
    · simp⟩

noncomputable def normalizeSquaredLengths {D : ℕ}
    (x : Fin (D + 1) → ℝ) : ProbabilitySimplex (D + 1) :=
  if h : (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i then
    ⟨fun i => x i / ∑ j, x j, by
      refine ⟨fun i => div_nonneg (h.1 i) h.2.le, ?_⟩
      rw [← Finset.sum_div, div_self h.2.ne']⟩
  else simplexVertex D

theorem normalizeSquaredLengths_apply {D : ℕ} {x : Fin (D + 1) → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hpos : 0 < ∑ i, x i) (i : Fin (D + 1)) :
    (normalizeSquaredLengths x).1 i = x i / ∑ j, x j := by
  rw [normalizeSquaredLengths, dite_eq_left ⟨hx, hpos⟩]

theorem measurable_normalizeSquaredLengths {D : ℕ} :
    Measurable (normalizeSquaredLengths (D := D)) := by
  unfold normalizeSquaredLengths
  refine Measurable.dite
    (s := {x : Fin (D + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i})
    (f := fun x : {x : Fin (D + 1) → ℝ // (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i} =>
      ⟨fun i => x.1 i / ∑ j, x.1 j, by
        refine ⟨fun i => div_nonneg (x.2.1 i) x.2.2.le, ?_⟩
        rw [← Finset.sum_div, div_self x.2.2.ne']⟩)
    (g := fun _ : {x : Fin (D + 1) → ℝ //
      ¬((∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i)} => simplexVertex D) ?_ ?_ ?_
  · apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i).comp measurable_subtype_coe |>.div
      (Finset.measurable_sum
        (f := fun (j : Fin (D + 1)) (x : {x : Fin (D + 1) → ℝ //
          (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i}) => x.1 j)
        Finset.univ fun j _ => (measurable_pi_apply j).comp measurable_subtype_coe)
  · exact measurable_const
  · have hnonneg : MeasurableSet {x : Fin (D + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      rw [show {x : Fin (D + 1) → ℝ | ∀ i, 0 ≤ x i} =
        Set.univ.pi (fun _ => Set.Ici (0 : ℝ)) by
        ext x
        simp only [Set.mem_univ_pi, Set.mem_Ici, Set.mem_ofPred_eq]]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ici
    have hpos : MeasurableSet {x : Fin (D + 1) → ℝ | 0 < ∑ i, x i} :=
      measurableSet_lt (measurable_const : Measurable fun _ : Fin (D + 1) → ℝ => (0 : ℝ))
        (Finset.measurable_sum
          (f := fun (i : Fin (D + 1)) (x : Fin (D + 1) → ℝ) => x i)
          Finset.univ fun i _ => measurable_pi_apply i)
    exact hnonneg.inter hpos

theorem measurable_simplexComplete {D : ℕ} : Measurable (simplexComplete (D := D)) := by
  apply measurable_pi_iff.2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hsum : Measurable (fun x : Fin D → ℝ => ∑ j, x j) :=
      Finset.measurable_sum _ fun j _ => measurable_pi_apply j
    have hm : Measurable (fun x : Fin D → ℝ => (1 : ℝ) - ∑ j, x j) :=
      measurable_const.sub hsum
    simpa only [simplexComplete_last] using hm
  · have hm : Measurable (fun x : Fin D → ℝ => x j) := measurable_pi_apply j
    simpa only [simplexComplete_castSucc] using hm

noncomputable def coneCoordEquiv (D : ℕ) :
    (Fin (D + 1) → ℝ) ≃ᵐ ℝ × (Fin D → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) (Fin.last D)

theorem coneCoord_image (D : ℕ) :
    coneCoordEquiv D '' coneSource D = Set.Ioi 0 ×ˢ simplexOpenChart D := by
  let e := coneCoordEquiv D
  change e '' coneSource D = _
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : 0 < z (Fin.last D) ∧ (∀ i : Fin D, 0 < z (Fin.castSucc i)) ∧
        ∑ i : Fin D, z (Fin.castSucc i) < 1 := hz
    refine ⟨hz'.1, ?_, ?_⟩
    · intro i
      simpa [e, coneCoordEquiv, Fin.succAbove_last, Fin.init] using hz'.2.1 i
    · simpa [e, coneCoordEquiv, Fin.succAbove_last, Fin.init] using hz'.2.2
  · rintro ⟨hs, hy⟩
    let z : Fin (D + 1) → ℝ := e.symm (q.1, q.2)
    have hz : z = e.symm q := rfl
    refine ⟨z, ?_, ?_⟩
    · change 0 < z (Fin.last D) ∧ (∀ i : Fin D, 0 < z (Fin.castSucc i)) ∧
        ∑ i : Fin D, z (Fin.castSucc i) < 1
      have hs' : 0 < q.1 := hs
      have hy' : (∀ i : Fin D, 0 < q.2 i) ∧ ∑ i : Fin D, q.2 i < 1 := hy
      simpa [z, e, coneCoordEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.succAbove_last] using And.intro hs' hy'
    · exact e.apply_symm_apply q

theorem lintegral_coneSource_to_prod (D : ℕ) (g : (Fin (D + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ z in coneSource D, g z =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ simplexOpenChart D, g ((coneCoordEquiv D).symm q) := by
  let e := coneCoordEquiv D
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) (Fin.last D)
  have h := he.setLIntegral_comp_emb e.measurableEmbedding
    (fun q => g (e.symm q)) (coneSource D)
  rw [show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) (Fin.last D)) =
    coneCoordEquiv D from rfl, coneCoord_image] at h
  simpa only [e, MeasurableEquiv.symm_apply_apply] using h

def coneChart {D : ℕ} (z : coneSource D) : SimplexChart D :=
  ⟨fun i => z.1 i.castSucc, by
    have hz : 0 < z.1 (Fin.last D) ∧ (∀ i : Fin D, 0 < z.1 i.castSucc) ∧
        ∑ i : Fin D, z.1 i.castSucc < 1 := z.2
    exact ⟨fun i => (hz.2.1 i).le, hz.2.2.le⟩⟩

theorem normalize_coneMap {D : ℕ} (z : coneSource D) :
    normalizeSquaredLengths (coneMap z.1) = simplexChartEquiv D (coneChart z) := by
  have hz : 0 < z.1 (Fin.last D) ∧ (∀ i : Fin D, 0 < z.1 i.castSucc) ∧
      ∑ i : Fin D, z.1 i.castSucc < 1 := z.2
  have hpos : 0 < ∑ i, coneMap z.1 i := by
    rw [sum_coneMap]
    exact hz.1
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [normalizeSquaredLengths_apply (fun i => (coneMap_mem z.2 i).le) hpos]
    simp only [coneMap_last, sum_coneMap]
    change z.1 (Fin.last D) * (1 - ∑ j : Fin D, z.1 j.castSucc) / z.1 (Fin.last D) =
      simplexComplete (fun j : Fin D => z.1 j.castSucc) (Fin.last D)
    simp only [simplexComplete_last]
    exact mul_div_cancel_left₀ _ hz.1.ne'
  · rw [normalizeSquaredLengths_apply (fun i => (coneMap_mem z.2 i).le) hpos]
    simp only [coneMap_castSucc, sum_coneMap]
    change z.1 (Fin.last D) * z.1 j.castSucc / z.1 (Fin.last D) =
      simplexComplete (fun j : Fin D => z.1 j.castSucc) j.castSucc
    simp only [simplexComplete_castSucc]
    exact mul_div_cancel_left₀ _ hz.1.ne'

theorem normalize_simplexComplete {D : ℕ} (x : Fin D → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ 1) :
    normalizeSquaredLengths (simplexComplete x) =
      simplexChartEquiv D ⟨x, ⟨fun i => hx i, hsum⟩⟩ := by
  have hnonneg : ∀ i, 0 ≤ simplexComplete x i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [simplexComplete_last]
      exact sub_nonneg.2 hsum
    · simp only [simplexComplete_castSucc]
      exact hx j
  have hpos : 0 < ∑ i, simplexComplete x i := by
    rw [sum_simplexComplete]
    norm_num
  apply Subtype.ext
  funext i
  change (normalizeSquaredLengths (simplexComplete x)).1 i = simplexComplete x i
  rw [normalizeSquaredLengths_apply hnonneg hpos, sum_simplexComplete, div_one]

theorem dirichletMeasure_apply_chart (N D : ℕ) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) :
    dirichletMeasure N D s =
      ∫⁻ y in simplexOpenChart D,
        ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
          (fun y => dirichletDensity N (normalizeSquaredLengths (simplexComplete y))) y := by
  rw [dirichletMeasure, simplexReference_withDensity D _
    (measurable_dirichletDensity N)]
  rw [Measure.map_apply (simplexChartEquiv D).measurable hs]
  have hpre : MeasurableSet (simplexChartEquiv D ⁻¹' s) :=
    (simplexChartEquiv D).measurable hs
  rw [withDensity_apply _ hpre]
  have hdens : (dirichletDensity N ∘ simplexChartEquiv D) =
      (fun a : SimplexChart D =>
        dirichletDensity N (normalizeSquaredLengths (simplexComplete a.1))) := by
    funext a
    exact congrArg (dirichletDensity N)
      (normalize_simplexComplete a.1 a.2.1 a.2.2).symm
  rw [hdens, simplexChartMeasure]
  have hS : MeasurableSet {x : Fin D → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
    have hnonneg : MeasurableSet {x : Fin D → ℝ | ∀ i, 0 ≤ x i} := by
      rw [show {x : Fin D → ℝ | ∀ i, 0 ≤ x i} =
        Set.univ.pi (fun _ => Set.Ici (0 : ℝ)) by
        ext x
        simp only [Set.mem_univ_pi, Set.mem_Ici, Set.mem_ofPred_eq]]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ici
    exact hnonneg.inter
      (measurableSet_le (by fun_prop : Measurable fun x : Fin D → ℝ => ∑ i, x i)
        (measurable_const : Measurable fun _ : Fin D → ℝ => (1 : ℝ)))
  dsimp only
  change (∫⁻ a : {x : Fin D → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} in
    simplexChartEquiv D ⁻¹' s,
      dirichletDensity N (normalizeSquaredLengths (simplexComplete a.1))
        ∂(volume : Measure (Fin D → ℝ)).comap Subtype.val) = _
  apply (MeasureTheory.setLIntegral_subtype (μ := (volume : Measure (Fin D → ℝ)))
    (t := simplexChartEquiv D ⁻¹' s)
    (f := fun x => dirichletDensity N (normalizeSquaredLengths (simplexComplete x))) hS).trans
  have himage : Subtype.val '' (simplexChartEquiv D ⁻¹' s) =
      simplexClosedChart D ∩
        ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have heq : normalizeSquaredLengths (simplexComplete y.1) = simplexChartEquiv D y :=
        normalize_simplexComplete y.1 y.2.1 y.2.2
      refine ⟨y.2, ?_⟩
      change normalizeSquaredLengths (simplexComplete y.1) ∈ s
      exact heq.symm ▸ hy
    · rintro ⟨hx, hxs⟩
      let a : SimplexChart D := ⟨x, hx⟩
      have heq : normalizeSquaredLengths (simplexComplete x) = simplexChartEquiv D a :=
        normalize_simplexComplete x hx.1 hx.2
      refine ⟨a, ?_, rfl⟩
      change simplexChartEquiv D a ∈ s
      rw [← heq]
      exact hxs
  have himage' : Subtype.val '' (simplexChartEquiv D ⁻¹' s) =ᵐ[volume]
      simplexClosedChart D ∩
        ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) := by
    filter_upwards [] with x
    rw [himage]
  apply (setLIntegral_congr himage').trans
  have hchart : simplexClosedChart D =ᵐ[volume] simplexOpenChart D :=
    (simplexChart_open_ae D).mono fun x hx => hx
  have hraw : ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) =ᵐ[volume]
      ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) := by
    filter_upwards [] with x
    rfl
  have hchart' : simplexClosedChart D ∩
      ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) =ᵐ[volume]
      simplexOpenChart D ∩ ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) :=
    hchart.inter hraw
  rw [setLIntegral_congr hchart']
  have hrawpre : MeasurableSet ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) :=
    (measurable_normalizeSquaredLengths.comp measurable_simplexComplete) hs
  simpa only [Set.inter_comm] using
    (setLIntegral_indicator (μ := volume) hrawpre
      (fun y => dirichletDensity N (normalizeSquaredLengths (simplexComplete y)))).symm

theorem normalize_coneMap_raw {D : ℕ} (z : coneSource D) :
    normalizeSquaredLengths (coneMap z.1) =
      normalizeSquaredLengths (simplexComplete (Fin.init z.1)) := by
  have hz : 0 < z.1 (Fin.last D) ∧ (∀ i : Fin D, 0 < z.1 i.castSucc) ∧
      ∑ i : Fin D, z.1 i.castSucc < 1 := z.2
  rw [normalize_coneMap z]
  have hnonneg : ∀ i, 0 ≤ Fin.init z.1 i := fun i => (hz.2.1 i).le
  have hsum : ∑ i, Fin.init z.1 i ≤ 1 := hz.2.2.le
  have heq := normalize_simplexComplete (Fin.init z.1) hnonneg hsum
  have hchart : (⟨Fin.init z.1, ⟨hnonneg, hsum⟩⟩ : SimplexChart D) = coneChart z := by
    apply Subtype.ext
    rfl
  rw [← hchart, heq]

noncomputable def dirichletPrefactor (N D : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) ^ (D + 1)

noncomputable def dirichletRadialReal (N D : ℕ) (s : ℝ) : ℝ :=
  s ^ (((N : ℝ) * (D + 1)) - 1) * Real.exp (-((1 / 2 : ℝ) * s))

noncomputable def dirichletMonomial (N D : ℕ) (p : ProbabilitySimplex (D + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, p.1 i ^ (N - 1))

theorem dirichletPrefactor_pos {N D : ℕ} (hN : 0 < N) : 0 < dirichletPrefactor N D := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  unfold dirichletPrefactor
  exact pow_pos (div_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _)
    (Real.Gamma_pos_of_pos hNreal)) _

theorem dirichletRadialReal_pos {N D : ℕ} {s : ℝ} (hs : 0 < s) :
    0 < dirichletRadialReal N D s := by
  unfold dirichletRadialReal
  exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)

theorem dirichletMonomial_nonneg {N D : ℕ} (p : ProbabilitySimplex (D + 1)) :
    0 ≤ ∏ i, p.1 i ^ (N - 1) := by
  exact Finset.prod_nonneg fun i _ => pow_nonneg (p.2.1 i) _

theorem dirichletMonomial_nat_eq_rpow {N D : ℕ} (hN : 0 < N)
    (p : ProbabilitySimplex (D + 1)) :
    (∏ i, p.1 i ^ (N - 1)) = ∏ i, p.1 i ^ ((N : ℝ) - 1) := by
  apply Finset.prod_congr rfl
  intro i _hi
  exact natPow_sub_one_eq_rpow hN (p.2.1 i)

theorem measurable_dirichletMonomial (N D : ℕ) : Measurable (dirichletMonomial N D) := by
  apply Measurable.ennreal_ofReal
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_pi_apply i).comp measurable_subtype_coe |>.pow_const (N - 1)

theorem measurable_dirichletRadialReal (N D : ℕ) :
    Measurable (dirichletRadialReal N D) := by
  unfold dirichletRadialReal
  fun_prop

theorem dirichletDensity_eq_constant_mul_monomial {N D : ℕ} (hN : 0 < N)
    (p : ProbabilitySimplex (D + 1)) :
    dirichletDensity N p = ENNReal.ofReal (dirichletConstant N D) *
      dirichletMonomial N D p := by
  have hC : 0 ≤ dirichletConstant N D := by
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
    unfold dirichletConstant
    exact div_nonneg (Real.Gamma_nonneg_of_nonneg (by positivity))
      (pow_nonneg (Real.Gamma_nonneg_of_nonneg hNreal.le) _)
  rw [dirichletDensity, dirichletMonomial, ENNReal.ofReal_mul hC]

theorem coneDensity_factor_real {N D : ℕ} (hN : 0 < N)
    (z : coneSource D) :
    z.1 (Fin.last D) ^ D *
        (∏ i, gammaPDFReal N (1 / 2) (coneMap z.1 i)) =
      dirichletPrefactor N D * dirichletRadialReal N D (z.1 (Fin.last D)) *
        (∏ i : Fin (D + 1),
          ((Fin.snoc (Fin.init z.1) (1 - ∑ j : Fin D, z.1 j.castSucc) :
            Fin (D + 1) → ℝ) i) ^ (N - 1)) := by
  have hz : 0 < z.1 (Fin.last D) ∧ (∀ i : Fin D, 0 < z.1 i.castSucc) ∧
      ∑ i : Fin D, z.1 i.castSucc < 1 := z.2
  have hprod := gammaProductReal_eq hN (coneMap_mem z.2)
  rw [sum_coneMap] at hprod
  have hmono := transformedMonomial hN hz.2.1 hz.1 (sub_pos.2 hz.2.2)
  unfold dirichletPrefactor dirichletRadialReal
  simp only [coneMap]
  calc
    z.1 (Fin.last D) ^ D *
        (∏ i, gammaPDFReal N (1 / 2) (coneMap z.1 i)) =
        z.1 (Fin.last D) ^ D *
          (((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) ^ (D + 1) *
            (∏ i, (Fin.snoc (fun i : Fin D => z.1 (Fin.last D) * z.1 i.castSucc)
              (z.1 (Fin.last D) * (1 - ∑ i : Fin D, z.1 i.castSucc)) i) ^ ((N : ℝ) - 1)) *
              Real.exp (-((1 / 2 : ℝ) * z.1 (Fin.last D)))) := by
      rw [hprod]
      rfl
    _ = (((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) ^ (D + 1)) *
          ((z.1 (Fin.last D) ^ D *
            (∏ i : Fin (D + 1),
              (Fin.snoc (fun i : Fin D => z.1 (Fin.last D) * z.1 i.castSucc)
                (z.1 (Fin.last D) * (1 - ∑ i : Fin D, z.1 i.castSucc)) i) ^
                  ((N : ℝ) - 1))) * Real.exp (-((1 / 2 : ℝ) * z.1 (Fin.last D)))) := by
      ring
    _ = (((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) ^ (D + 1)) *
        ((z.1 (Fin.last D) ^ (((N : ℝ) * (D + 1)) - 1) *
          (∏ i : Fin (D + 1), (Fin.snoc (Fin.init z.1)
            (1 - ∑ i : Fin D, z.1 i.castSucc) i) ^ ((N : ℝ) - 1))) *
          Real.exp (-((1 / 2 : ℝ) * z.1 (Fin.last D)))) := by
      simpa only [Fin.init_def] using congrArg
        (fun m => (((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) ^ (D + 1)) *
          (m * Real.exp (-((1 / 2 : ℝ) * z.1 (Fin.last D))))) hmono
    _ = (((1 / 2 : ℝ) ^ (N : ℝ) / Real.Gamma N) ^ (D + 1)) *
        (z.1 (Fin.last D) ^ (((N : ℝ) * (D + 1)) - 1) *
          Real.exp (-((1 / 2 : ℝ) * z.1 (Fin.last D)))) *
        (∏ i : Fin (D + 1),
          ((Fin.snoc (Fin.init z.1) (1 - ∑ j : Fin D, z.1 j.castSucc) :
            Fin (D + 1) → ℝ) i) ^ (N - 1)) := by
      have hnat : (∏ i : Fin (D + 1),
          (Fin.snoc (Fin.init z.1) (1 - ∑ j : Fin D, z.1 j.castSucc) i) ^ (N - 1)) =
          ∏ i : Fin (D + 1),
            (Fin.snoc (Fin.init z.1) (1 - ∑ j : Fin D, z.1 j.castSucc) i) ^ ((N : ℝ) - 1) := by
        apply Finset.prod_congr rfl
        intro i _hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact natPow_sub_one_eq_rpow hN (sub_pos.2 hz.2.2).le
        · simp only [Fin.snoc_castSucc]
          exact natPow_sub_one_eq_rpow hN (hz.2.1 j).le
      rw [hnat]
      ring

theorem coneDensity_factor {N D : ℕ} (hN : 0 < N)
    (z : coneSource D) {s : Set (ProbabilitySimplex (D + 1))}
    (_hs : MeasurableSet s) :
    ENNReal.ofReal (z.1 (Fin.last D) ^ D) *
        ((normalizeSquaredLengths ⁻¹' s).indicator
          (fun x => ∏ i, gammaPDF N (1 / 2) (x i)) (coneMap z.1)) =
      ENNReal.ofReal (dirichletPrefactor N D) *
        ENNReal.ofReal (dirichletRadialReal N D (z.1 (Fin.last D))) *
        (((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
          (fun y => dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y)))
          (Fin.init z.1)) := by
  have hreal := coneDensity_factor_real hN z
  have hz : 0 < z.1 (Fin.last D) ∧ (∀ i : Fin D, 0 < z.1 i.castSucc) ∧
      ∑ i : Fin D, z.1 i.castSucc < 1 := z.2
  have hnorm := normalize_coneMap_raw z
  have hcompletion : normalizeSquaredLengths (simplexComplete (Fin.init z.1)) =
      simplexChartEquiv D (coneChart z) := hnorm.symm.trans (normalize_coneMap z)
  by_cases hmem : normalizeSquaredLengths (coneMap z.1) ∈ s
  · have hmem' : normalizeSquaredLengths (simplexComplete (Fin.init z.1)) ∈ s := by
      rwa [← hnorm]
    simp only [Set.indicator_of_mem (s := normalizeSquaredLengths ⁻¹' s) hmem,
      Set.indicator_of_mem (s := (fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s)
        hmem', gammaPDF]
    have hofreal := congrArg ENNReal.ofReal hreal
    unfold dirichletMonomial
    conv_rhs =>
      rw [← ENNReal.ofReal_mul (dirichletPrefactor_pos hN).le,
        ← ENNReal.ofReal_mul (mul_nonneg (dirichletPrefactor_pos hN).le
          (dirichletRadialReal_pos hz.1).le)]
    conv_lhs =>
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ =>
        gammaPDFReal_nonneg (a := (N : ℝ)) (r := (1 / 2 : ℝ))
          (by exact_mod_cast hN) (by norm_num) _]
      rw [← ENNReal.ofReal_mul (pow_nonneg hz.1.le _)]
    rw [hcompletion]
    exact hofreal
  · have hmem' : normalizeSquaredLengths (simplexComplete (Fin.init z.1)) ∉ s := by
      rwa [← hnorm]
    rw [Set.indicator_of_notMem (s := normalizeSquaredLengths ⁻¹' s) hmem,
      Set.indicator_of_notMem (s := (fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s)
        hmem']
    simp

noncomputable def dirichletFactorIntegrand {N D : ℕ}
    (s : Set (ProbabilitySimplex (D + 1))) (q : ℝ × (Fin D → ℝ)) : ℝ≥0∞ :=
  (ENNReal.ofReal (dirichletPrefactor N D) *
    ENNReal.ofReal (dirichletRadialReal N D q.1)) *
    (((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
      (fun y => dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y))) q.2)

theorem measurable_dirichletFactor {N D : ℕ} {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) :
    AEMeasurable (dirichletFactorIntegrand (N := N) (D := D) s)
      ((volume : Measure ℝ).prod (volume : Measure (Fin D → ℝ))) := by
  unfold dirichletFactorIntegrand
  have hnorm : Measurable (fun q : ℝ × (Fin D → ℝ) =>
      normalizeSquaredLengths (simplexComplete q.2)) :=
    (measurable_normalizeSquaredLengths.comp measurable_simplexComplete).comp measurable_snd
  have hmono : Measurable (fun y : Fin D → ℝ =>
      dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y))) :=
    (measurable_dirichletMonomial N D).comp
      (measurable_normalizeSquaredLengths.comp measurable_simplexComplete)
  have hrad : Measurable (fun q : ℝ × (Fin D → ℝ) =>
      ENNReal.ofReal (dirichletRadialReal N D q.1)) := by
    simpa only [Function.comp_def] using
      (measurable_dirichletRadialReal N D).ennreal_ofReal.comp measurable_fst
  have hpre : MeasurableSet ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) :=
    (measurable_normalizeSquaredLengths.comp measurable_simplexComplete) hs
  have hind : Measurable (fun q : ℝ × (Fin D → ℝ) =>
      ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
        (fun y => dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y))) q.2) :=
    (hmono.indicator
      (f := fun y : Fin D → ℝ =>
        dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y)))
      (s := (fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s) hpre).comp measurable_snd
  convert (Measurable.mul (Measurable.mul measurable_const hrad) hind).aemeasurable using 1

theorem coneDensity_factor_coords {N D : ℕ} (hN : 0 < N)
    (q : ℝ × (Fin D → ℝ)) (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ simplexOpenChart D)
    {s : Set (ProbabilitySimplex (D + 1))} (hs : MeasurableSet s) :
    ENNReal.ofReal (((coneCoordEquiv D).symm q) (Fin.last D) ^ D) *
        ((normalizeSquaredLengths ⁻¹' s).indicator
          (fun x => ∏ i, gammaPDF N (1 / 2) (x i))
          (coneMap ((coneCoordEquiv D).symm q))) =
      dirichletFactorIntegrand (N := N) (D := D) s q := by
  have hz : (coneCoordEquiv D).symm q ∈ coneSource D := by
    have himage : q ∈ coneCoordEquiv D '' coneSource D := by
      rw [coneCoord_image]
      exact hq
    obtain ⟨z, hz, heq⟩ := himage
    rw [← heq, MeasurableEquiv.symm_apply_apply]
    exact hz
  let z : coneSource D := ⟨(coneCoordEquiv D).symm q, hz⟩
  have hfactor := coneDensity_factor hN z hs
  have hlast : z.1 (Fin.last D) = q.1 := by
    simp [z, coneCoordEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_last']
  have hinit : Fin.init z.1 = q.2 := by
    funext i
    simp [z, coneCoordEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_last', Fin.init]
  change ENNReal.ofReal (z.1 (Fin.last D) ^ D) *
    ((normalizeSquaredLengths ⁻¹' s).indicator
      (fun x => ∏ i, gammaPDF N (1 / 2) (x i)) (coneMap z.1)) = _
  rw [hlast]
  rw [hlast, hinit] at hfactor
  exact hfactor

theorem lintegral_dirichletFactor_radial {N D : ℕ} (hN : 0 < N)
    (s : Set (ProbabilitySimplex (D + 1))) (y : Fin D → ℝ) :
    ∫⁻ r in Set.Ioi (0 : ℝ), dirichletFactorIntegrand (N := N) (D := D) s (r, y) =
      (ENNReal.ofReal (dirichletPrefactor N D) *
        (((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
          (fun y => dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y))) y)) *
        ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ ((N : ℝ) * (D + 1)) *
          Real.Gamma ((N : ℝ) * (D + 1))) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hshape : (0 : ℝ) < (N : ℝ) * (D + 1) := mul_pos hNreal (by positivity)
  have hrad : Measurable (fun r => ENNReal.ofReal (dirichletRadialReal N D r)) :=
    (measurable_dirichletRadialReal N D).ennreal_ofReal
  calc
    ∫⁻ r in Set.Ioi (0 : ℝ), dirichletFactorIntegrand (N := N) (D := D) s (r, y) =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (dirichletPrefactor N D) *
            (((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
              (fun y => dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y))) y)) *
            ENNReal.ofReal (dirichletRadialReal N D r) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r _hr
      simp only [dirichletFactorIntegrand]
      ac_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hrad]
      congr 1
      simpa only [dirichletRadialReal] using
        (lintegral_gammaRadial hshape (by norm_num : (0 : ℝ) < 1 / 2))

theorem dirichletChart_factor {N D : ℕ} (hN : 0 < N)
    (s : Set (ProbabilitySimplex (D + 1))) (y : Fin D → ℝ) :
    (ENNReal.ofReal (dirichletPrefactor N D) *
      (((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
        (fun y => dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y))) y)) *
      ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ ((N : ℝ) * (D + 1)) *
        Real.Gamma ((N : ℝ) * (D + 1))) =
    (((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
      (fun y => dirichletDensity N (normalizeSquaredLengths (simplexComplete y))) y) := by
  have hpref : 0 ≤ dirichletPrefactor N D := (dirichletPrefactor_pos hN).le
  by_cases hy : y ∈ (fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s
  · simp only [Set.indicator_of_mem hy]
    rw [dirichletDensity_eq_constant_mul_monomial hN]
    calc
      ENNReal.ofReal (dirichletPrefactor N D) *
          dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y)) *
          ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ ((N : ℝ) * (D + 1)) *
            Real.Gamma ((N : ℝ) * (D + 1))) =
          (ENNReal.ofReal (dirichletPrefactor N D) *
            ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ ((N : ℝ) * (D + 1)) *
              Real.Gamma ((N : ℝ) * (D + 1)))) *
            dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y)) := by
        ac_rfl
      _ = ENNReal.ofReal (dirichletPrefactor N D *
            ((1 / (1 / 2 : ℝ)) ^ ((N : ℝ) * (D + 1)) *
              Real.Gamma ((N : ℝ) * (D + 1)))) *
            dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y)) := by
        rw [ENNReal.ofReal_mul hpref]
      _ = _ := by
        unfold dirichletPrefactor
        rw [normalizer_cancellation hN]
  · simp only [Set.indicator_of_notMem hy, mul_zero, zero_mul]

theorem map_normalizeSquaredLengths_gammaVector {N D : ℕ} (hN : 0 < N) :
    Measure.map (normalizeSquaredLengths (D := D)) (gammaVector N (D + 1)) =
      dirichletMeasure N D := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  ext s hs
  have hpre : MeasurableSet (normalizeSquaredLengths ⁻¹' s) :=
    measurable_normalizeSquaredLengths hs
  have hrestrict : (gammaVector N (D + 1)).restrict (positiveOrthant D) =
      gammaVector N (D + 1) :=
    Measure.restrict_eq_self_of_ae_mem (gammaVector_eventually_pos hN)
  calc
    Measure.map (normalizeSquaredLengths (D := D)) (gammaVector N (D + 1)) s =
        ((gammaVector N (D + 1)).restrict (positiveOrthant D))
          (normalizeSquaredLengths ⁻¹' s) := by
      rw [Measure.map_apply measurable_normalizeSquaredLengths hs, hrestrict]
    _ = ∫⁻ x in positiveOrthant D,
        (normalizeSquaredLengths ⁻¹' s).indicator
          (fun x => ∏ i, gammaPDF N (1 / 2) (x i)) x := by
      change (((Measure.pi fun _ : Fin (D + 1) => gammaMeasure (N : ℝ) (1 / 2)).restrict
        (positiveOrthant D)) (normalizeSquaredLengths ⁻¹' s)) = _
      rw [measurePi_gammaMeasure_withDensity hNreal hr,
        restrict_withDensity (measurableSet_positiveOrthant D),
        withDensity_apply _ hpre, lintegral_indicator hpre]
      rw [volume_pi]
    _ = ∫⁻ z in coneSource D,
        ENNReal.ofReal (z (Fin.last D) ^ D) *
          ((normalizeSquaredLengths ⁻¹' s).indicator
            (fun x => ∏ i, gammaPDF N (1 / 2) (x i)) (coneMap z)) :=
      lintegral_coneMap D _
    _ = ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ simplexOpenChart D,
        ENNReal.ofReal (((coneCoordEquiv D).symm q) (Fin.last D) ^ D) *
          ((normalizeSquaredLengths ⁻¹' s).indicator
            (fun x => ∏ i, gammaPDF N (1 / 2) (x i))
            (coneMap ((coneCoordEquiv D).symm q))) :=
      lintegral_coneSource_to_prod D _
    _ = ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ simplexOpenChart D,
        dirichletFactorIntegrand (N := N) (D := D) s q := by
      apply setLIntegral_congr_fun
        (measurableSet_Ioi.prod (measurableSet_simplexOpenChart D))
      intro q hq
      exact coneDensity_factor_coords hN q hq hs
    _ = ∫⁻ y in simplexOpenChart D, ∫⁻ r in Set.Ioi (0 : ℝ),
        dirichletFactorIntegrand (N := N) (D := D) s (r, y) := by
      rw [Measure.volume_eq_prod]
      exact setLIntegral_prod_symm _ (measurable_dirichletFactor hs).restrict
    _ = ∫⁻ y in simplexOpenChart D,
        (ENNReal.ofReal (dirichletPrefactor N D) *
          (((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
            (fun y => dirichletMonomial N D (normalizeSquaredLengths (simplexComplete y))) y)) *
          ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ ((N : ℝ) * (D + 1)) *
            Real.Gamma ((N : ℝ) * (D + 1))) := by
      apply setLIntegral_congr_fun (measurableSet_simplexOpenChart D)
      intro y _hy
      exact lintegral_dirichletFactor_radial hN s y
    _ = ∫⁻ y in simplexOpenChart D,
        ((fun y => normalizeSquaredLengths (simplexComplete y)) ⁻¹' s).indicator
          (fun y => dirichletDensity N (normalizeSquaredLengths (simplexComplete y))) y := by
      apply setLIntegral_congr_fun (measurableSet_simplexOpenChart D)
      intro y _hy
      exact dirichletChart_factor hN s y
    _ = dirichletMeasure N D s := (dirichletMeasure_apply_chart N D hs).symm

theorem dirichletMeasure_univ {N D : ℕ} (hN : 0 < N) :
    dirichletMeasure N D Set.univ = 1 := by
  let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [← map_normalizeSquaredLengths_gammaVector hN,
    Measure.map_apply measurable_normalizeSquaredLengths MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

noncomputable instance instIsProbabilityMeasureDirichletMeasure
    (N D : ℕ) [NeZero N] : IsProbabilityMeasure (dirichletMeasure N D) where
  measure_univ := dirichletMeasure_univ (Nat.pos_of_ne_zero (NeZero.ne N))

theorem dirichletMeasure_one (D : ℕ) :
    dirichletMeasure 1 D = ENNReal.ofReal (Nat.factorial D : ℝ) • simplexReference D := by
  rw [dirichletMeasure]
  have hd : dirichletDensity (D := D) 1 =
      fun _ : ProbabilitySimplex (D + 1) => ENNReal.ofReal (Nat.factorial D : ℝ) := by
    funext p
    simp [dirichletDensity, dirichletConstant_one]
  rw [hd, withDensity_const]

theorem simplexReference_univ (D : ℕ) :
    simplexReference D Set.univ = ENNReal.ofReal (1 / (Nat.factorial D : ℝ)) := by
  have hmass := dirichletMeasure_univ (N := 1) (D := D) (by norm_num)
  rw [dirichletMeasure_one, smul_apply, smul_eq_mul] at hmass
  let V := simplexReference D Set.univ
  let c := ENNReal.ofReal (Nat.factorial D : ℝ)
  have hc0 : c ≠ 0 := by simp [c, Nat.factorial_ne_zero]
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hVtop : V ≠ ∞ := by
    intro hV
    change c * V = 1 at hmass
    rw [hV, ENNReal.mul_top hc0] at hmass
    exact ENNReal.one_ne_top hmass.symm
  have hreal := congrArg ENNReal.toReal hmass
  have hVreal : V.toReal = 1 / (Nat.factorial D : ℝ) := by
    change c * V = 1 at hmass
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (Nat.factorial D : ℝ))]
      at hreal
    change (Nat.factorial D : ℝ) * V.toReal = 1 at hreal
    rw [mul_comm] at hreal
    exact (eq_div_iff (by positivity : (Nat.factorial D : ℝ) ≠ 0)).2 hreal
  change V = ENNReal.ofReal (1 / (Nat.factorial D : ℝ))
  rw [← ENNReal.ofReal_toReal hVtop, hVreal]

noncomputable instance instIsFiniteMeasureSimplexReference (D : ℕ) :
    IsFiniteMeasure (simplexReference D) where
  measure_univ_lt_top := by rw [simplexReference_univ]; exact ENNReal.ofReal_lt_top

noncomputable def normalizedSquaredLengths {N D : ℕ}
    (z : Fin (D + 1) → CVector N) : ProbabilitySimplex (D + 1) :=
  normalizeSquaredLengths fun j => ‖z j‖ ^ 2

theorem measurable_normalizedSquaredLengths (N D : ℕ) :
    Measurable (normalizedSquaredLengths (N := N) (D := D)) := by
  exact measurable_normalizeSquaredLengths.comp
    (Measurable.of_eval fun j => (measurable_pi_apply j).norm.pow_const 2)

theorem normalizedSquaredLengths_apply {N D : ℕ}
    (z : Fin (D + 1) → CVector N) (hz : 0 < totalSquaredLength z)
    (i : Fin (D + 1)) :
    (normalizedSquaredLengths z).1 i = ‖z i‖ ^ 2 / totalSquaredLength z := by
  simpa only [normalizedSquaredLengths, totalSquaredLength] using
    (normalizeSquaredLengths_apply (x := fun j => ‖z j‖ ^ 2)
      (fun j => sq_nonneg _) (by simpa only [totalSquaredLength] using hz) i)

theorem totalSquaredLength_pos_of_nonzero {N D : ℕ}
    (z : GaussianColumnsNonzero N (D + 1)) :
    0 < totalSquaredLength z.1 := by
  unfold totalSquaredLength
  apply Finset.sum_pos'
  · intro i _hi
    exact sq_nonneg _
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    exact pow_pos (norm_pos_iff.mpr (z.2 0)) 2

theorem gaussianColumns_map_squaredLengthVector {N K : ℕ} (hN : 0 < N) :
    Measure.map (fun z : Fin K → CVector N => fun j => ‖z j‖ ^ 2)
      (gaussianColumns N K) = gammaVector N K := by
  rw [gammaVector]
  have h : Measure.map (fun z : Fin K → CVector N => fun j => ‖z j‖ ^ 2)
      (gaussianColumns N K) = Measure.pi (fun j : Fin K =>
        Measure.map (fun z : Fin K → CVector N => ‖z j‖ ^ 2) (gaussianColumns N K)) :=
    (iIndepFun_gaussianSquaredLengths N K).map_fun_eq_pi_map
      (fun j => ((measurable_pi_apply j).norm.pow_const 2).aemeasurable)
  refine h.trans ?_
  congr 1
  funext j
  rw [← map_norm_sq_complexGaussian hN]
  have he := measurePreserving_gaussianColumns_eval N K j
  change Measure.map ((fun x : CVector N => ‖x‖ ^ 2) ∘ Function.eval j)
    (gaussianColumns N K) = _
  rw [← Measure.map_map (by fun_prop) he.measurable, he.map_eq]

theorem gaussianColumns_eventually_totalSquaredLength_pos {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) :
    ∀ᵐ z ∂gaussianColumns N K, 0 < totalSquaredLength z := by
  filter_upwards [gaussianColumns_eventually_nonzero hN] with z hz
  unfold totalSquaredLength
  apply Finset.sum_pos'
  · intro i _hi
    exact sq_nonneg _
  · let i : Fin K := ⟨0, hK⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    exact pow_pos (norm_pos_iff.mpr (hz i)) 2

theorem gaussianColumns_map_normalizedSquaredLengths {N D : ℕ} (hN : 0 < N) :
    Measure.map (normalizedSquaredLengths (N := N) (D := D))
      (gaussianColumns N (D + 1)) = dirichletMeasure N D := by
  rw [← map_normalizeSquaredLengths_gammaVector hN,
    ← gaussianColumns_map_squaredLengthVector (N := N) (K := D + 1) hN,
    Measure.map_map measurable_normalizeSquaredLengths
      (Measurable.of_eval fun j => (measurable_pi_apply j).norm.pow_const 2)]
  rfl

theorem gaussianColumnsNonzeroMeasure_map_normalizedSquaredLengths {N D : ℕ}
    (hN : 0 < N) :
    Measure.map (fun z : GaussianColumnsNonzero N (D + 1) => normalizedSquaredLengths z.1)
      (gaussianColumnsNonzeroMeasure N (D + 1)) = dirichletMeasure N D := by
  rw [← gaussianColumns_map_normalizedSquaredLengths hN,
    ← gaussianColumnsNonzeroMeasure_map_subtype_coe_eq (N := N) (D := D + 1) hN,
    Measure.map_map (measurable_normalizedSquaredLengths N D) measurable_subtype_coe]
  rfl

theorem indepFun_columnDirections_normalizedSquaredLengths {N D : ℕ} (hN : 0 < N) :
    IndepFun (fun z : GaussianColumnsNonzero N (D + 1) => (columnPolar z).1)
      (fun z => normalizedSquaredLengths z.1)
      (gaussianColumnsNonzeroMeasure N (D + 1)) := by
  have h := IndepFun.comp
    (φ := (id : (Fin (D + 1) → CSphere N) → (Fin (D + 1) → CSphere N)))
    (ψ := normalizeSquaredLengths (D := D))
    (indepFun_columnDirections_columnSquaredLengths (N := N) (D := D + 1) hN)
    measurable_id measurable_normalizeSquaredLengths
  simpa only [normalizedSquaredLengths, Function.comp_def, id_eq] using h

def ratioMap (p : ℝ × ℝ) : ℝ × ℝ := (p.2 * p.1, p.2 * (1 - p.1))

def ratioDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![p.2, p.1; -p.2, 1 - p.1]).toContinuousLinearMap

def ratioSource : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioi 0

def ratioTarget : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

def ratioInverse (q : ℝ × ℝ) : ℝ × ℝ := (q.1 / (q.1 + q.2), q.1 + q.2)

theorem ratioMap_mem {p : ℝ × ℝ} (hp : p ∈ ratioSource) : ratioMap p ∈ ratioTarget := by
  exact ⟨mul_pos hp.2 hp.1.1, mul_pos hp.2 (sub_pos.2 hp.1.2)⟩

theorem ratioInverse_mem {q : ℝ × ℝ} (hq : q ∈ ratioTarget) : ratioInverse q ∈ ratioSource := by
  have hq2 : 0 < q.2 := hq.2
  have hs : 0 < q.1 + q.2 := add_pos hq.1 hq2
  refine ⟨⟨div_pos hq.1 hs, ?_⟩, hs⟩
  exact (div_lt_one hs).2 (by nlinarith)

theorem ratioInverse_ratioMap {p : ℝ × ℝ} (hp : p ∈ ratioSource) :
    ratioInverse (ratioMap p) = p := by
  have hs : p.2 ≠ 0 := hp.2.ne'
  apply Prod.ext
  · change p.2 * p.1 / (p.2 * p.1 + p.2 * (1 - p.1)) = p.1
    field_simp
    ring
  · change p.2 * p.1 + p.2 * (1 - p.1) = p.2
    ring

theorem ratioMap_ratioInverse {q : ℝ × ℝ} (hq : q ∈ ratioTarget) :
    ratioMap (ratioInverse q) = q := by
  have hs : q.1 + q.2 ≠ 0 := (add_pos hq.1 hq.2).ne'
  apply Prod.ext
  · change (q.1 + q.2) * (q.1 / (q.1 + q.2)) = q.1
    exact mul_div_cancel₀ _ hs
  · change (q.1 + q.2) * (1 - q.1 / (q.1 + q.2)) = q.2
    field_simp
    ring

theorem ratioMap_injOn : Set.InjOn ratioMap ratioSource :=
  fun _ hp _ hq h => by rw [← ratioInverse_ratioMap hp, ← ratioInverse_ratioMap hq, h]

theorem ratioMap_image : ratioMap '' ratioSource = ratioTarget := by
  apply Set.Subset.antisymm
  · rintro q ⟨p, hp, rfl⟩
    exact ratioMap_mem hp
  · intro q hq
    exact ⟨ratioInverse q, ratioInverse_mem hq, ratioMap_ratioInverse hq⟩

theorem hasFDerivAt_ratioMap (p : ℝ × ℝ) :
    HasFDerivAt ratioMap (ratioDeriv p) p := by
  unfold ratioDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hf : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  convert!
    HasFDerivAt.prodMk (𝕜 := ℝ)
      (hs.mul hf)
      (hs.mul ((hasFDerivAt_const (x := p) (c := (1 : ℝ))).sub hf)) using
    2 ;
  simp [add_comm, smul_neg] ; module

theorem det_ratioDeriv (p : ℝ × ℝ) : (ratioDeriv p).det = p.2 := by
  unfold ratioDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

theorem lintegral_ratioMap (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in ratioTarget, g q =
      ∫⁻ p in ratioSource, ENNReal.ofReal p.2 * g (ratioMap p) := by
  rw [Measure.volume_eq_prod]
  rw [← ratioMap_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (s := ratioSource) (f := ratioMap) (f' := ratioDeriv)
    ((volume : Measure ℝ).prod volume) (measurableSet_Ioo.prod measurableSet_Ioi)
    (fun p hp => (hasFDerivAt_ratioMap p).hasFDerivWithinAt)
    ratioMap_injOn]
  apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi)
  intro p hp
  dsimp only
  rw [det_ratioDeriv, abs_of_pos hp.2]

theorem betaNormalizer_cancellation {a b r : ℝ} (_ha : 0 < a) (_hb : 0 < b) (hr : 0 < r) :
    (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
      ((1 / r) ^ (a + b) * Real.Gamma (a + b)) = 1 / beta a b := by
  rw [Real.div_rpow zero_le_one hr.le, Real.one_rpow]
  calc
    r ^ a / Real.Gamma a * (r ^ b / Real.Gamma b) *
        (1 / r ^ (a + b) * Real.Gamma (a + b)) =
        (r ^ a * r ^ b) * (1 / r ^ (a + b)) *
          (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)) := by ring
    _ = 1 / beta a b := by
      rw [← Real.rpow_add hr, mul_one_div,
        div_self (Real.rpow_pos_of_pos hr _).ne', one_mul]
      unfold beta
      rw [one_div_div]

theorem gammaPair_eventually_pos {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∀ᵐ q ∂(gammaMeasure a r).prod (gammaMeasure b r), 0 < q.1 ∧ 0 < q.2 := by
  let : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  let : IsProbabilityMeasure (gammaMeasure b r) := isProbabilityMeasure_gammaMeasure hb hr
  have hae (c : ℝ) (hc : 0 < c) : ∀ᵐ x ∂gammaMeasure c r, 0 < x := by
    have hnull : gammaMeasure c r (Set.Iic 0) = 0 := gammaMeasure_Iic_zero c r
    have hcpl : (Set.Iic (0 : ℝ))ᶜ ∈ ae (gammaMeasure c r) := compl_mem_ae_iff.2 hnull
    filter_upwards [hcpl] with x hx
    exact lt_of_not_ge hx
  change ∀ᵐ q ∂(gammaMeasure a r).prod (gammaMeasure b r),
    q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi 0
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
  filter_upwards [hae a ha] with x hx
  filter_upwards [hae b hb] with y hy
  exact ⟨hx, hy⟩

theorem gammaPair_prod_withDensity (a b r : ℝ) :
    (gammaMeasure a r).prod (gammaMeasure b r) =
      ((volume : Measure ℝ).prod volume).withDensity
        (fun q => gammaPDF a r q.1 * gammaPDF b r q.2) := by
  rw [gammaMeasure, gammaMeasure]
  exact prod_withDensity (measurable_gammaPDFReal a r).ennreal_ofReal
    (measurable_gammaPDFReal b r).ennreal_ofReal

noncomputable def betaPrefactor (a b : ℝ) : ℝ :=
  ((1 / 2 : ℝ) ^ a / Real.Gamma a) * ((1 / 2 : ℝ) ^ b / Real.Gamma b)

noncomputable def betaRadialReal (a b t : ℝ) : ℝ :=
  t ^ (a + b - 1) * Real.exp (-((1 / 2 : ℝ) * t))

noncomputable def betaMonomial (a b u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1))

noncomputable def betaFactorIntegrand (a b : ℝ) (s : Set ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (betaPrefactor a b) * s.indicator (betaMonomial a b) p.1) *
    ENNReal.ofReal (betaRadialReal a b p.2)

theorem ratioDensity_factor_real {a b u t : ℝ} (_ha : 0 < a) (_hb : 0 < b)
    (hu : 0 < u) (hu1 : u < 1) (ht : 0 < t) :
    t * (gammaPDFReal a (1 / 2) (t * u) * gammaPDFReal b (1 / 2) (t * (1 - u))) =
      (betaPrefactor a b * (u ^ (a - 1) * (1 - u) ^ (b - 1))) * betaRadialReal a b t := by
  have htu : 0 < t * u := mul_pos ht hu
  have htv : 0 < t * (1 - u) := mul_pos ht (sub_pos.2 hu1)
  simp only [gammaPDFReal, ite_eq_left htu.le, ite_eq_left htv.le]
  rw [Real.mul_rpow ht.le hu.le, Real.mul_rpow ht.le (sub_pos.2 hu1).le]
  have hpow : t * (t ^ (a - 1) * t ^ (b - 1)) = t ^ (a + b - 1) := by
    calc
      t * (t ^ (a - 1) * t ^ (b - 1)) =
          t ^ (1 : ℝ) * t ^ (a - 1) * t ^ (b - 1) := by
        rw [Real.rpow_one]
        ring
      _ = t ^ ((1 : ℝ) + (a - 1) + (b - 1)) := by
        rw [Real.rpow_add ht, Real.rpow_add ht]
      _ = t ^ (a + b - 1) := by congr 1; ring
  have hexp : Real.exp (-((1 / 2 : ℝ) * (t * u))) *
      Real.exp (-((1 / 2 : ℝ) * (t * (1 - u)))) =
      Real.exp (-((1 / 2 : ℝ) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold betaPrefactor betaRadialReal
  calc
    _ = (((1 / 2 : ℝ) ^ a / Real.Gamma a) * ((1 / 2 : ℝ) ^ b / Real.Gamma b) *
        (u ^ (a - 1) * (1 - u) ^ (b - 1))) *
        ((t * (t ^ (a - 1) * t ^ (b - 1))) *
          (Real.exp (-((1 / 2 : ℝ) * (t * u))) *
            Real.exp (-((1 / 2 : ℝ) * (t * (1 - u)))))) := by ring
    _ = _ := by rw [hpow, hexp]

theorem ratioDensity_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : ℝ × ℝ} (hp : p ∈ ratioSource) (s : Set ℝ) :
    ENNReal.ofReal p.2 *
        (((fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' s).indicator
          (fun q => gammaPDF a (1 / 2) q.1 * gammaPDF b (1 / 2) q.2) (ratioMap p)) =
      betaFactorIntegrand a b s p := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hratio : (ratioMap p).1 / ((ratioMap p).1 + (ratioMap p).2) = p.1 := by
    have h := congrArg Prod.fst (ratioInverse_ratioMap hp)
    exact h
  have hreal := ratioDensity_factor_real ha hb hp.1.1 hp.1.2 hp.2
  have hpref : 0 ≤ betaPrefactor a b := by
    unfold betaPrefactor
    exact mul_nonneg
      (div_nonneg (Real.rpow_nonneg hr.le _) (Real.Gamma_nonneg_of_nonneg ha.le))
      (div_nonneg (Real.rpow_nonneg hr.le _) (Real.Gamma_nonneg_of_nonneg hb.le))
  have hmono : 0 ≤ p.1 ^ (a - 1) * (1 - p.1) ^ (b - 1) :=
    mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg (sub_nonneg.2 hp.1.2.le) _)
  unfold betaFactorIntegrand betaMonomial
  by_cases hmem : p.1 ∈ s
  · have hmem' : ratioMap p ∈ (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' s := by
      change (ratioMap p).1 / ((ratioMap p).1 + (ratioMap p).2) ∈ s
      rwa [hratio]
    rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
    simp only [gammaPDF, ratioMap]
    rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr (p.2 * p.1)),
      ← ENNReal.ofReal_mul hp.2.le]
    rw [← ENNReal.ofReal_mul hpref,
      ← ENNReal.ofReal_mul (mul_nonneg hpref hmono)]
    exact congrArg ENNReal.ofReal hreal
  · have hmem' : ratioMap p ∉ (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' s := by
      change (ratioMap p).1 / ((ratioMap p).1 + (ratioMap p).2) ∉ s
      rwa [hratio]
    rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
    simp

theorem measurable_betaMonomial (a b : ℝ) : Measurable (betaMonomial a b) := by
  unfold betaMonomial
  fun_prop

theorem measurable_betaRadialReal (a b : ℝ) : Measurable (betaRadialReal a b) := by
  unfold betaRadialReal
  fun_prop

theorem measurable_betaFactor {a b : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    AEMeasurable (betaFactorIntegrand a b s) ((volume : Measure ℝ).prod volume) := by
  unfold betaFactorIntegrand
  have hind : Measurable (fun p : ℝ × ℝ => s.indicator (betaMonomial a b) p.1) :=
    ((measurable_betaMonomial a b).indicator hs).comp measurable_fst
  have hrad : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (betaRadialReal a b p.2)) := by
    simpa only [Function.comp_def] using
      (measurable_betaRadialReal a b).ennreal_ofReal.comp measurable_snd
  convert (Measurable.mul (Measurable.mul measurable_const hind) hrad).aemeasurable using 1

theorem lintegral_betaFactor_radial {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : Set ℝ) (u : ℝ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), betaFactorIntegrand a b s (u, t) =
      (ENNReal.ofReal (betaPrefactor a b) * s.indicator (betaMonomial a b) u) *
        ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (a + b) * Real.Gamma (a + b)) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hrad : Measurable (fun t => ENNReal.ofReal (betaRadialReal a b t)) :=
    (measurable_betaRadialReal a b).ennreal_ofReal
  rw [show (fun t : ℝ => betaFactorIntegrand a b s (u, t)) =
      (fun t => (ENNReal.ofReal (betaPrefactor a b) * s.indicator (betaMonomial a b) u) *
        ENNReal.ofReal (betaRadialReal a b t)) by
    funext t
    rfl]
  rw [lintegral_const_mul _ hrad]
  congr 1
  simpa only [betaRadialReal] using
    (lintegral_gammaRadial (add_pos ha hb) hr)

theorem betaChart_factor {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (s : Set ℝ) :
    (ENNReal.ofReal (betaPrefactor a b) * s.indicator (betaMonomial a b) u) *
        ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (a + b) * Real.Gamma (a + b)) =
      s.indicator (betaPDF a b) u := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hpref : 0 ≤ betaPrefactor a b := by
    unfold betaPrefactor
    exact mul_nonneg
      (div_nonneg (Real.rpow_nonneg hr.le _) (Real.Gamma_nonneg_of_nonneg ha.le))
      (div_nonneg (Real.rpow_nonneg hr.le _) (Real.Gamma_nonneg_of_nonneg hb.le))
  have hbeta : 0 ≤ 1 / beta a b := one_div_nonneg.2 (beta_pos ha hb).le
  unfold betaMonomial
  by_cases hus : u ∈ s
  · rw [Set.indicator_of_mem hus, Set.indicator_of_mem hus]
    rw [betaPDF_of_pos_lt_one hu.1 hu.2]
    calc
      ENNReal.ofReal (betaPrefactor a b) *
          ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1)) *
          ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (a + b) * Real.Gamma (a + b)) =
          (ENNReal.ofReal (betaPrefactor a b) *
            ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (a + b) * Real.Gamma (a + b))) *
            ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by ac_rfl
      _ = ENNReal.ofReal (betaPrefactor a b *
            ((1 / (1 / 2 : ℝ)) ^ (a + b) * Real.Gamma (a + b))) *
            ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by
        rw [ENNReal.ofReal_mul hpref]
      _ = ENNReal.ofReal (1 / beta a b) *
            ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by
        unfold betaPrefactor
        rw [betaNormalizer_cancellation ha hb hr]
      _ = ENNReal.ofReal ((1 / beta a b) *
            (u ^ (a - 1) * (1 - u) ^ (b - 1))) := by
        rw [← ENNReal.ofReal_mul hbeta]
      _ = _ := by congr 1; ring
  · rw [Set.indicator_of_notMem hus, Set.indicator_of_notMem hus]
    simp

theorem betaMeasure_apply_Ioo (a b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    betaMeasure a b s = ∫⁻ u in Set.Ioo (0 : ℝ) 1, s.indicator (betaPDF a b) u := by
  rw [betaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs]
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · simp [Set.indicator_of_mem hu]
  · have hu' : u ≤ 0 ∨ 1 ≤ u := by
      by_cases hu0 : u ≤ 0
      · exact Or.inl hu0
      · exact Or.inr (le_of_not_gt fun hlt => hu ⟨lt_of_not_ge hu0, hlt⟩)
    have hz : betaPDF a b u = 0 := by
      rcases hu' with hu0 | hu1
      · exact betaPDF_eq_zero_of_nonpos hu0
      · exact betaPDF_eq_zero_of_one_le hu1
    simp [Set.indicator_of_notMem hu, hz]

theorem map_ratio_gammaPair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Measure.map (fun q : ℝ × ℝ => q.1 / (q.1 + q.2))
      ((gammaMeasure a (1 / 2)).prod (gammaMeasure b (1 / 2))) = betaMeasure a b := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  let : IsProbabilityMeasure (gammaMeasure a (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure ha hr
  let : IsProbabilityMeasure (gammaMeasure b (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hb hr
  have hmeas : Measurable (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) := by fun_prop
  ext s hs
  have hpre : MeasurableSet ((fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' s) := hmeas hs
  have hrestrict : ((gammaMeasure a (1 / 2)).prod (gammaMeasure b (1 / 2))).restrict
      ratioTarget = (gammaMeasure a (1 / 2)).prod (gammaMeasure b (1 / 2)) :=
    Measure.restrict_eq_self_of_ae_mem (gammaPair_eventually_pos ha hb hr)
  calc
    Measure.map (fun q : ℝ × ℝ => q.1 / (q.1 + q.2))
        ((gammaMeasure a (1 / 2)).prod (gammaMeasure b (1 / 2))) s =
      (((gammaMeasure a (1 / 2)).prod (gammaMeasure b (1 / 2))).restrict ratioTarget)
        ((fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' s) := by
      rw [Measure.map_apply hmeas hs, hrestrict]
    _ = ∫⁻ q in ratioTarget,
        ((fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' s).indicator
          (fun q => gammaPDF a (1 / 2) q.1 * gammaPDF b (1 / 2) q.2) q := by
      rw [gammaPair_prod_withDensity, ratioTarget,
        restrict_withDensity (measurableSet_Ioi.prod measurableSet_Ioi),
        withDensity_apply _ hpre, lintegral_indicator hpre]
      rw [Measure.volume_eq_prod]
    _ = ∫⁻ p in ratioSource, ENNReal.ofReal p.2 *
        (((fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' s).indicator
          (fun q => gammaPDF a (1 / 2) q.1 * gammaPDF b (1 / 2) q.2) (ratioMap p)) :=
      lintegral_ratioMap _
    _ = ∫⁻ p in ratioSource, betaFactorIntegrand a b s p := by
      apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi)
      intro p hp
      exact ratioDensity_factor ha hb hp s
    _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioi (0 : ℝ),
        betaFactorIntegrand a b s (u, t) := by
      rw [ratioSource, Measure.volume_eq_prod]
      exact setLIntegral_prod (s := Set.Ioo (0 : ℝ) 1) (t := Set.Ioi 0) _
        (measurable_betaFactor (a := a) (b := b) hs).restrict
    _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        (ENNReal.ofReal (betaPrefactor a b) * s.indicator (betaMonomial a b) u) *
          ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (a + b) * Real.Gamma (a + b)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u _hu
      exact lintegral_betaFactor_radial ha hb s u
    _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, s.indicator (betaPDF a b) u := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      exact betaChart_factor ha hb hu s
    _ = betaMeasure a b s := (betaMeasure_apply_Ioo a b hs).symm

theorem gaussianColumns_map_first_tailSquaredLength {N D : ℕ}
    (hN : 0 < N) (hND : 0 < N * D) :
    Measure.map (fun z : Fin (D + 1) → CVector N =>
      (‖z 0‖ ^ 2, ∑ j : Fin D, ‖z j.succ‖ ^ 2)) (gaussianColumns N (D + 1)) =
        (gammaMeasure N (1 / 2)).prod (gammaMeasure (N * D) (1 / 2)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => CVector N) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (D + 1) => complexGaussian N) 0
  have hm : Measurable (fun p : CVector N × (Fin D → CVector N) =>
      (‖p.1‖ ^ 2, totalSquaredLength p.2)) :=
    (measurable_fst.norm.pow_const 2).prodMk
      ((measurable_totalSquaredLength N D).comp measurable_snd)
  change Measure.map ((fun p : CVector N × (Fin D → CVector N) =>
    (‖p.1‖ ^ 2, totalSquaredLength p.2)) ∘ e) (gaussianColumns N (D + 1)) = _
  rw [← Measure.map_map hm e.measurable, he.map_eq]
  calc
    Measure.map (fun p : CVector N × (Fin D → CVector N) =>
        (‖p.1‖ ^ 2, totalSquaredLength p.2))
        ((complexGaussian N).prod (gaussianColumns N D)) =
        (Measure.map (fun x : CVector N => ‖x‖ ^ 2) (complexGaussian N)).prod
          (Measure.map (totalSquaredLength (N := N) (D := D)) (gaussianColumns N D)) :=
      (Measure.map_prod_map (f := fun x : CVector N => ‖x‖ ^ 2)
        (g := totalSquaredLength (N := N) (D := D))
        (complexGaussian N) (gaussianColumns N D)
        (measurable_norm.pow_const 2) (measurable_totalSquaredLength N D)).symm
    _ = _ := by rw [map_norm_sq_complexGaussian hN, gaussianColumns_map_totalSquaredLength hND]

theorem gaussianColumns_map_tail {N D : ℕ} :
    Measure.map (fun z : Fin (D + 1) → CVector N => fun j : Fin D => z j.succ)
      (gaussianColumns N (D + 1)) = gaussianColumns N D := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => CVector N) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (D + 1) => complexGaussian N) 0
  change Measure.map (Prod.snd ∘ e) (gaussianColumns N (D + 1)) = _
  rw [← Measure.map_map measurable_snd e.measurable, he.map_eq, Measure.map_snd_prod]
  simp

theorem gaussianColumns_map_firstSquaredLength {N D : ℕ} (hN : 0 < N) :
    Measure.map (fun z : Fin (D + 1) → CVector N => ‖z 0‖ ^ 2)
      (gaussianColumns N (D + 1)) = gammaMeasure N (1 / 2) := by
  rw [← map_norm_sq_complexGaussian hN]
  have he := measurePreserving_gaussianColumns_eval N (D + 1) 0
  change Measure.map ((fun x : CVector N => ‖x‖ ^ 2) ∘ Function.eval 0)
    (gaussianColumns N (D + 1)) = _
  rw [← Measure.map_map (by fun_prop) he.measurable, he.map_eq]

theorem gaussianColumns_map_tailSquaredLength {N D : ℕ} (hND : 0 < N * D) :
    Measure.map (fun z : Fin (D + 1) → CVector N => ∑ j : Fin D, ‖z j.succ‖ ^ 2)
      (gaussianColumns N (D + 1)) = gammaMeasure (N * D) (1 / 2) := by
  rw [← gaussianColumns_map_totalSquaredLength hND]
  conv_rhs => rw [← gaussianColumns_map_tail (N := N) (D := D)]
  rw [Measure.map_map (measurable_totalSquaredLength N D) (by fun_prop)]
  congr 1

theorem gaussianColumns_map_firstNormalizedSquaredLength {N D : ℕ}
    (hN : 0 < N) (hD : 0 < D) :
    Measure.map (fun z : Fin (D + 1) → CVector N =>
      (normalizedSquaredLengths z).1 0) (gaussianColumns N (D + 1)) =
        betaMeasure N (N * D) := by
  have hND : 0 < N * D := Nat.mul_pos hN hD
  have hpoint : (fun z : Fin (D + 1) → CVector N =>
      (normalizedSquaredLengths z).1 0) =ᵐ[gaussianColumns N (D + 1)]
      (fun z => ‖z 0‖ ^ 2 / (‖z 0‖ ^ 2 + ∑ j : Fin D, ‖z j.succ‖ ^ 2)) := by
    filter_upwards [gaussianColumns_eventually_totalSquaredLength_pos hN (Nat.succ_pos D)]
      with z hz
    rw [normalizedSquaredLengths_apply z hz]
    simp [totalSquaredLength, Fin.sum_univ_succ]
  calc
    Measure.map (fun z : Fin (D + 1) → CVector N =>
        (normalizedSquaredLengths z).1 0) (gaussianColumns N (D + 1)) =
        Measure.map (fun z : Fin (D + 1) → CVector N =>
          ‖z 0‖ ^ 2 / (‖z 0‖ ^ 2 + ∑ j : Fin D, ‖z j.succ‖ ^ 2))
          (gaussianColumns N (D + 1)) := Measure.map_congr hpoint
    _ = betaMeasure N (N * D) := by
      rw [← map_ratio_gammaPair (by exact_mod_cast hN) (by exact_mod_cast hND),
        ← gaussianColumns_map_first_tailSquaredLength hN hND,
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl

theorem measurable_firstNormalizedSquaredLength (N D : ℕ) :
    Measurable (fun z : Fin (D + 1) → CVector N =>
      (normalizedSquaredLengths z).1 0) := by
  exact ((measurable_pi_apply (0 : Fin (D + 1))).comp measurable_subtype_coe).comp
    (measurable_normalizedSquaredLengths N D)

theorem normalizedSquaredLengths_zero {N : ℕ} (z : Fin (0 + 1) → CVector N) :
    (normalizedSquaredLengths z).1 0 = 1 := by
  have hsum := (normalizedSquaredLengths z).2.2
  simpa [Fin.sum_univ_one] using hsum

end

end Tensorization.HaarGaussian
