module

public import Tensorization.Probability.WishartLaw.SpectralJacobian
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Convex.StdSimplex

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius
open Tensorization Tensorization.HaarGaussian

noncomputable section

/-- Unitary congruence restricted to positive-definite Hermitian coordinates. -/
noncomputable def positiveHermitianCongr {d : ℕ} (V : MatrixUnitary d) :
    PositiveHermitian d → PositiveHermitian d :=
  fun q => ⟨hermitianCongr V q.1, by
    have hC : (star (V : CMatrix d) * matrixOfHermitianCoords q.1 * (V : CMatrix d)).PosDef :=
      (Matrix.IsUnit.posDef_star_left_conjugate_iff (Unitary.isUnit_coe (U := V))).2 q.2
    rw [hermitianCongr, matrixOfHermitianCoords_hermitianCoordsOfMatrix _ hC.1]
    exact hC⟩

private def unitaryGL {d : ℕ} (V : MatrixUnitary d) : GLCarrier d :=
  ⟨euclideanOfMatrix (V : CMatrix d), by
    rw [matrixOfEuclidean_euclideanOfMatrix]
    exact (V : CMatrix d).isUnit_iff_isUnit_det.mp (Unitary.isUnit_coe (U := V))⟩

private theorem glMatrix_unitaryGL {d : ℕ} (V : MatrixUnitary d) :
    glMatrix (unitaryGL V) = (V : CMatrix d) := by
  rw [unitaryGL, glMatrix, matrixOfEuclidean_euclideanOfMatrix]

private theorem positiveHermitianCongr_eq_positiveCongr {d : ℕ} (V : MatrixUnitary d) :
    positiveHermitianCongr V = positiveCongr (unitaryGL V) := by
  funext q
  apply Subtype.ext
  rfl

private theorem measurable_positiveHermitianCongr {d : ℕ} (V : MatrixUnitary d) :
    Measurable (positiveHermitianCongr V) := by
  rw [positiveHermitianCongr_eq_positiveCongr]
  exact (positiveCongrMeasurableEquiv (unitaryGL V)).measurable

private theorem matrixOfHermitianCoords_positiveHermitianCongr {d : ℕ}
    (V : MatrixUnitary d) (q : PositiveHermitian d) :
    matrixOfHermitianCoords (positiveHermitianCongr V q).1 =
      star (V : CMatrix d) * matrixOfHermitianCoords q.1 * (V : CMatrix d) := by
  have hC : (star (V : CMatrix d) * matrixOfHermitianCoords q.1 * (V : CMatrix d)).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (Unitary.isUnit_coe (U := V))).2 q.2
  exact matrixOfHermitianCoords_hermitianCoordsOfMatrix _ hC.1

private theorem trace_star_unitary_mul {d : ℕ} (V : MatrixUnitary d) (A : CMatrix d) :
    (star (V : CMatrix d) * A * (V : CMatrix d)).trace = A.trace := by
  have hV : (V : CMatrix d) * star (V : CMatrix d) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self V
  rw [Matrix.trace_mul_comm (star (V : CMatrix d) * A) (V : CMatrix d),
    ← Matrix.mul_assoc, hV, Matrix.one_mul]

private theorem det_star_unitary_mul {d : ℕ} (V : MatrixUnitary d) (A : CMatrix d) :
    (star (V : CMatrix d) * A * (V : CMatrix d)).det = A.det := by
  have hV : (V : CMatrix d) * star (V : CMatrix d) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self V
  rw [Matrix.det_mul_comm (star (V : CMatrix d) * A) (V : CMatrix d),
    ← Matrix.mul_assoc, hV, Matrix.one_mul]

private theorem wishartMatrixKernelReal_positiveHermitianCongr {n d : ℕ}
    (V : MatrixUnitary d) (q : PositiveHermitian d) :
    wishartMatrixKernelReal n d (positiveHermitianCongr V q) = wishartMatrixKernelReal n d q := by
  rw [wishartMatrixKernelReal, wishartMatrixKernelReal,
    matrixOfHermitianCoords_positiveHermitianCongr, det_star_unitary_mul,
    trace_star_unitary_mul]

private theorem wishartMatrixKernel_positiveHermitianCongr {n d : ℕ}
    (V : MatrixUnitary d) (q : PositiveHermitian d) :
    wishartMatrixKernel n d (positiveHermitianCongr V q) = wishartMatrixKernel n d q := by
  rw [wishartMatrixKernel, wishartMatrixKernel,
    wishartMatrixKernelReal_positiveHermitianCongr]

private theorem measurable_wishartMatrixKernel (n d : ℕ) :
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

private theorem map_wishartMatrixReferenceMeasure_positiveHermitianCongr {n d : ℕ}
    (V : MatrixUnitary d) :
    Measure.map (positiveHermitianCongr V) (wishartMatrixReferenceMeasure n d) =
      wishartMatrixReferenceMeasure n d := by
  let A := unitaryGL V
  let e := positiveCongrMeasurableEquiv A
  have hnorm : ‖(glMatrix A).det‖ = 1 := by
    rw [glMatrix_unitaryGL]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary V.prop)
  have hvol : Measure.map (positiveCongr A) (positiveHermitianVolume d) =
      positiveHermitianVolume d := by
    rw [map_positiveHermitianVolume_positiveCongr A, hnorm]
    simp
  rw [positiveHermitianCongr_eq_positiveCongr V]
  have hAmeas : Measurable (positiveCongr A) := (positiveCongrMeasurableEquiv A).measurable
  ext s hs
  change (Measure.map (positiveCongr A) (wishartMatrixReferenceMeasure n d)) s = _
  rw [Measure.map_apply hAmeas hs, wishartMatrixReferenceMeasure,
    withDensity_apply _ (hAmeas hs), withDensity_apply _ hs]
  calc
    (∫⁻ q in positiveCongr A ⁻¹' s, wishartMatrixKernel n d q ∂positiveHermitianVolume d) =
        ∫⁻ q in positiveCongr A ⁻¹' s, wishartMatrixKernel n d (positiveCongr A q)
          ∂positiveHermitianVolume d := by
      apply setLIntegral_congr_fun (hAmeas hs)
      intro q _
      exact (wishartMatrixKernel_positiveHermitianCongr V q).symm
    _ = ∫⁻ q in s, wishartMatrixKernel n d q ∂
          Measure.map (positiveCongr A) (positiveHermitianVolume d) :=
      (setLIntegral_map hs (measurable_wishartMatrixKernel n d) hAmeas).symm
    _ = ∫⁻ q in s, wishartMatrixKernel n d q ∂positiveHermitianVolume d := by rw [hvol]

/-- The normalized Wishart matrix law is invariant under unitary congruence. -/
theorem wishartMatrixMeasure_map_hermitianCongr {n D : ℕ}
    (hn : D + 1 ≤ n) (V : MatrixUnitary (D + 1)) :
    Measure.map (positiveHermitianCongr V) (wishartMatrixMeasure n (D + 1)) =
      wishartMatrixMeasure n (D + 1) := by
  rw [wishartMatrixMeasure_eq_normalized hn,
    Measure.map_smul _ (measurable_positiveHermitianCongr V).aemeasurable,
    map_wishartMatrixReferenceMeasure_positiveHermitianCongr]

/-- The FKM simplex normalizer against the coordinate-chart reference measure. -/
noncomputable def wishartNormalizer (n D : ℕ) : ℝ :=
  ∫ p, wishartKernelReal n D p ∂simplexReference D

/-- The normalized Vandermonde spectral law against `simplexReference`. -/
noncomputable def wishartSpectralMeasure (n D : ℕ) :
    Measure (ProbabilitySimplex (D + 1)) :=
  (simplexReference D).withDensity
    (fun p => ENNReal.ofReal ((wishartNormalizer n D)⁻¹ * wishartKernelReal n D p))

/-- Coordinate permutation on the probability simplex. -/
def simplexPermute {d : ℕ} (π : Equiv.Perm (Fin d)) :
    ProbabilitySimplex d → ProbabilitySimplex d :=
  fun p => ⟨fun i => p.1 (π i), fun i => p.2.1 (π i), by
    simpa only [Function.comp_def] using Equiv.sum_comp π p.1 |>.trans p.2.2⟩

@[simp] theorem simplexPermute_apply {d : ℕ} (π : Equiv.Perm (Fin d))
    (p : ProbabilitySimplex d) (i : Fin d) : (simplexPermute π p).1 i = p.1 (π i) := rfl

@[simp] theorem simplexPermute_refl {d : ℕ} (p : ProbabilitySimplex d) :
    simplexPermute (Equiv.refl _) p = p := by
  apply Subtype.ext
  rfl

theorem simplexPermute_trans {d : ℕ} (π σ : Equiv.Perm (Fin d))
    (p : ProbabilitySimplex d) :
    simplexPermute (π.trans σ) p = simplexPermute π (simplexPermute σ p) := by
  apply Subtype.ext
  funext i
  exact congrArg p.1 (Equiv.trans_apply π σ i)

@[simp] theorem simplexPermute_symm {d : ℕ} (π : Equiv.Perm (Fin d))
    (p : ProbabilitySimplex d) : simplexPermute π.symm (simplexPermute π p) = p := by
  rw [← simplexPermute_trans]
  simp

private theorem measurable_simplexPermute {d : ℕ} (π : Equiv.Perm (Fin d)) :
    Measurable (simplexPermute π) := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp measurable_subtype_coe

private noncomputable def simplexPermuteMeasurableEquiv {d : ℕ} (π : Equiv.Perm (Fin d)) :
    ProbabilitySimplex d ≃ᵐ ProbabilitySimplex d where
  toFun := simplexPermute π
  invFun := simplexPermute π.symm
  left_inv := simplexPermute_symm π
  right_inv := simplexPermute_symm π.symm
  measurable_toFun := measurable_simplexPermute π
  measurable_invFun := measurable_simplexPermute π.symm

/-- Membership in a permutation-invariant event is unchanged by every coordinate permutation. -/
def IsPermutationInvariant {d : ℕ} (s : Set (ProbabilitySimplex d)) : Prop :=
  ∀ π p, simplexPermute π p ∈ s ↔ p ∈ s

/-- The strictly descending, repeated-coordinate-free spectral chamber. -/
def DescendingSimplex (D : ℕ) : Set (ProbabilitySimplex (D + 1)) :=
  {p | StrictAnti p.1}

theorem measurableSet_descendingSimplex (D : ℕ) : MeasurableSet (DescendingSimplex D) := by
  have hset : DescendingSimplex D = ⋂ i : Fin (D + 1), ⋂ j : Fin (D + 1),
      {p : ProbabilitySimplex (D + 1) | i < j → p.1 j < p.1 i} := by
    ext p
    simp only [DescendingSimplex, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i < j
  · have hm : MeasurableSet {p : ProbabilitySimplex (D + 1) | p.1 j < p.1 i} :=
      measurableSet_lt ((measurable_pi_apply j).comp measurable_subtype_coe)
        ((measurable_pi_apply i).comp measurable_subtype_coe)
    simpa [hij] using hm
  · simp [hij]

private theorem map_dirichletMeasure_one_simplexPermute {D : ℕ}
    (π : Equiv.Perm (Fin (D + 1))) :
    Measure.map (simplexPermute π) (dirichletMeasure 1 D) = dirichletMeasure 1 D := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (D + 1) => ℝ) π.symm
  have hE : Measurable E := E.measurable
  let _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have hmapE : Measure.map E (gammaVector 1 (D + 1)) = gammaVector 1 (D + 1) := by
    simpa only [E, gammaVector, Equiv.symm_symm, Nat.cast_one] using
      (Measure.pi_map_piCongrLeft (e := π.symm)
        (fun _ : Fin (D + 1) => gammaMeasure (1 : ℝ) (1 / 2)))
  have hcomm : (fun x => simplexPermute π (normalizeSquaredLengths x)) =ᵐ[gammaVector 1 (D + 1)]
      (fun x => normalizeSquaredLengths (E x)) := by
    filter_upwards [gammaVector_eventually_pos (N := 1) (K := D + 1) (by norm_num)] with x hx
    apply Subtype.ext
    funext i
    have hsum : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => hx j) Finset.univ_nonempty
    have hEx : E x = x ∘ π := by
      funext j
      simp only [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
        Equiv.symm_symm, eq_rec_constant, Function.comp_apply]
    have heq : (∑ j, E x j) = ∑ j, x j := by
      rw [hEx]
      exact Equiv.sum_comp π x
    have hsumE : 0 < ∑ j, E x j := heq.symm ▸ hsum
    rw [simplexPermute_apply,
      normalizeSquaredLengths_apply (x := x) (fun j => (hx j).le) hsum,
      normalizeSquaredLengths_apply (x := E x) (fun j => by
        rw [hEx]
        exact (hx (π j)).le) hsumE]
    change x (π i) / ∑ j, x j = E x i / ∑ j, E x j
    rw [heq, hEx]
    rfl
  rw [← map_normalizeSquaredLengths_gammaVector (N := 1) (D := D) (by norm_num),
    Measure.map_map (measurable_simplexPermute π) measurable_normalizeSquaredLengths]
  calc
    Measure.map (simplexPermute π ∘ normalizeSquaredLengths) (gammaVector 1 (D + 1)) =
        Measure.map (normalizeSquaredLengths ∘ E) (gammaVector 1 (D + 1)) := by
      apply Measure.map_congr
      simpa only [Function.comp_def] using hcomm
    _ = Measure.map normalizeSquaredLengths (Measure.map E (gammaVector 1 (D + 1))) := by
      rw [Measure.map_map measurable_normalizeSquaredLengths hE]
    _ = Measure.map normalizeSquaredLengths (gammaVector 1 (D + 1)) := by rw [hmapE]

/-- The coordinate-chart `simplexReference` is exactly permutation invariant. -/
theorem measurePreserving_simplexPermute (D : ℕ) (π : Equiv.Perm (Fin (D + 1))) :
    MeasurePreserving (simplexPermute π) (simplexReference D) (simplexReference D) := by
  refine ⟨measurable_simplexPermute π, ?_⟩
  have hmap := map_dirichletMeasure_one_simplexPermute (D := D) π
  rw [dirichletMeasure_one,
    Measure.map_smul _ (measurable_simplexPermute π).aemeasurable] at hmap
  ext s hs
  have hs' := congrArg (fun μ : Measure (ProbabilitySimplex (D + 1)) => μ s) hmap
  simp only [smul_apply, smul_eq_mul] at hs'
  exact (ENNReal.mul_right_inj (by simp [Nat.factorial_ne_zero])
    (by simp : (ENNReal.ofReal (Nat.factorial D : ℝ)) ≠ ∞)).mp hs'

@[simp] theorem vandermondeSquared_simplexPermute {d : ℕ} (π : Equiv.Perm (Fin d))
    (w : Fin d → ℝ) : vandermondeSquared (w ∘ π) = vandermondeSquared w := by
  rw [vandermondeSquared_eq_det_sq, vandermondeSquared_eq_det_sq]
  have hmat : Matrix.vandermonde (w ∘ π) = (Matrix.vandermonde w).submatrix π id := rfl
  rw [hmat, Matrix.det_permute, mul_pow]
  have hs : ((Equiv.Perm.sign π : ℤ) ^ 2) = 1 := congrArg Units.val (Int.units_sq _)
  have hsR : (((Equiv.Perm.sign π : ℤ) : ℝ) ^ 2) = 1 := by exact_mod_cast hs
  rw [hsR, one_mul]

theorem wishartKernelReal_simplexPermute (n D : ℕ) (π : Equiv.Perm (Fin (D + 1)))
    (p : ProbabilitySimplex (D + 1)) :
    wishartKernelReal n D (simplexPermute π p) = wishartKernelReal n D p := by
  rw [wishartKernelReal, wishartKernelReal]
  change vandermondeSquared (p.1 ∘ π) * _ = _
  rw [vandermondeSquared_simplexPermute]
  congr 1
  exact Equiv.prod_comp π (fun i => p.1 i ^ (n - (D + 1)))

private theorem wishartKernel_simplexPermute (n D : ℕ) (π : Equiv.Perm (Fin (D + 1)))
    (p : ProbabilitySimplex (D + 1)) :
    wishartKernel n D (simplexPermute π p) = wishartKernel n D p := by
  rw [wishartKernel, wishartKernel, wishartKernelReal_simplexPermute]

private theorem measurable_wishartSpectralDensity (n D : ℕ) :
    Measurable (fun p : ProbabilitySimplex (D + 1) =>
      ENNReal.ofReal ((wishartNormalizer n D)⁻¹ * wishartKernelReal n D p)) :=
  (measurable_const.mul (measurable_wishartKernelReal n D)).ennreal_ofReal

/-- The normalized full-simplex spectral law is invariant under every simplex permutation. -/
theorem wishartSpectralMeasure_map_simplexPermute (n D : ℕ)
    (π : Equiv.Perm (Fin (D + 1))) :
    Measure.map (simplexPermute π) (wishartSpectralMeasure n D) = wishartSpectralMeasure n D := by
  let e := simplexPermuteMeasurableEquiv π
  ext s hs
  rw [Measure.map_apply (measurable_simplexPermute π) hs, wishartSpectralMeasure,
    withDensity_apply _ ((measurable_simplexPermute π) hs), withDensity_apply _ hs]
  have hmap := (measurePreserving_simplexPermute D π).map_eq
  calc
    (∫⁻ p in simplexPermute π ⁻¹' s,
        ENNReal.ofReal ((wishartNormalizer n D)⁻¹ * wishartKernelReal n D p)
          ∂simplexReference D) =
        ∫⁻ p in simplexPermute π ⁻¹' s,
          ENNReal.ofReal ((wishartNormalizer n D)⁻¹ *
            wishartKernelReal n D (simplexPermute π p)) ∂simplexReference D := by
      apply setLIntegral_congr_fun ((measurable_simplexPermute π) hs)
      intro p _
      dsimp only
      rw [wishartKernelReal_simplexPermute]
    _ = ∫⁻ p in s, ENNReal.ofReal ((wishartNormalizer n D)⁻¹ * wishartKernelReal n D p)
          ∂Measure.map (simplexPermute π) (simplexReference D) :=
      (setLIntegral_map hs (measurable_wishartSpectralDensity n D)
        (measurable_simplexPermute π)).symm
    _ = _ := by rw [hmap]

private theorem isCompact_probabilitySimplex (d : ℕ) :
    IsCompact {p : Fin d → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
  let _ := Convexity.StdSimplex.compactSpace ℝ (Fin d)
  rw [show {p : Fin d → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} =
      Set.range (fun t ↦ t.weights : Convexity.StdSimplex ℝ (Fin d) → (Fin d → ℝ)) by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext p
    simp]
  simpa only [Set.image_univ] using
    (isCompact_univ : IsCompact (Set.univ : Set (Convexity.StdSimplex ℝ (Fin d)))).image
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuous

theorem continuous_wishartKernelReal (n D : ℕ) : Continuous (wishartKernelReal n D) := by
  apply Continuous.mul
  · apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    exact (((continuous_apply j).comp continuous_subtype_val).sub
      ((continuous_apply i).comp continuous_subtype_val)).pow 2
  · apply continuous_finsetProd
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).pow _

private noncomputable def positiveSimplexPoint (D : ℕ) : ProbabilitySimplex (D + 1) :=
  normalizeSquaredLengths (fun i : Fin (D + 1) => (i : ℝ) + 1)

private theorem positiveSimplexPoint_sum_pos (D : ℕ) :
    0 < ∑ i : Fin (D + 1), ((i : ℝ) + 1) := by
  apply Finset.sum_pos
  · intro i _
    positivity
  · exact Finset.univ_nonempty

private theorem positiveSimplexPoint_apply {D : ℕ} (i : Fin (D + 1)) :
    (positiveSimplexPoint D).1 i = ((i : ℝ) + 1) / ∑ j : Fin (D + 1), ((j : ℝ) + 1) := by
  exact normalizeSquaredLengths_apply (fun j => by positivity) (positiveSimplexPoint_sum_pos D) i

private theorem positiveSimplexPoint_pos {D : ℕ} (i : Fin (D + 1)) :
    0 < (positiveSimplexPoint D).1 i := by
  rw [positiveSimplexPoint_apply]
  exact div_pos (by positivity) (positiveSimplexPoint_sum_pos D)

private theorem positiveSimplexPoint_injective (D : ℕ) :
    Function.Injective (positiveSimplexPoint D).1 := by
  intro i j hij
  rw [positiveSimplexPoint_apply, positiveSimplexPoint_apply] at hij
  have hc : (i : ℝ) + 1 = (j : ℝ) + 1 :=
    (div_left_inj₀ (positiveSimplexPoint_sum_pos D).ne').mp hij
  apply Fin.ext
  have hc' : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast hc'

private theorem wishartKernelReal_positiveSimplexPoint (n D : ℕ) :
    0 < wishartKernelReal n D (positiveSimplexPoint D) := by
  apply mul_pos
  · exact (vandermondeSquared_pos_iff _).mpr (positiveSimplexPoint_injective D)
  · exact Finset.prod_pos fun i _ => pow_pos (positiveSimplexPoint_pos i) _

private theorem simplexChartEquiv_castSucc {D : ℕ} (x : SimplexChart D) (j : Fin D) :
    (simplexChartEquiv D x).1 j.castSucc = x.1 j := by
  simp only [simplexChartEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    simplexComplete_castSucc]

private theorem simplexChartEquiv_last {D : ℕ} (x : SimplexChart D) :
    (simplexChartEquiv D x).1 (Fin.last D) = 1 - ∑ j : Fin D, x.1 j := by
  simp only [simplexChartEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    simplexComplete_last]

private noncomputable def wishartChartKernelReal (n D : ℕ) (y : Fin D → ℝ) : ℝ :=
  vandermondeSquared (simplexComplete y) * ∏ i, simplexComplete y i ^ (n - (D + 1))

private theorem continuous_wishartChartKernelReal (n D : ℕ) :
    Continuous (wishartChartKernelReal n D) := by
  have hcomp : Continuous (simplexComplete (D := D)) := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [simplexComplete_last]
      fun_prop
    · simp only [simplexComplete_castSucc]
      fun_prop
  apply Continuous.mul
  · apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    exact ((continuous_apply j).comp hcomp).sub ((continuous_apply i).comp hcomp) |>.pow 2
  · apply continuous_finsetProd
    intro i _
    exact ((continuous_apply i).comp hcomp).pow _

private theorem wishartChartKernelReal_eq {n D : ℕ} {y : Fin D → ℝ}
    (hy : y ∈ simplexOpenChart D) :
    wishartChartKernelReal n D y = wishartKernelReal n D (simplexOpenPoint hy) := rfl

private theorem wishartChartKernelReal_chartEquiv {n D : ℕ} (x : SimplexChart D) :
    wishartChartKernelReal n D x.1 = wishartKernelReal n D (simplexChartEquiv D x) := rfl

private theorem simplexReference_wishartKernelReal_support_pos (n D : ℕ) :
    0 < simplexReference D (Function.support (wishartKernelReal n D)) := by
  let P : Set (ProbabilitySimplex (D + 1)) := {p | ∀ i, 0 < p.1 i}
  let U : Set (ProbabilitySimplex (D + 1)) := Function.support (wishartKernelReal n D) ∩ P
  have hPopen : IsOpen P := by
    change IsOpen {p : ProbabilitySimplex (D + 1) | ∀ i, 0 < p.1 i}
    rw [show {p : ProbabilitySimplex (D + 1) | ∀ i, 0 < p.1 i} =
      ⋂ i : Fin (D + 1), {p : ProbabilitySimplex (D + 1) | 0 < p.1 i} from by
        ext p
        simp]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hUopen : IsOpen U := (continuous_wishartKernelReal n D).isOpen_support.inter hPopen
  have hUne : U.Nonempty := by
    refine ⟨positiveSimplexPoint D, wishartKernelReal_positiveSimplexPoint n D |>.ne', ?_⟩
    exact positiveSimplexPoint_pos
  let V : Set (SimplexChart D) := (simplexChartEquiv D) ⁻¹' U
  let W : Set (Fin D → ℝ) := simplexOpenChart D ∩ Function.support (wishartChartKernelReal n D)
  have hOpenChart : IsOpen (simplexOpenChart D) := by
    rw [simplexOpenChart]
    rw [show {x : Fin D → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} =
      {x : Fin D → ℝ | ∀ i, 0 < x i} ∩ {x : Fin D → ℝ | ∑ i, x i < 1} from by
        ext x
        rfl]
    apply IsOpen.inter
    · rw [show {x : Fin D → ℝ | ∀ i, 0 < x i} =
        ⋂ i : Fin D, {x : Fin D → ℝ | 0 < x i} from by ext x; simp]
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt continuous_const (continuous_apply i)
    · exact isOpen_lt (by fun_prop) continuous_const
  have hWopen : IsOpen W := hOpenChart.inter
    (continuous_wishartChartKernelReal n D).isOpen_support
  have hWne : W.Nonempty := by
    let y : Fin D → ℝ := fun j => (positiveSimplexPoint D).1 j.castSucc
    have hy : y ∈ simplexOpenChart D := by
      constructor
      · intro j
        exact positiveSimplexPoint_pos j.castSucc
      · have hsum := (positiveSimplexPoint D).2.2
        rw [Fin.sum_univ_castSucc] at hsum
        have hlast := positiveSimplexPoint_pos (Fin.last D)
        change ∑ j : Fin D, (positiveSimplexPoint D).1 j.castSucc < 1
        linarith
    refine ⟨y, hy, ?_⟩
    rw [Function.mem_support, wishartChartKernelReal_eq hy]
    have heq : simplexOpenPoint hy = positiveSimplexPoint D := by
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hsum := (positiveSimplexPoint D).2.2
        rw [Fin.sum_univ_castSucc] at hsum
        simp only [simplexOpenPoint_apply, simplexComplete_last]
        change 1 - ∑ j : Fin D, (positiveSimplexPoint D).1 j.castSucc =
          (positiveSimplexPoint D).1 (Fin.last D)
        linarith
      · simp [simplexOpenPoint_apply, y]
    rw [heq]
    exact wishartKernelReal_positiveSimplexPoint n D |>.ne'
  have himage : Subtype.val '' V = W := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxopen : x.1 ∈ simplexOpenChart D := by
        have hxP : simplexChartEquiv D x ∈ P := hx.2
        constructor
        · intro j
          rw [← simplexChartEquiv_castSucc]
          exact hxP j.castSucc
        · have hlast := hxP (Fin.last D)
          rw [simplexChartEquiv_last] at hlast
          exact sub_pos.mp hlast
      refine ⟨hxopen, ?_⟩
      rw [Function.mem_support, wishartChartKernelReal_chartEquiv]
      exact hx.1
    · intro hy
      have hyopen : y ∈ simplexOpenChart D := hy.1
      let x : SimplexChart D := ⟨y, fun j => (hyopen.1 j).le, hyopen.2.le⟩
      have hx : x ∈ V := by
        refine ⟨?_, ?_⟩
        · change wishartKernelReal n D (simplexChartEquiv D x) ≠ 0
          have hpoint : simplexChartEquiv D x = simplexOpenPoint hyopen := by
            apply Subtype.ext
            rfl
          rw [hpoint, ← wishartChartKernelReal_eq hyopen]
          exact hy.2
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [simplexChartEquiv_last]
            exact sub_pos.mpr hyopen.2
          · rw [simplexChartEquiv_castSucc]
            exact hyopen.1 j
      exact ⟨x, hx, rfl⟩
  have hVpos : 0 < simplexChartMeasure D V := by
    rw [simplexChartMeasure]
    have hcomp := (MeasurableEmbedding.subtype_coe (measurableSet_simplexClosedChart D)).comap_apply
      (volume : Measure (Fin D → ℝ)) V
    have hpos : 0 < volume W := hWopen.measure_pos volume hWne
    have hposImage : 0 < volume (Subtype.val '' V) := himage.symm ▸ hpos
    exact hcomp.symm ▸ hposImage
  have hUpos : 0 < simplexReference D U := by
    rw [simplexReference, Measure.map_apply (simplexChartEquiv D).measurable hUopen.measurableSet]
    exact hVpos
  exact hUpos.trans_le (measure_mono Set.inter_subset_left)

theorem integrable_wishartKernelReal (n D : ℕ) :
    Integrable (wishartKernelReal n D) (simplexReference D) := by
  let _ : CompactSpace (ProbabilitySimplex (D + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_probabilitySimplex (D + 1))
  simpa only [integrableOn_univ] using
    (ContinuousOn.integrableOn_compact (μ := simplexReference D) isCompact_univ
      (continuous_wishartKernelReal n D).continuousOn)

/-- The FKM normalizer is strictly positive in the Wishart dimension range. -/
theorem wishartNormalizer_pos {n D : ℕ} (_hn : D + 1 ≤ n) : 0 < wishartNormalizer n D := by
  rw [wishartNormalizer]
  exact (integral_pos_iff_support_of_nonneg (wishartKernelReal_nonneg n D)
    (integrable_wishartKernelReal n D)).mpr (simplexReference_wishartKernelReal_support_pos n D)

/-- The normalized spectral law has total mass one. -/
theorem wishartSpectralMeasure_univ {n D : ℕ} (hn : D + 1 ≤ n) :
    wishartSpectralMeasure n D Set.univ = 1 := by
  have hZ := wishartNormalizer_pos hn
  rw [wishartSpectralMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpoint : (fun p : ProbabilitySimplex (D + 1) =>
      ENNReal.ofReal ((wishartNormalizer n D)⁻¹ * wishartKernelReal n D p)) =
      fun p => ENNReal.ofReal (wishartNormalizer n D)⁻¹ * wishartKernel n D p := by
    funext p
    rw [wishartKernel]
    exact ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)
  rw [hpoint]
  simp only [wishartKernel]
  rw [lintegral_const_mul _ (measurable_wishartKernelReal n D).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_wishartKernelReal n D)
      (Eventually.of_forall (wishartKernelReal_nonneg n D))]
  rw [← wishartNormalizer, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (wishartNormalizer n D)⁻¹),
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

noncomputable instance instIsProbabilityMeasureWishartSpectralMeasure
    (n D : ℕ) [Fact (D + 1 ≤ n)] : IsProbabilityMeasure (wishartSpectralMeasure n D) where
  measure_univ := wishartSpectralMeasure_univ Fact.out

private noncomputable def vandermondeMvPolynomial (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  (Matrix.vandermonde (fun i => MvPolynomial.X i)).det

private theorem aeval_vandermondeMvPolynomial {d : ℕ} (x : Fin d → ℝ) :
    MvPolynomial.aeval x (vandermondeMvPolynomial d) = (Matrix.vandermonde x).det := by
  change ((MvPolynomial.aeval x).toRingHom) (vandermondeMvPolynomial d) = _
  rw [vandermondeMvPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

private theorem vandermondeMvPolynomial_ne_zero (d : ℕ) : vandermondeMvPolynomial d ≠ 0 := by
  intro hp
  have hev := aeval_vandermondeMvPolynomial (fun i : Fin d => (i : ℝ))
  rw [hp, map_zero] at hev
  have hinj : Function.Injective (fun i : Fin d => (i : ℝ)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) hev.symm

private def injectiveSimplex (d : ℕ) : Set (ProbabilitySimplex d) :=
  {p | Function.Injective p.1}

private theorem injectiveSimplex_compl_eq {d : ℕ} :
    (injectiveSimplex d)ᶜ = {p : ProbabilitySimplex d |
      MvPolynomial.aeval p.1 (vandermondeMvPolynomial d) = 0} := by
  ext p
  change (¬ Function.Injective p.1) ↔
    MvPolynomial.aeval p.1 (vandermondeMvPolynomial d) = 0
  rw [aeval_vandermondeMvPolynomial]
  simpa only [ne_eq, not_not] using
    (not_congr (Matrix.det_vandermonde_ne_zero_iff (v := p.1))).symm

private theorem measurableSet_injectiveSimplex (d : ℕ) : MeasurableSet (injectiveSimplex d) := by
  rw [← compl_compl (injectiveSimplex d), injectiveSimplex_compl_eq]
  exact (((MvPolynomial.continuous_eval _).comp continuous_subtype_val).measurable
    (measurableSet_singleton 0)).compl

private noncomputable def simplexCompleteMvPolynomial {D : ℕ} (i : Fin (D + 1)) :
    MvPolynomial (Fin D) ℝ :=
  Fin.lastCases (1 - ∑ j : Fin D, MvPolynomial.X j) (fun j => MvPolynomial.X j) i

private noncomputable def vandermondeChartMvPolynomial (D : ℕ) : MvPolynomial (Fin D) ℝ :=
  (Matrix.vandermonde (simplexCompleteMvPolynomial (D := D))).det

private theorem aeval_vandermondeChartMvPolynomial {D : ℕ} (y : Fin D → ℝ) :
    MvPolynomial.aeval y (vandermondeChartMvPolynomial D) =
      (Matrix.vandermonde (simplexComplete y)).det := by
  change ((MvPolynomial.aeval y).toRingHom) (vandermondeChartMvPolynomial D) = _
  rw [vandermondeChartMvPolynomial, RingHom.map_det]
  congr 1
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [Matrix.vandermonde_apply, simplexCompleteMvPolynomial]
  · simp [Matrix.vandermonde_apply, simplexCompleteMvPolynomial]

private theorem vandermondeChartMvPolynomial_ne_zero (D : ℕ) :
    vandermondeChartMvPolynomial D ≠ 0 := by
  let y : Fin D → ℝ := fun j => (positiveSimplexPoint D).1 j.castSucc
  have hy : simplexComplete y = (positiveSimplexPoint D).1 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hsum := (positiveSimplexPoint D).2.2
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [simplexComplete_last]
      change 1 - ∑ j : Fin D, (positiveSimplexPoint D).1 j.castSucc =
        (positiveSimplexPoint D).1 (Fin.last D)
      linarith
    · simp only [simplexComplete_castSucc, y]
  intro hp
  have hev := aeval_vandermondeChartMvPolynomial y
  rw [hp, map_zero, hy] at hev
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr (positiveSimplexPoint_injective D)) hev.symm

private theorem simplexReference_noninjective (d : ℕ) :
    simplexReference d (injectiveSimplex (d + 1))ᶜ = 0 := by
  let V : Set (SimplexChart d) := (simplexChartEquiv d) ⁻¹' (injectiveSimplex (d + 1))ᶜ
  have hcomp := (MeasurableEmbedding.subtype_coe (measurableSet_simplexClosedChart d)).comap_apply
    (volume : Measure (Fin d → ℝ)) V
  have hsub : Subtype.val '' V ⊆ {x : Fin d → ℝ |
      MvPolynomial.aeval x (vandermondeChartMvPolynomial d) = 0} := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : simplexChartEquiv d x ∈ (injectiveSimplex (d + 1))ᶜ := hx
    rw [injectiveSimplex_compl_eq] at hx'
    change MvPolynomial.aeval (simplexChartEquiv d x).1
      (vandermondeMvPolynomial (d + 1)) = 0 at hx'
    rw [aeval_vandermondeMvPolynomial] at hx'
    change MvPolynomial.aeval x.1 (vandermondeChartMvPolynomial d) = 0
    rw [aeval_vandermondeChartMvPolynomial]
    simpa only [simplexChartEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] using hx'
  have hnull : volume (Subtype.val '' V) = 0 :=
    measure_mono_null hsub (measure_zero_of_nonzero_mvPolynomial _
      (vandermondeChartMvPolynomial_ne_zero d))
  calc
    simplexReference d (injectiveSimplex (d + 1))ᶜ = simplexChartMeasure d V := by
      rw [simplexReference, Measure.map_apply (simplexChartEquiv d).measurable
        (measurableSet_injectiveSimplex (d + 1)).compl]
    _ = volume (Subtype.val '' V) := hcomp
    _ = 0 := hnull

private theorem measurableSet_permutedDescending {D : ℕ}
    (π : Equiv.Perm (Fin (D + 1))) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) : MeasurableSet (simplexPermute π '' (s ∩ DescendingSimplex D)) :=
  (simplexPermuteMeasurableEquiv π).measurableEmbedding.measurableSet_image.2
    (hs.inter (measurableSet_descendingSimplex D))

private theorem permutedDescending_pairwise {D : ℕ}
    {s : Set (ProbabilitySimplex (D + 1))} :
    PairwiseDisjoint (Set.univ : Set (Equiv.Perm (Fin (D + 1))))
      (fun π => simplexPermute π '' (s ∩ DescendingSimplex D)) := by
  intro π _ τ _ hne
  apply Set.disjoint_left.2
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
  apply hne
  have hxinj : Function.Injective (simplexPermute π p).1 := hp.2.injective.comp π.injective
  have hπanti : Antitone ((simplexPermute π p).1 ∘ π.symm) := by
    simpa only [Function.comp_def, simplexPermute_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hp.2.antitone
  have hτanti : Antitone ((simplexPermute π p).1 ∘ τ.symm) := by
    rw [← hEq]
    simpa only [Function.comp_def, simplexPermute_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hq.2.antitone
  have hunique := Tuple.unique_antitone hπanti hτanti
  have hperms : π.symm = τ.symm := by
    apply Equiv.ext
    intro i
    apply hxinj
    exact congrFun hunique i
  simpa only [Equiv.symm_symm] using congrArg Equiv.symm hperms

private theorem inter_injectiveSimplex_eq_iUnion {D : ℕ}
    {s : Set (ProbabilitySimplex (D + 1))} (hperm : IsPermutationInvariant s) :
    s ∩ injectiveSimplex (D + 1) = ⋃ π : Equiv.Perm (Fin (D + 1)),
      simplexPermute π '' (s ∩ DescendingSimplex D) := by
  ext x
  constructor
  · intro hx
    let σ := Tuple.sortDesc x.1
    let q := simplexPermute σ x
    have hqdesc : q ∈ DescendingSimplex D := by
      exact (Tuple.antitone_sortDesc x.1).strictAnti_of_injective
        (hx.2.comp σ.injective)
    have hqs : q ∈ s := (hperm σ x).2 hx.1
    have hxq : simplexPermute σ.symm q = x := simplexPermute_symm σ x
    exact Set.mem_iUnion.mpr ⟨σ.symm, ⟨q, ⟨hqs, hqdesc⟩, hxq⟩⟩
  · intro hx
    obtain ⟨π, q, hq, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨(hperm π q).2 hq.1, hq.2.injective.comp π.injective⟩

private theorem wishartSpectralMeasure_permutedDescending {n D : ℕ}
    (π : Equiv.Perm (Fin (D + 1))) {t : Set (ProbabilitySimplex (D + 1))}
    (ht : MeasurableSet t) :
    wishartSpectralMeasure n D (simplexPermute π '' t) = wishartSpectralMeasure n D t := by
  have hmap := wishartSpectralMeasure_map_simplexPermute n D π
  have h := congrArg (fun μ : Measure (ProbabilitySimplex (D + 1)) =>
    μ (simplexPermute π '' t)) hmap
  have hπmeas : Measurable (simplexPermute π) := measurable_simplexPermute π
  have ht' : MeasurableSet (simplexPermute π '' t) :=
    (simplexPermuteMeasurableEquiv π).measurableEmbedding.measurableSet_image.2 ht
  have hpre : simplexPermute π ⁻¹' (simplexPermute π '' t) = t :=
    Set.preimage_image_eq _ (simplexPermuteMeasurableEquiv π).injective
  calc
    wishartSpectralMeasure n D (simplexPermute π '' t) =
        (Measure.map (simplexPermute π) (wishartSpectralMeasure n D))
          (simplexPermute π '' t) := by rw [hmap]
    _ = wishartSpectralMeasure n D (simplexPermute π ⁻¹' (simplexPermute π '' t)) :=
      Measure.map_apply hπmeas ht'
    _ = wishartSpectralMeasure n D t := by rw [hpre]

/-- On a permutation-invariant event, the full spectral mass is `d!` times its descending-chamber mass. -/
theorem wishartSpectralMeasure_apply_of_permutationInvariant {n D : ℕ}
    {s : Set (ProbabilitySimplex (D + 1))} (hs : MeasurableSet s)
    (hperm : IsPermutationInvariant s) :
    wishartSpectralMeasure n D s = ENNReal.ofReal (Nat.factorial (D + 1) : ℝ) *
      wishartSpectralMeasure n D (s ∩ DescendingSimplex D) := by
  have hnull : wishartSpectralMeasure n D (injectiveSimplex (D + 1))ᶜ = 0 := by
    rw [wishartSpectralMeasure]
    exact (withDensity_absolutelyContinuous _ _) (simplexReference_noninjective D)
  have hfull : wishartSpectralMeasure n D (s ∩ injectiveSimplex (D + 1)) =
      wishartSpectralMeasure n D s := measure_inter_conull hnull
  rw [← hfull, inter_injectiveSimplex_eq_iUnion hperm]
  have hmeas : ∀ π : Equiv.Perm (Fin (D + 1)),
      MeasurableSet (simplexPermute π '' (s ∩ DescendingSimplex D)) :=
    fun π => measurableSet_permutedDescending π hs
  rw [show (⋃ π : Equiv.Perm (Fin (D + 1)),
      simplexPermute π '' (s ∩ DescendingSimplex D)) =
      ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (D + 1)))),
        simplexPermute π '' (s ∩ DescendingSimplex D) from by simp]
  rw [measure_biUnion_finset (by
    simpa only [Finset.coe_univ] using permutedDescending_pairwise (s := s)) (fun π _ => hmeas π)]
  calc
    (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (D + 1)))),
        wishartSpectralMeasure n D (simplexPermute π '' (s ∩ DescendingSimplex D))) =
        ∑ _π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (D + 1)))),
          wishartSpectralMeasure n D (s ∩ DescendingSimplex D) := by
      apply Finset.sum_congr rfl
      intro π _
      exact wishartSpectralMeasure_permutedDescending π
        (hs.inter (measurableSet_descendingSimplex D))
    _ = ENNReal.ofReal (Nat.factorial (D + 1) : ℝ) *
        wishartSpectralMeasure n D (s ∩ DescendingSimplex D) := by
      simp [Fintype.card_perm, nsmul_eq_mul]

/-- The canonical Hermitian spectrum is decreasing, with the `Fin.cast` made explicit. -/
theorem antitone_densitySpectrum {d : ℕ} (ρ : DensityState d) : Antitone (densitySpectrum ρ).1 := by
  intro i j hij
  exact ρ.2.1.isHermitian.eigenvalues₀_antitone (by exact_mod_cast hij)

private def repeatedDensitySpectrum (d : ℕ) : Set (DensityState d) :=
  {ρ | ¬ Function.Injective (densitySpectrum ρ).1}

private theorem repeatedDensitySpectrum_eq {d : ℕ} :
    repeatedDensitySpectrum d = {ρ : DensityState d |
      MvPolynomial.aeval (WithLp.ofLp (hermitianCoordsOfMatrix ρ.1))
        (hermitianDiscriminant d) = 0} := by
  ext ρ
  change (¬ Function.Injective (spectrumOfHermitian ρ.2.1.isHermitian)) ↔
    MvPolynomial.aeval (WithLp.ofLp (hermitianCoordsOfMatrix ρ.1))
      (hermitianDiscriminant d) = 0
  have hmat : matrixOfHermitianCoords (hermitianCoordsOfMatrix ρ.1) = ρ.1 :=
    matrixOfHermitianCoords_hermitianCoordsOfMatrix ρ.1 ρ.2.1.isHermitian
  calc
    (¬ Function.Injective (spectrumOfHermitian ρ.2.1.isHermitian)) ↔
        Polynomial.discr ρ.1.charpoly = 0 :=
      (discr_charpoly_eq_zero_iff_not_injective ρ.2.1.isHermitian).symm
    _ ↔ Polynomial.discr (matrixOfHermitianCoords (hermitianCoordsOfMatrix ρ.1)).charpoly = 0 := by
      rw [hmat]
    _ ↔ Complex.ofReal (MvPolynomial.aeval (WithLp.ofLp (hermitianCoordsOfMatrix ρ.1))
        (hermitianDiscriminant d)) = 0 := by rw [aeval_hermitianDiscriminant]
    _ ↔ _ := Complex.ofReal_eq_zero

private theorem measurableSet_repeatedDensitySpectrum (d : ℕ) :
    MeasurableSet (repeatedDensitySpectrum d) := by
  rw [repeatedDensitySpectrum_eq]
  exact (((MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
    (measurable_hermitianCoordsOfMatrix.comp measurable_subtype_coe)) (measurableSet_singleton 0)

private theorem normalizeTracePositive_preimage_repeated {D : ℕ} :
    normalizeTracePositive ⁻¹' repeatedDensitySpectrum (D + 1) =
      {q : PositiveHermitian (D + 1) | ¬ Function.Injective (spectrumOfCoords q.1)} := by
  ext q
  have hspec : (fun i => spectrumOfHermitian (normalizeTracePositive q).2.1.isHermitian i) =
      (fun i => positiveTraceInv q * spectrumOfHermitian q.2.1 i) :=
    congrArg Subtype.val (densitySpectrum_normalizeTrace q)
  have hiff : Function.Injective (spectrumOfHermitian (normalizeTracePositive q).2.1.isHermitian) ↔
      Function.Injective (spectrumOfHermitian q.2.1) := by
    constructor
    · intro h i j hij
      apply h
      have hi := congrFun hspec i
      have hj := congrFun hspec j
      rw [hi, hj]
      exact congrArg (fun x => positiveTraceInv q * x) hij
    · intro h i j hij
      apply h
      have hi := congrFun hspec i
      have hj := congrFun hspec j
      apply mul_left_cancel₀ (positiveTraceInv_pos q).ne'
      rw [← hi, ← hj]
      exact hij
  change (¬ Function.Injective (spectrumOfHermitian (normalizeTracePositive q).2.1.isHermitian)) ↔ _
  exact not_congr hiff

private theorem normalizedGaussianGramMeasure_repeatedSpectrum_eq_zero {n D : ℕ}
    (hn : D + 1 ≤ n) : normalizedGaussianGramMeasure n D (repeatedDensitySpectrum (D + 1)) = 0 := by
  rw [← wishartMatrixMeasure_map_normalizeTrace hn,
    Measure.map_apply measurable_normalizeTracePositive (measurableSet_repeatedDensitySpectrum (D + 1)),
    normalizeTracePositive_preimage_repeated]
  exact wishartMatrixMeasure_repeatedSpectrum hn

/-- The canonical Gaussian spectrum is almost surely strictly descending. -/
theorem normalizedGaussianGram_spectrum_strictAnti_ae {n D : ℕ} (hn : D + 1 ≤ n) :
    ∀ᵐ ρ ∂normalizedGaussianGramMeasure n D, StrictAnti (densitySpectrum ρ).1 := by
  have hnot : ∀ᵐ ρ ∂normalizedGaussianGramMeasure n D, ρ ∉ repeatedDensitySpectrum (D + 1) :=
    compl_mem_ae_iff.2 (normalizedGaussianGramMeasure_repeatedSpectrum_eq_zero hn)
  filter_upwards [hnot] with ρ hρ
  exact (antitone_densitySpectrum ρ).strictAnti_of_injective (Classical.not_not.mp hρ)

private theorem normalizedGaussianGram_spectral_not_descending_null {n D : ℕ}
    (hn : D + 1 ≤ n) :
    Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) (DescendingSimplex D)ᶜ = 0 := by
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_densitySpectrum hn)
    (measurableSet_descendingSimplex D).compl]
  have hsub : densitySpectrum ⁻¹' (DescendingSimplex D)ᶜ ⊆ repeatedDensitySpectrum (D + 1) := by
    intro ρ hρ
    exact fun hinj => hρ ((antitone_densitySpectrum ρ).strictAnti_of_injective hinj)
  exact measure_mono_null hsub (normalizedGaussianGramMeasure_repeatedSpectrum_eq_zero hn)

/-- Restriction of the canonical spectral law to its almost-sure descending support. -/
theorem normalizedGaussianGram_spectral_apply_inter_descending {n D : ℕ}
    (hn : D + 1 ≤ n) (s : Set (ProbabilitySimplex (D + 1))) :
    Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) (s ∩ DescendingSimplex D) =
      Measure.map densitySpectrum (normalizedGaussianGramMeasure n D) s :=
  measure_inter_conull (normalizedGaussianGram_spectral_not_descending_null hn)

end

end Tensorization.WishartLaw
