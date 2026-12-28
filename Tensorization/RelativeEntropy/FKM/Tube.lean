module

public import Tensorization.RelativeEntropy.FKM.Typicality

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.FKM

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace
  _root_.Matrix ComplexOrder Matrix.Norms.L2Operator Topology
open Tensorization Tensorization.HaarGaussian Tensorization.WishartLaw

noncomputable section

set_option maxHeartbeats 1000000

/-- Squared Frobenius norm, kept separate from the operator-norm instance. -/
def frobSq {d : ℕ} (A : CMatrix d) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem frobSq_nonneg {d : ℕ} (A : CMatrix d) : 0 ≤ frobSq A := by
  unfold frobSq
  positivity

/-- Entrywise Cauchy--Schwarz for matrix-vector multiplication. -/
theorem frobSq_mulVec_le {d : ℕ} (A : CMatrix d) (x : Fin d → ℂ) :
    ∑ i, ‖∑ j, A i j * x j‖ ^ 2 ≤ frobSq A * ∑ j, ‖x j‖ ^ 2 := by
  have hinner (i : Fin d) : ‖∑ j, A i j * x j‖ ^ 2 ≤
      (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
    have htri : ‖∑ j, A i j * x j‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
      calc
        ‖∑ j, A i j * x j‖ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
        _ = ∑ j, ‖A i j‖ * ‖x j‖ := by simp only [norm_mul]
    have hsq : ‖∑ j, A i j * x j‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => ‖A i j‖) (fun j => ‖x j‖))
  calc
    (∑ i, ‖∑ j, A i j * x j‖ ^ 2) ≤
        ∑ i, (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact hinner i
    _ = frobSq A * ∑ j, ‖x j‖ ^ 2 := by
      change (∑ i, (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2) =
        (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2
      rw [Finset.sum_mul]

/-- The operator norm is bounded by the square root of `frobSq`. -/
theorem opNorm_le_sqrt_frobSq {d : ℕ} (A : CMatrix d) : ‖A‖ ≤ Real.sqrt (frobSq A) := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hs := frobSq_mulVec_le A (WithLp.ofLp x)
  have hnormsq : ‖((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A)) x‖ ^ 2 ≤ frobSq A * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hs
  calc
    ‖((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A)) x‖ ≤ Real.sqrt (frobSq A * ‖x‖ ^ 2) :=
      (Real.le_sqrt (norm_nonneg _)
        (mul_nonneg (frobSq_nonneg A) (sq_nonneg ‖x‖))).mpr hnormsq
    _ = Real.sqrt (frobSq A) * ‖x‖ := by
      rw [Real.sqrt_mul (frobSq_nonneg A), Real.sqrt_sq (norm_nonneg x)]

/-- Squared operator/Frobenius comparison used throughout Lemma 11. -/
theorem opNorm_sq_le_frobSq {d : ℕ} (A : CMatrix d) : ‖A‖ ^ 2 ≤ frobSq A := by
  have h := (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mpr (opNorm_le_sqrt_frobSq A)
  rwa [Real.sq_sqrt (frobSq_nonneg A)] at h

/-- Raw outer product `|u⟩⟨v|`. -/
def vectorOuter {n : ℕ} (u v : Fin n → ℂ) : CMatrix n := Matrix.vecMulVec u (star v)

@[simp] theorem vectorOuter_apply {n : ℕ} (u v : Fin n → ℂ) (i j : Fin n) :
    vectorOuter u v i j = u i * star (v j) := rfl

@[simp] theorem vectorOuter_self {n : ℕ} (u : Fin n → ℂ) : vectorOuter u u = vectorProjector u := rfl

/-- The complementary channel applied to a general rank-one operator. -/
def complementCross {n D : ℕ} (q : ChannelPoint n D) (u v : Fin n → ℂ) : CMatrix (D + 1) :=
  (randomDataOf q.1 q.2).complementChannel.apply (vectorOuter u v)

private theorem trace_smul_mul_vectorOuter {n : ℕ} (s t : ℝ) (U V : CMatrix n)
    (u v : Fin n → ℂ) :
    Matrix.trace ((s • U) * vectorOuter u v * (t • V)ᴴ) =
      (s * t : ℝ) • ((U *ᵥ u) ⬝ᵥ star (V *ᵥ v)) := by
  rw [Matrix.conjTranspose_smul]
  simp only [star_trivial, Matrix.mul_smul, vectorOuter, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.star_mulVec, Matrix.smul_mulVec, Matrix.trace_smul,
    Matrix.trace_vecMulVec, smul_dotProduct, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Entry formula for the complementary image of a rank-one operator. -/
theorem complementCross_apply {n D : ℕ} (q : ChannelPoint n D) (u v : Fin n → ℂ)
    (i j : Fin (D + 1)) :
    complementCross q u v i j =
      (Real.sqrt (q.1.1 i) * Real.sqrt (q.1.1 j) : ℝ) •
        (((q.2 i : CMatrix n) *ᵥ u) ⬝ᵥ star ((q.2 j : CMatrix n) *ᵥ v)) := by
  classical
  change (randomDataOf q.1 q.2).complementChannel.apply (vectorOuter u v) i j = _
  rw [RandomUnitaryData.complementChannel_apply_entry
    (d := randomDataOf q.1 q.2) (ρ := vectorOuter u v) (i := i) (j := j),
    trace_smul_mul_vectorOuter]
  rfl

/-- A uniform overlap bound gives the corresponding Frobenius bound. -/
theorem complementCross_sq_le {n D : ℕ} (q : ChannelPoint n D) (u v : Fin n → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i j, ‖((q.2 i : CMatrix n) *ᵥ u) ⬝ᵥ
      star ((q.2 j : CMatrix n) *ᵥ v)‖ ≤ B) :
    frobSq (complementCross q u v) ≤ B ^ 2 := by
  have hentry (i j : Fin (D + 1)) : ‖complementCross q u v i j‖ ^ 2 ≤
      (q.1.1 i * q.1.1 j) * B ^ 2 := by
    have hsqrt_i : 0 ≤ Real.sqrt (q.1.1 i) := Real.sqrt_nonneg _
    have hsqrt_j : 0 ≤ Real.sqrt (q.1.1 j) := Real.sqrt_nonneg _
    have hnorm : ‖complementCross q u v i j‖ ≤
        (Real.sqrt (q.1.1 i) * Real.sqrt (q.1.1 j)) * B := by
      rw [complementCross_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hsqrt_i hsqrt_j)]
      exact mul_le_mul_of_nonneg_left (hbound i j) (mul_nonneg hsqrt_i hsqrt_j)
    calc
      ‖complementCross q u v i j‖ ^ 2 ≤
          ((Real.sqrt (q.1.1 i) * Real.sqrt (q.1.1 j)) * B) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
      _ = (q.1.1 i * q.1.1 j) * B ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (q.1.2.1 i), Real.sq_sqrt (q.1.2.1 j)]
  calc
    frobSq (complementCross q u v) ≤ ∑ i, ∑ j, (q.1.1 i * q.1.1 j) * B ^ 2 := by
      unfold frobSq
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hentry i j
    _ = B ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [q.1.2.2]
      ring

/-- The operator norm of a rank-one complementary image is at most the uniform
weighted-overlap bound. -/
theorem complementCross_opNorm_le {n D : ℕ} (q : ChannelPoint n D) (u v : Fin n → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i j, ‖((q.2 i : CMatrix n) *ᵥ u) ⬝ᵥ
      star ((q.2 j : CMatrix n) *ᵥ v)‖ ≤ B) :
    ‖complementCross q u v‖ ≤ B := by
  have hs := (opNorm_le_sqrt_frobSq (complementCross q u v)).trans
    (Real.sqrt_le_sqrt (complementCross_sq_le q u v hB hbound))
  rwa [Real.sqrt_sq hB] at hs

/-- Cauchy--Schwarz and unitary invariance give the uniform complementary
cross-norm bound by the product of the two vector norms. -/
theorem complementCross_opNorm_le_mul_norm {n D : ℕ} (q : ChannelPoint n D)
    (u v : CVector n) :
    ‖complementCross q (WithLp.ofLp u) (WithLp.ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
  apply complementCross_opNorm_le q _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i j
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (unitaryAction (q.2 j) v) (unitaryAction (q.2 i) u)
  rw [unitaryAction_norm, unitaryAction_norm] at h
  simpa only [unitaryAction_apply, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_toLp, mul_comm] using h

/-- Degenerate-overlap nullity by the limiting `t ↑ 1` argument used in
the modified FKM estimate. -/
theorem overlap_eq_one_null_of_limit {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    complexSphereMeasure N {θ | ‖overlap ψ θ‖ = 1} = 0 := by
  let S : ℕ → Set (CSphere N) := fun k =>
    {θ | 1 - 1 / ((k : ℝ) + 1) < ‖overlap ψ θ‖}
  have hanti : Antitone S := by
    intro k l hkl θ hθ
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkl' : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    have hrec : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le hkpos hkl'
    change 1 - 1 / ((k : ℝ) + 1) < ‖overlap ψ θ‖
    change 1 - 1 / ((l : ℝ) + 1) < ‖overlap ψ θ‖ at hθ
    have ht : 1 - 1 / ((k : ℝ) + 1) ≤ 1 - 1 / ((l : ℝ) + 1) := by
      simpa only [sub_eq_add_neg, add_comm] using add_le_add_left (neg_le_neg hrec) 1
    exact lt_of_le_of_lt ht hθ
  have hset : {θ : CSphere N | ‖overlap ψ θ‖ = 1} = ⋂ k, S k := by
    ext θ
    constructor
    · intro hθ
      change ‖overlap ψ θ‖ = 1 at hθ
      apply Set.mem_iInter.mpr
      intro k
      change 1 - 1 / ((k : ℝ) + 1) < ‖overlap ψ θ‖
      have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      rw [hθ]
      linarith
    · intro hθ
      by_contra hne
      have hlt : ‖overlap ψ θ‖ < 1 := lt_of_le_of_ne (norm_overlap_le_one ψ θ) hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hk' : ‖overlap ψ θ‖ < 1 - 1 / ((k : ℝ) + 1) := by linarith
      have hmem := Set.mem_iInter.mp hθ k
      change 1 - 1 / ((k : ℝ) + 1) < ‖overlap ψ θ‖ at hmem
      exact (lt_irrefl _ (hk'.trans hmem))
  have htail (k : ℕ) : complexSphereMeasure N (S k) =
      ENNReal.ofReal ((1 - (1 - 1 / ((k : ℝ) + 1)) ^ 2) ^ (N - 1)) := by
    apply complexSphereMeasure_overlap_tail (by omega) ψ
    · have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hrec : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        simp
      linarith
    · have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hrec : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrec
  have hbase : Tendsto (fun k : ℕ => 1 - (1 - 1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    have hs := ht.pow 2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs
  have hreal : Tendsto (fun k : ℕ => (1 - (1 - 1 / ((k : ℝ) + 1)) ^ 2) ^ (N - 1))
      atTop (𝓝 0) := by
    have hp := hbase.pow (N - 1)
    simpa [Nat.ne_of_gt (by omega : 0 < N - 1)] using hp
  have henn : Tendsto (fun k : ℕ => complexSphereMeasure N (S k)) atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp hreal
    apply hc.congr'
    filter_upwards [] with k
    exact (htail k).symm
  rw [hset]
  exact tendsto_nhds_unique
    (tendsto_measure_iInter_atTop
      (fun k => (measurableSet_lt measurable_const (measurable_overlap ψ).norm).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩) henn

/-- Total normalized orthogonal remainder, with a measurable degenerate fallback. -/
def normalizedRemainder {N : ℕ} (ψ θ : CSphere N) : CVector N :=
  {χ : CSphere N | ‖overlap ψ χ‖ < 1}.indicator
    (fun χ => ((Real.sqrt (1 - ‖overlap ψ χ‖ ^ 2) : ℝ) : ℂ)⁻¹ •
      orthogonalComponent ψ χ) θ

theorem measurable_normalizedRemainder {N : ℕ} (ψ : CSphere N) :
    Measurable (normalizedRemainder ψ) := by
  apply Measurable.indicator _ (measurableSet_nondegenerateSphere ψ)
  have hs : Measurable (fun θ : CSphere N =>
      ((Real.sqrt (1 - ‖overlap ψ θ‖ ^ 2) : ℝ) : ℂ)⁻¹) := by
    apply Measurable.inv
    apply Measurable.complex_ofReal
    apply Real.continuous_sqrt.measurable.comp
    exact measurable_const.sub ((measurable_overlap ψ).norm.pow_const 2)
  exact hs.smul (continuous_subtype_val.measurable.comp (measurable_orthogonalComponent ψ))

theorem normalizedRemainder_on_nondegenerate {N : ℕ} {ψ : CSphere N}
    (θ : NondegenerateSphere ψ) :
    normalizedRemainder ψ θ.1 =
      (((orthogonalRemainder θ : Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
        (ℂ ∙ (ψ : CVector N))ᗮ) : CVector N) := by
  rw [normalizedRemainder, Set.indicator_of_mem θ.2, orthogonalRemainder_ambient_coe,
    orthogonalComponent_coe]

/-- Independence of overlap and normalized remainder on the full complex sphere,
transported from `NondegenerateSphere`. -/
theorem indepFun_overlap_normalizedRemainder {N : ℕ} (hN : 1 < N) (ψ : CSphere N) :
    IndepFun (overlap ψ) (normalizedRemainder ψ) (complexSphereMeasure N) := by
  have hInd := (indepFun_overlap_orthogonalRemainder hN ψ).comp measurable_id
    (show Measurable (fun χ : Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1 =>
      ((χ : (ℂ ∙ (ψ : CVector N))ᗮ) : CVector N)) from by fun_prop)
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht
  have hs' : MeasurableSet ((overlap ψ) ⁻¹' s) := (measurable_overlap ψ) hs
  have ht' : MeasurableSet ((normalizedRemainder ψ) ⁻¹' t) :=
    (measurable_normalizedRemainder ψ) ht
  rw [← nondegenerateSphereMeasure_map_subtype_coe hN ψ]
  rw [Measure.map_apply measurable_subtype_coe (hs'.inter ht'),
    Measure.map_apply measurable_subtype_coe hs', Measure.map_apply measurable_subtype_coe ht']
  have hoverlap : (fun θ : NondegenerateSphere ψ => overlap ψ θ.1) = overlap ψ ∘
      (Subtype.val : NondegenerateSphere ψ → CSphere N) := rfl
  have hrem : normalizedRemainder ψ ∘ (Subtype.val : NondegenerateSphere ψ → CSphere N) =
      fun θ : NondegenerateSphere ψ =>
        (((orthogonalRemainder θ : Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
          (ℂ ∙ (ψ : CVector N))ᗮ) : CVector N) := by
    funext θ
    exact normalizedRemainder_on_nondegenerate θ
  simp only [Set.preimage_preimage]
  convert indepFun_iff_measure_inter_preimage_eq_mul.mp hInd s t hs ht using 1 <;>
    simp only [Set.preimage_inter, Set.preimage_preimage, Function.comp_def, id_eq] <;>
    simp_rw [normalizedRemainder_on_nondegenerate]

/-- Exact orthogonal decomposition of a nondegenerate sphere point. -/
theorem sphere_decomposition {N : ℕ} {ψ : CSphere N} (θ : NondegenerateSphere ψ) :
    (θ.1 : CVector N) = overlap ψ θ.1 • (ψ : CVector N) +
      (Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ) • normalizedRemainder ψ θ.1 := by
  rw [normalizedRemainder_on_nondegenerate, orthogonalRemainder_ambient_coe]
  have hs : 0 < Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) := by
    apply Real.sqrt_pos.2
    apply sub_pos.2
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 θ.2
  rw [smul_smul]
  have hc : ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ)) *
      ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ))⁻¹ = 1 := by
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
  rw [hc, one_smul]
  abel

/-- The Euclidean remainder estimate `‖θ-φ‖₂ ≤ √2 |x|`. -/
theorem overlap_remainder_distance_le {N : ℕ} {ψ : CSphere N}
    (θ : NondegenerateSphere ψ) :
    ‖(θ.1 : CVector N) - normalizedRemainder ψ θ.1‖ ≤
      Real.sqrt 2 * ‖overlap ψ θ.1‖ := by
  let x := overlap ψ θ.1
  let s := Real.sqrt (1 - ‖x‖ ^ 2)
  have hx1 : ‖x‖ ≤ 1 := norm_overlap_le_one ψ θ.1
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    nlinarith [sq_nonneg ‖x‖]
  have hsge : 1 - ‖x‖ ≤ s := by
    have hsquare : (1 - ‖x‖) ^ 2 ≤ 1 - ‖x‖ ^ 2 := by nlinarith
    have hs := Real.sqrt_le_sqrt hsquare
    rw [Real.sqrt_sq (sub_nonneg.mpr hx1)] at hs
    exact hs
  have hψ : ‖(ψ : CVector N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ψ.property
  have hφ : ‖normalizedRemainder ψ θ.1‖ = 1 := by
    rw [normalizedRemainder_on_nondegenerate]
    change ‖((orthogonalRemainder θ : Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
      (ℂ ∙ (ψ : CVector N))ᗮ)‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using (orthogonalRemainder θ).property
  have hdecomp := sphere_decomposition θ
  change (θ.1 : CVector N) = x • (ψ : CVector N) + (s : ℂ) • normalizedRemainder ψ θ.1 at hdecomp
  have hinner : ⟪x • (ψ : CVector N), (s - 1) • normalizedRemainder ψ θ.1⟫_ℂ = 0 := by
    rw [normalizedRemainder_on_nondegenerate, inner_smul_left,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, orthogonalRemainder_inner]
    simp
  have hdecomp' : (θ.1 : CVector N) - normalizedRemainder ψ θ.1 =
      x • (ψ : CVector N) + (s - 1) • normalizedRemainder ψ θ.1 := by
    rw [hdecomp]
    simp only [sub_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), map_sub, map_one, one_smul]
    change x • (ψ : CVector N) + (algebraMap ℝ ℂ s) • normalizedRemainder ψ θ.1 -
      normalizedRemainder ψ θ.1 = _
    simp only [add_sub_assoc]
  have hsquare : ‖(θ.1 : CVector N) - normalizedRemainder ψ θ.1‖ ^ 2 ≤
      (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [hdecomp', norm_add_sq (𝕜 := ℂ) _ _, hinner, map_zero, mul_zero, add_zero, norm_smul, norm_smul,
      hψ, hφ, mul_one, mul_one, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsabs : ‖s - 1‖ = 1 - s := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : s - 1 ≤ 0)]
      ring
    rw [hsabs]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hx0)).mp hsquare

/-- The same remainder estimate on the full sphere.  On the degenerate set the
measurable fallback is zero and the estimate is immediate. -/
theorem overlap_remainder_distance_le_full {N : ℕ} (ψ θ : CSphere N) :
    ‖(θ : CVector N) - normalizedRemainder ψ θ‖ ≤
      Real.sqrt 2 * ‖overlap ψ θ‖ := by
  by_cases hθ : ‖overlap ψ θ‖ < 1
  · exact overlap_remainder_distance_le (ψ := ψ) ⟨θ, hθ⟩
  · have heq : ‖overlap ψ θ‖ = 1 := le_antisymm (norm_overlap_le_one ψ θ) (le_of_not_gt hθ)
    have hzero : normalizedRemainder ψ θ = 0 := by
      rw [normalizedRemainder, Set.indicator_of_notMem]
      exact hθ
    rw [hzero, sub_zero, heq, mul_one]
    have hnorm : ‖(θ : CVector N)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
    rw [hnorm]
    exact Real.one_le_sqrt.mpr (by norm_num)

/-- The normalized remainder has norm at most one on the full sphere. -/
theorem normalizedRemainder_norm_le_one {N : ℕ} (ψ θ : CSphere N) :
    ‖normalizedRemainder ψ θ‖ ≤ 1 := by
  by_cases hθ : ‖overlap ψ θ‖ < 1
  · rw [normalizedRemainder_on_nondegenerate (ψ := ψ) ⟨θ, hθ⟩]
    have hnorm : ‖((orthogonalRemainder (ψ := ψ) ⟨θ, hθ⟩ :
        Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
        (ℂ ∙ (ψ : CVector N))ᗮ)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using
        (orthogonalRemainder (ψ := ψ) ⟨θ, hθ⟩).property
    rw [show ‖(((orthogonalRemainder (ψ := ψ) ⟨θ, hθ⟩ :
        Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
        (ℂ ∙ (ψ : CVector N))ᗮ) : CVector N)‖ =
        ‖((orthogonalRemainder (ψ := ψ) ⟨θ, hθ⟩ :
        Metric.sphere (0 : (ℂ ∙ (ψ : CVector N))ᗮ) 1) :
        (ℂ ∙ (ψ : CVector N))ᗮ)‖ from rfl, hnorm]
  · have hzero : normalizedRemainder ψ θ = 0 := by
      rw [normalizedRemainder, Set.indicator_of_notMem]
      exact hθ
    simp [hzero]

/-- Repaired remainder tail: the Euclidean estimate costs exactly the factor
`1/2` inside the spherical power. -/
theorem measure_remainder_distance_tail {N : ℕ} (hN : 0 < N) (ψ : CSphere N)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    complexSphereMeasure N {θ | a < ‖(θ : CVector N) - normalizedRemainder ψ θ‖} ≤
      ENNReal.ofReal ((1 - a ^ 2 / 2) ^ (N - 1)) := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have ha'0 : 0 ≤ a / Real.sqrt 2 := div_nonneg ha0 hsqrt.le
  have ha'1 : a / Real.sqrt 2 < 1 := by
    have hle : a / Real.sqrt 2 ≤ a := by
      rw [div_le_iff₀ hsqrt]
      nlinarith
    exact hle.trans_lt ha1
  have hsub : {θ : CSphere N | a < ‖(θ : CVector N) - normalizedRemainder ψ θ‖} ⊆
      {θ | a / Real.sqrt 2 < ‖overlap ψ θ‖} := by
    intro θ hθ
    change a < ‖(θ : CVector N) - normalizedRemainder ψ θ‖ at hθ
    have hd : a < Real.sqrt 2 * ‖overlap ψ θ‖ :=
      hθ.trans_le (overlap_remainder_distance_le_full ψ θ)
    change a / Real.sqrt 2 < ‖overlap ψ θ‖
    exact (div_lt_iff₀ hsqrt).mpr (by simpa only [mul_comm] using hd)
  calc
    complexSphereMeasure N {θ | a < ‖(θ : CVector N) - normalizedRemainder ψ θ‖} ≤
        complexSphereMeasure N {θ | a / Real.sqrt 2 < ‖overlap ψ θ‖} := measure_mono hsub
    _ = ENNReal.ofReal ((1 - (a / Real.sqrt 2) ^ 2) ^ (N - 1)) :=
      complexSphereMeasure_overlap_tail hN ψ ha'0 ha'1
    _ = ENNReal.ofReal ((1 - a ^ 2 / 2) ^ (N - 1)) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The scalar phase-size estimate used to avoid any spurious factor of two in
(5.47). -/
theorem overlap_sqrt_one_sub_sq_le_half {N : ℕ} (ψ θ : CSphere N) :
    ‖overlap ψ θ‖ * Real.sqrt (1 - ‖overlap ψ θ‖ ^ 2) ≤ 1 / 2 := by
  have hx1 := norm_overlap_le_one ψ θ
  have hx0 := norm_nonneg (overlap ψ θ)
  have hs := Real.sqrt_nonneg (1 - ‖overlap ψ θ‖ ^ 2)
  have hsquare : ‖overlap ψ θ‖ ^ 2 * (1 - ‖overlap ψ θ‖ ^ 2) ≤ (1 / 2) ^ 2 := by
    nlinarith [sq_nonneg (‖overlap ψ θ‖ ^ 2 - 1 / 2)]
  have hprod : (‖overlap ψ θ‖ * Real.sqrt (1 - ‖overlap ψ θ‖ ^ 2)) ^ 2 =
      ‖overlap ψ θ‖ ^ 2 * (1 - ‖overlap ψ θ‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg ‖overlap ψ θ‖] : 0 ≤ 1 - ‖overlap ψ θ‖ ^ 2)]
  have hsq : (‖overlap ψ θ‖ * Real.sqrt (1 - ‖overlap ψ θ‖ ^ 2)) ^ 2 ≤ (1 / 2) ^ 2 := by
    rwa [hprod]
  exact (sq_le_sq₀ (mul_nonneg hx0 hs) (by norm_num)).mp hsq

/-- Pure complementary outputs are the self cross term. -/
theorem complementCross_self_eq_output {n D : ℕ} (q : ChannelPoint n D) (χ : CSphere n) :
    (randomComplementOutputFixedInput χ q).1 =
      complementCross q (WithLp.ofLp (χ : CVector n)) (WithLp.ofLp (χ : CVector n)) := by
  change ((weightedGram (q.1, fun i => unitarySphereAction (q.2 i) χ)).1)ᵀ = _
  exact (randomComplementOutput_apply q.1 q.2 χ).symm

private theorem vectorOuter_decomposition {N : ℕ} {ψ : CSphere N}
    (θ : NondegenerateSphere ψ) :
    vectorOuter (WithLp.ofLp (θ.1 : CVector N)) (WithLp.ofLp (θ.1 : CVector N)) =
      (overlap ψ θ.1 * (starRingEnd ℂ) (overlap ψ θ.1)) • vectorOuter ψ ψ +
      ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ) ^ 2) •
        vectorOuter (normalizedRemainder ψ θ.1) (normalizedRemainder ψ θ.1) +
      (overlap ψ θ.1 * (Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ)) •
        vectorOuter ψ (normalizedRemainder ψ θ.1) +
      ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ) *
        (starRingEnd ℂ) (overlap ψ θ.1)) •
        vectorOuter (normalizedRemainder ψ θ.1) ψ := by
  rw [sphere_decomposition θ]
  ext i j
  simp only [vectorOuter, Pi.star_apply, RCLike.star_def, Matrix.smul_apply,
    star_add, star_smul, Matrix.vecMulVec_apply, Matrix.add_apply, PiLp.add_apply, PiLp.smul_apply,
    Complex.conj_ofReal]
  ring_nf

/-- The exact expansion (5.45), after applying the complementary channel. -/
theorem complementCross_decomposition {n D : ℕ} (q : ChannelPoint n D)
    {ψ : CSphere n} (θ : NondegenerateSphere ψ) :
    complementCross q (WithLp.ofLp (θ.1 : CVector n)) (WithLp.ofLp (θ.1 : CVector n)) =
      (‖overlap ψ θ.1‖ ^ 2 : ℂ) • complementCross q ψ ψ +
      (1 - ‖overlap ψ θ.1‖ ^ 2 : ℂ) •
        complementCross q (normalizedRemainder ψ θ.1) (normalizedRemainder ψ θ.1) +
      (overlap ψ θ.1 * (Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ)) •
        complementCross q ψ (normalizedRemainder ψ θ.1) +
      ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ) *
        (starRingEnd ℂ) (overlap ψ θ.1)) •
        complementCross q (normalizedRemainder ψ θ.1) ψ := by
  change (randomDataOf q.1 q.2).complementChannel.apply
    (vectorOuter (WithLp.ofLp (θ.1 : CVector n)) (WithLp.ofLp (θ.1 : CVector n))) = _
  rw [vectorOuter_decomposition]
  simp only [QuantumChannel.map_add, QuantumChannel.map_smul, complementCross]
  have hx1 := norm_overlap_le_one ψ θ.1
  have hx0 := norm_nonneg (overlap ψ θ.1)
  have hx2 := (sq_le_sq₀ hx0 zero_le_one).mpr hx1
  have hs : ((Real.sqrt (1 - ‖overlap ψ θ.1‖ ^ 2) : ℂ) ^ 2) =
      (1 - ‖overlap ψ θ.1‖ ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [sq_nonneg ‖overlap ψ θ‖] :
      0 ≤ 1 - ‖overlap ψ θ.1‖ ^ 2)]
    norm_cast
  rw [hs, Complex.mul_conj, ← Complex.sq_norm]
  norm_cast

/-- Kraus application preserves adjoints. -/
theorem complementCross_conjTranspose {n D : ℕ} (q : ChannelPoint n D) (u v : Fin n → ℂ) :
    complementCross q v u = (complementCross q u v)ᴴ := by
  ext i j
  rw [complementCross_apply, Matrix.conjTranspose_apply, complementCross_apply]
  rw [Matrix.dotProduct_star]
  simp only [star_smul, mul_comm]
  rfl

/-- Changing a unit vector in both arguments of a self cross term costs at
most twice the Euclidean distance. -/
theorem complementCross_self_sub_self_norm_le {n D : ℕ} (q : ChannelPoint n D)
    {u v : CVector n} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖complementCross q (WithLp.ofLp u) (WithLp.ofLp u) -
      complementCross q (WithLp.ofLp v) (WithLp.ofLp v)‖ ≤ 2 * ‖u - v‖ := by
  have hdecomp : complementCross q (WithLp.ofLp u) (WithLp.ofLp u) -
      complementCross q (WithLp.ofLp v) (WithLp.ofLp v) =
      complementCross q (WithLp.ofLp u) (WithLp.ofLp (u - v)) +
        complementCross q (WithLp.ofLp (u - v)) (WithLp.ofLp v) := by
    change (randomDataOf q.1 q.2).complementChannel.apply (vectorOuter (WithLp.ofLp u) (WithLp.ofLp u)) -
      (randomDataOf q.1 q.2).complementChannel.apply (vectorOuter (WithLp.ofLp v) (WithLp.ofLp v)) =
      (randomDataOf q.1 q.2).complementChannel.apply (vectorOuter (WithLp.ofLp u) (WithLp.ofLp (u - v))) +
        (randomDataOf q.1 q.2).complementChannel.apply (vectorOuter (WithLp.ofLp (u - v)) (WithLp.ofLp v))
    rw [← QuantumChannel.map_sub (randomDataOf q.1 q.2).complementChannel,
      ← QuantumChannel.map_add (randomDataOf q.1 q.2).complementChannel]
    congr 1
    ext i j
    simp only [vectorOuter, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply, star_sub]
    ring
  rw [hdecomp]
  calc
    _ ≤ ‖complementCross q (WithLp.ofLp u) (WithLp.ofLp (u - v))‖ +
        ‖complementCross q (WithLp.ofLp (u - v)) (WithLp.ofLp v)‖ := norm_add_le _ _
    _ ≤ ‖u‖ * ‖u - v‖ + ‖u - v‖ * ‖v‖ :=
      add_le_add (complementCross_opNorm_le_mul_norm q u (u - v))
        (complementCross_opNorm_le_mul_norm q (u - v) v)
    _ ≤ 1 * ‖u - v‖ + ‖u - v‖ * 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    _ = 2 * ‖u - v‖ := by ring

/-- Changing the second argument of a cross term by `v` adds an error bounded
by the first vector norm times `‖v‖`. -/
theorem complementCross_add_second_norm_le {n D : ℕ} (q : ChannelPoint n D)
    (u v w : CVector n) :
    ‖complementCross q (WithLp.ofLp u) (WithLp.ofLp (v + w))‖ ≤
      ‖complementCross q (WithLp.ofLp u) (WithLp.ofLp v)‖ + ‖u‖ * ‖w‖ := by
  have hdecomp : complementCross q (WithLp.ofLp u) (WithLp.ofLp (v + w)) =
      complementCross q (WithLp.ofLp u) (WithLp.ofLp v) +
        complementCross q (WithLp.ofLp u) (WithLp.ofLp w) := by
    simp only [complementCross, WithLp.ofLp_add, vectorOuter, star_add,
      Matrix.vecMulVec_add, QuantumChannel.map_add]
    rfl
  rw [hdecomp]
  exact (norm_add_le _ _).trans
    (add_le_add_right (complementCross_opNorm_le_mul_norm q u w) _)

/-- Each raw Kraus-pair entry is an overlap after a fixed unitary change of
the random input. -/
theorem complementCross_entry_norm_eq_overlap {n D : ℕ} (q : ChannelPoint n D)
    (ψ θ : CSphere n) (i j : Fin (D + 1)) :
    ‖((q.2 i : CMatrix n) *ᵥ (WithLp.ofLp (ψ : CVector n))) ⬝ᵥ
      star ((q.2 j : CMatrix n) *ᵥ (WithLp.ofLp (θ : CVector n)))‖ =
      ‖overlap ψ (unitarySphereAction (star (q.2 i) * q.2 j) θ)‖ := by
  have hraw : ((q.2 i : CMatrix n) *ᵥ (WithLp.ofLp (ψ : CVector n))) ⬝ᵥ
      star ((q.2 j : CMatrix n) *ᵥ (WithLp.ofLp (θ : CVector n))) =
      ⟪unitaryAction (q.2 j) (θ : CVector n), unitaryAction (q.2 i) (ψ : CVector n)⟫_ℂ := by
    simp only [unitaryAction_apply, EuclideanSpace.inner_eq_star_dotProduct]
  rw [hraw, norm_inner_symm]
  have hinner := unitaryAction_inner (star (q.2 i))
    (unitaryAction (q.2 i) (ψ : CVector n)) (unitaryAction (q.2 j) (θ : CVector n))
  have hleft : unitaryAction (star (q.2 i)) (unitaryAction (q.2 i) (ψ : CVector n)) =
      (ψ : CVector n) := by
    rw [unitaryAction_apply, unitaryAction_apply, Matrix.mulVec_mulVec,
      Unitary.coe_star, Unitary.coe_star_mul_self, Matrix.one_mulVec, WithLp.toLp_ofLp]
  rw [← hinner, hleft]
  simp only [overlap, unitarySphereAction_mul, unitarySphereAction_apply]

/-- The fixed-channel cross-tail estimate (5.41), expressed with the operator
norm and the exact spherical overlap tail. -/
theorem measure_complementCross_tail {n D : ℕ} (hn : 0 < n)
    (q : ChannelPoint n D) (ψ : CSphere n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    complexSphereMeasure n {θ | a < ‖complementCross q ψ θ‖} ≤
      (D + 1 : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((1 - a ^ 2) ^ (n - 1)) := by
  let E : (Fin (D + 1) × Fin (D + 1)) → Set (CSphere n) := fun p =>
    {θ | a < ‖((q.2 p.1 : CMatrix n) *ᵥ (WithLp.ofLp (ψ : CVector n))) ⬝ᵥ
      star ((q.2 p.2 : CMatrix n) *ᵥ (WithLp.ofLp (θ : CVector n)))‖}
  have hsub : {θ : CSphere n | a < ‖complementCross q ψ θ‖} ⊆ ⋃ p, E p := by
    intro θ hθ
    change a < ‖complementCross q ψ θ‖ at hθ
    by_cases hex : ∃ i j, a < ‖((q.2 i : CMatrix n) *ᵥ (WithLp.ofLp (ψ : CVector n))) ⬝ᵥ
        star ((q.2 j : CMatrix n) *ᵥ (WithLp.ofLp (θ : CVector n)))‖
    · obtain ⟨i, j, hij⟩ := hex
      exact Set.mem_iUnion.mpr ⟨(i, j), hij⟩
    · push Not at hex
      exact (not_lt_of_ge (complementCross_opNorm_le q ψ θ ha0 hex) hθ).elim
  have hentry (p : Fin (D + 1) × Fin (D + 1)) : complexSphereMeasure n (E p) =
      ENNReal.ofReal ((1 - a ^ 2) ^ (n - 1)) := by
    let W : MatrixUnitary n := star (q.2 p.1) * q.2 p.2
    have hset : E p = (unitarySphereAction W) ⁻¹' {θ | a < ‖overlap ψ θ‖} := by
      ext θ
      exact iff_of_eq (congrArg (a < ·) (complementCross_entry_norm_eq_overlap q ψ θ p.1 p.2))
    have hmeas : MeasurableSet {θ : CSphere n | a < ‖overlap ψ θ‖} :=
      measurableSet_lt measurable_const (measurable_overlap ψ).norm
    calc
      complexSphereMeasure n (E p) =
          complexSphereMeasure n ((unitarySphereAction W) ⁻¹' {θ | a < ‖overlap ψ θ‖}) := by rw [hset]
      _ = complexSphereMeasure n {θ | a < ‖overlap ψ θ‖} :=
        (measurePreserving_unitarySphereAction_fixed W).measure_preimage hmeas.nullMeasurableSet
      _ = ENNReal.ofReal ((1 - a ^ 2) ^ (n - 1)) :=
        complexSphereMeasure_overlap_tail hn ψ ha0 ha1
  calc
    complexSphereMeasure n {θ | a < ‖complementCross q ψ θ‖} ≤
        complexSphereMeasure n (⋃ p, E p) := measure_mono hsub
    _ ≤ ∑' p, complexSphereMeasure n (E p) := measure_iUnion_le _
    _ = ∑ p, complexSphereMeasure n (E p) := tsum_fintype _
    _ = ∑ _p : Fin (D + 1) × Fin (D + 1), ENNReal.ofReal ((1 - a ^ 2) ^ (n - 1)) := by
      apply Finset.sum_congr rfl
      intro p _
      exact hentry p
    _ = (D + 1 : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((1 - a ^ 2) ^ (n - 1)) := by
      simp [pow_two, mul_assoc]

/-- `A₁`: overlap above `γ`. -/
def tubeA1 (γ : ℝ) {N : ℕ} (ψ : CSphere N) : Set (CSphere N) :=
  {θ | γ ≤ ‖overlap ψ θ‖ ^ 2}

/-- `A₂`: complementary output of the normalized remainder near maximally mixed. -/
def tubeA2 (b : ℝ) {n D : ℕ} (q : ChannelPoint n D) (ψ : CSphere n) : Set (CSphere n) :=
  {θ | ‖complementCross q (normalizedRemainder ψ θ) (normalizedRemainder ψ θ) -
    maximallyMixed (D + 1)‖ ≤
      2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n) +
        b * Real.sqrt ((D + 1) * Real.log n / n)}

/-- `A₃`: cross output bounded by twice the logarithmic scale. -/
def tubeA3 {n D : ℕ} (q : ChannelPoint n D) (ψ : CSphere n) : Set (CSphere n) :=
  {θ | ‖complementCross q ψ (normalizedRemainder ψ θ)‖ ≤
    2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n)}

theorem measurableSet_tubeA1 {N : ℕ} (γ : ℝ) (ψ : CSphere N) :
    MeasurableSet (tubeA1 γ ψ) :=
  measurableSet_le measurable_const ((measurable_overlap ψ).norm.pow_const 2)

theorem measurableSet_tubeA2 {n D : ℕ} (b : ℝ) (q : ChannelPoint n D) (ψ : CSphere n) :
    MeasurableSet (tubeA2 b q ψ) := by
  have hv : Continuous (fun v : CVector n => WithLp.ofLp v) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)
  have hcross : Continuous (fun v : CVector n => complementCross q (WithLp.ofLp v) (WithLp.ofLp v)) :=
    (randomDataOf q.1 q.2).complementChannel.continuous_apply.comp
      (hv.matrix_vecMulVec (continuous_star.comp hv))
  exact measurableSet_le
    (((hcross.measurable.comp (measurable_normalizedRemainder ψ)).sub continuous_const.measurable).norm)
    continuous_const.measurable

theorem measurableSet_tubeA3 {n D : ℕ} (q : ChannelPoint n D) (ψ : CSphere n) :
    MeasurableSet (tubeA3 q ψ) := by
  have hv : Continuous (fun v : CVector n => WithLp.ofLp v) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)
  have hcross : Continuous (fun v : CVector n => complementCross q ψ (WithLp.ofLp v)) :=
    (randomDataOf q.1 q.2).complementChannel.continuous_apply.comp
      (continuous_const.matrix_vecMulVec (continuous_star.comp hv))
  exact measurableSet_le
    ((hcross.measurable.comp (measurable_normalizedRemainder ψ)).norm) continuous_const.measurable

/-- Typicality bounds the strict bad-input event by one half. -/
theorem measure_badInputs_le_half_of_typical {n D : ℕ} (hn : 0 < n) {b : ℝ}
    {q : ChannelPoint n D} (hq : q ∈ Typical b) :
    complexSphereMeasure n (BadInputs b q) ≤ (1 : ℝ≥0∞) / 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG : MeasurableSet (GoodInputs b q) := measurableSet_goodInputs hn b q
  rw [BadInputs, prob_compl_eq_one_sub hG, tsub_le_iff_right]
  calc
    (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
    _ ≤ 1 / 2 + complexSphereMeasure n (GoodInputs b q) := add_le_add le_rfl hq

/-- `A₁` is independent of the joint remainder events `(A₂,A₃)`. -/
theorem measure_tubeA1_inter_tubeA2A3 {n D : ℕ} (hn : 1 < n) (γ : ℝ)
    (q : ChannelPoint n D) (ψ : CSphere n) :
    complexSphereMeasure n (tubeA1 γ ψ ∩ (tubeA2 b q ψ ∩ tubeA3 q ψ)) =
      complexSphereMeasure n (tubeA1 γ ψ) *
        complexSphereMeasure n (tubeA2 b q ψ ∩ tubeA3 q ψ) := by
  have hv : Continuous (fun v : CVector n => WithLp.ofLp v) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)
  have hcross (u : Fin n → ℂ) : Continuous (fun v : CVector n =>
      complementCross q u (WithLp.ofLp v)) := by
    exact (randomDataOf q.1 q.2).complementChannel.continuous_apply.comp
      (continuous_const.matrix_vecMulVec (continuous_star.comp hv))
  have hcrossSelf : Continuous (fun v : CVector n =>
      complementCross q (WithLp.ofLp v) (WithLp.ofLp v)) := by
    exact (randomDataOf q.1 q.2).complementChannel.continuous_apply.comp
      (hv.matrix_vecMulVec (continuous_star.comp hv))
  have hcomp2 : Measurable (fun θ : CSphere n =>
      complementCross q (normalizedRemainder ψ θ) (normalizedRemainder ψ θ)) :=
    hcrossSelf.measurable.comp (measurable_normalizedRemainder ψ)
  have hcomp3 : Measurable (fun θ : CSphere n =>
      complementCross q ψ (normalizedRemainder ψ θ)) :=
    (hcross ψ).measurable.comp (measurable_normalizedRemainder ψ)
  have hA2 : MeasurableSet (tubeA2 b q ψ) := by
    apply measurableSet_le
    · exact hcomp2.sub continuous_const.measurable |>.norm
    · exact continuous_const.measurable
  have hA3 : MeasurableSet (tubeA3 q ψ) := by
    apply measurableSet_le
    · exact hcomp3.norm
    · exact continuous_const.measurable
  have hA1 : MeasurableSet (tubeA1 γ ψ) := by
    exact measurableSet_le measurable_const ((measurable_overlap ψ).norm.pow_const 2)
  have hInd := indepFun_overlap_normalizedRemainder hn ψ
  have hs : MeasurableSet {z : ℂ | γ ≤ ‖z‖ ^ 2} := measurableSet_le measurable_const (by fun_prop)
  have hA2' : MeasurableSet {v : CVector n | ‖complementCross q v v - maximallyMixed (D + 1)‖ ≤
      2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n) +
        b * Real.sqrt ((D + 1) * Real.log n / n)} :=
    measurableSet_le (continuous_norm.comp (hcrossSelf.sub continuous_const)).measurable continuous_const.measurable
  have hA3' : MeasurableSet {v : CVector n | ‖complementCross q ψ v‖ ≤
      2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n)} :=
    measurableSet_le (continuous_norm.comp (hcross ψ)).measurable continuous_const.measurable
  have ht : MeasurableSet {v : CVector n |
      (‖complementCross q v v - maximallyMixed (D + 1)‖ ≤
          2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n) +
            b * Real.sqrt ((D + 1) * Real.log n / n)) ∧
        (‖complementCross q ψ v‖ ≤ 2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n))} := hA2'.inter hA3'
  exact indepFun_iff_measure_inter_preimage_eq_mul.mp hInd _ _ hs ht

/-- Exact `A₁` mass.  The closed tail is computed as a decreasing limit of
strict overlap tails; this also proves that every nondegenerate level set is
null, rather than only the level `|x|=1`. -/
theorem measure_tubeA1 {n N : ℕ} (_hn : 0 < n) (hN : 1 < N) (ψ : CSphere N)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    complexSphereMeasure N (tubeA1 γ ψ) = ENNReal.ofReal ((1 - γ) ^ (N - 1)) := by
  by_cases hγ : γ = 0
  · subst γ
    have hset : tubeA1 0 ψ = Set.univ := by
      ext θ
      simp [tubeA1]
    rw [hset, complexSphereMeasure_univ (by omega)]
    simp
  have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ)
  let a : ℝ := Real.sqrt γ
  have ha0 : 0 < a := Real.sqrt_pos.mpr hγpos
  have ha1 : a < 1 := by
    have h := Real.sqrt_lt_sqrt hγ0 hγ1
    simpa only [Real.sqrt_one] using h
  let c : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 1)
  let S : ℕ → Set (CSphere N) := fun k => {θ | c k * a < ‖overlap ψ θ‖}
  have hc0 (k : ℕ) : 0 ≤ c k := by
    have hk : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      simp
    dsimp [c]
    linarith
  have hc1 (k : ℕ) : c k < 1 := by
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    dsimp [c]
    linarith
  have hct : Tendsto c atTop (𝓝 1) := by
    have hrec : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [c, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hrec
  have hcat : Tendsto (fun k => c k * a) atTop (𝓝 a) := by
    simpa using hct.mul_const a
  have hanti : Antitone S := by
    intro k l hkl θ hθ
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkl' : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    have hrec : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le hkpos hkl'
    have hcle : c k ≤ c l := by dsimp [c]; linarith
    have hmul : c k * a ≤ c l * a := mul_le_mul_of_nonneg_right hcle ha0.le
    exact lt_of_le_of_lt hmul hθ
  have hset : tubeA1 γ ψ = ⋂ k, S k := by
    ext θ
    constructor
    · intro hθ
      have hθ' : a ≤ ‖overlap ψ θ‖ := by
        have hs := Real.sqrt_le_sqrt hθ
        simpa only [a, Real.sqrt_sq (norm_nonneg _)] using hs
      apply Set.mem_iInter.mpr
      intro k
      change c k * a < ‖overlap ψ θ‖
      calc
        c k * a < 1 * a := mul_lt_mul_of_pos_right (hc1 k) ha0
        _ = a := one_mul a
        _ ≤ ‖overlap ψ θ‖ := hθ'
    · intro hθ
      by_contra hnot
      have hlt : ‖overlap ψ θ‖ < a := by
        have hs : ‖overlap ψ θ‖ ^ 2 < γ := lt_of_not_ge hnot
        have hs' := Real.sqrt_lt_sqrt (sq_nonneg ‖overlap ψ θ‖) hs
        simpa only [a, Real.sqrt_sq (norm_nonneg _)] using hs'
      obtain ⟨k, hk⟩ := ((tendsto_order.mp hcat).1 _ hlt).exists
      have hmem := Set.mem_iInter.mp hθ k
      exact (lt_irrefl _ (hk.trans hmem))
  have htail (k : ℕ) : complexSphereMeasure N (S k) =
      ENNReal.ofReal ((1 - (c k * a) ^ 2) ^ (N - 1)) := by
    apply complexSphereMeasure_overlap_tail (by omega) ψ
    · exact mul_nonneg (hc0 k) ha0.le
    · exact (mul_le_of_le_one_left ha0.le (hc1 k).le).trans_lt ha1
  have hreal : Tendsto (fun k => (1 - (c k * a) ^ 2) ^ (N - 1)) atTop
      (𝓝 ((1 - a ^ 2) ^ (N - 1))) := by
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub (hcat.pow 2)).pow (N - 1)
  have henn : Tendsto (fun k => complexSphereMeasure N (S k)) atTop
      (𝓝 (ENNReal.ofReal ((1 - a ^ 2) ^ (N - 1)))) := by
    have hc := (ENNReal.continuous_ofReal.tendsto' _ _ rfl).comp hreal
    apply hc.congr'
    filter_upwards [] with k
    exact (htail k).symm
  rw [hset]
  have hm := tendsto_measure_iInter_atTop (μ := complexSphereMeasure N)
    (fun k => (measurableSet_lt measurable_const (measurable_overlap ψ).norm).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have hres := tendsto_nhds_unique hm henn
  calc
    complexSphereMeasure N (⋂ k, S k) =
        ENNReal.ofReal ((1 - a ^ 2) ^ (N - 1)) := hres
    _ = ENNReal.ofReal ((1 - γ) ^ (N - 1)) := by rw [Real.sq_sqrt hγ0]

/-- The deterministic `A₁∩A₂∩A₃` inclusion in the tube. -/
theorem tube_mem_of_mem_A1A2A3 {n D : ℕ} (hn : 0 < n) {γ b t : ℝ}
    (_hγ0 : 0 ≤ γ) (_hγ1 : γ < 1) (ht : b + 4 ≤ t) (hd : D + 1 ≤ n)
    (q : ChannelPoint n D) (ψ : CSphere n) (θ : NondegenerateSphere ψ)
    (hA1 : θ.1 ∈ tubeA1 γ ψ)
    (hA2 : θ.1 ∈ tubeA2 b q ψ) (hA3 : θ.1 ∈ tubeA3 q ψ) :
    randomComplementOutputFixedInput θ.1 q ∈
      Tube γ b t n (randomComplementOutputFixedInput ψ q) := by
  let x := overlap ψ θ.1
  let s := Real.sqrt (1 - ‖x‖ ^ 2)
  let φ := normalizedRemainder ψ θ.1
  have hx1 : ‖x‖ ≤ 1 := norm_overlap_le_one ψ θ.1
  have hr : ‖x‖ ^ 2 ∈ Set.Icc γ 1 := by
    exact ⟨hA1, by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx1⟩
  have hdecomp := complementCross_decomposition q θ
  rw [Tube]
  simp only [Nat.cast_add, Nat.cast_one]
  refine ⟨‖x‖ ^ 2, hr, by positivity, ?_⟩
  change ‖(randomComplementOutputFixedInput θ.1 q).1 -
    mixMatrix (randomComplementOutputFixedInput ψ q) (‖x‖ ^ 2)‖ ≤ _
  rw [complementCross_self_eq_output q θ.1, mixMatrix,
    complementCross_self_eq_output q ψ]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_pow, map_sub, map_one]
  have herror : complementCross q (WithLp.ofLp (θ.1 : CVector n)) (WithLp.ofLp (θ.1 : CVector n)) -
      ((‖x‖ ^ 2 : ℂ) • complementCross q ψ ψ +
        (1 - ‖x‖ ^ 2 : ℂ) • maximallyMixed (D + 1)) =
      (1 - ‖x‖ ^ 2 : ℂ) •
        (complementCross q φ φ - maximallyMixed (D + 1)) +
      (Real.sqrt (1 - ‖x‖ ^ 2) : ℂ) •
        (x • complementCross q ψ φ + (starRingEnd ℂ) x • complementCross q φ ψ) := by
    rw [hdecomp]
    dsimp only [x, φ]
    module
  erw [herror]
  have hφnorm : ‖complementCross q φ ψ‖ = ‖complementCross q ψ φ‖ := by
    rw [complementCross_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  have hlog : Real.log (D + 1) ≤ Real.log n := by
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < D + 1)) (by exact_mod_cast hd)
  have hscale : 2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n) +
        b * Real.sqrt ((D + 1) * Real.log n / n) + 2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n) ≤
      t * Real.sqrt ((D + 1) * Real.log n / n) := by
    have hR0 : 0 ≤ Real.sqrt ((D + 1) * Real.log n / n) := Real.sqrt_nonneg _
    have hs0 : 0 ≤ Real.sqrt ((D + 1) * Real.log (D + 1) / n) := Real.sqrt_nonneg _
    have hsle : Real.sqrt ((D + 1) * Real.log (D + 1) / n) ≤
        Real.sqrt ((D + 1) * Real.log n / n) := by
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
    nlinarith
  calc
    ‖(1 - ‖x‖ ^ 2 : ℂ) • (complementCross q φ φ - maximallyMixed (D + 1)) +
        (Real.sqrt (1 - ‖x‖ ^ 2) : ℂ) •
          (x • complementCross q ψ φ + (starRingEnd ℂ) x • complementCross q φ ψ)‖ ≤
        ‖(1 - ‖x‖ ^ 2 : ℂ) • (complementCross q φ φ - maximallyMixed (D + 1))‖ +
          ‖(Real.sqrt (1 - ‖x‖ ^ 2) : ℂ) •
            (x • complementCross q ψ φ + (starRingEnd ℂ) x • complementCross q φ ψ)‖ :=
      norm_add_le _ _
    _ ≤ ‖complementCross q φ φ - maximallyMixed (D + 1)‖ +
          ‖complementCross q ψ φ‖ := by
      have hcoef : ‖(1 - ‖x‖ ^ 2 : ℂ)‖ ≤ 1 := by
        have hx2 : ‖x‖ ^ 2 ≤ 1 := by
          simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx1
        have hxnon : 0 ≤ 1 - ‖x‖ ^ 2 := sub_nonneg.mpr hx2
        have hc : (1 - ‖x‖ ^ 2 : ℂ) = ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hxnon]
        nlinarith [sq_nonneg ‖x‖]
      apply add_le_add
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) hcoef
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsx := overlap_sqrt_one_sub_sq_le_half ψ θ.1
        change ‖x‖ * Real.sqrt (1 - ‖x‖ ^ 2) ≤ 1 / 2 at hsx
        have hphase : ‖x • complementCross q ψ φ + (starRingEnd ℂ) x • complementCross q φ ψ‖ ≤
            ‖x‖ * (‖complementCross q ψ φ‖ + ‖complementCross q φ ψ‖) := by
          calc
            ‖x • complementCross q ψ φ + (starRingEnd ℂ) x • complementCross q φ ψ‖ ≤
                ‖x • complementCross q ψ φ‖ + ‖(starRingEnd ℂ) x • complementCross q φ ψ‖ :=
              norm_add_le _ _
            _ = ‖x‖ * (‖complementCross q ψ φ‖ + ‖complementCross q φ ψ‖) := by
              rw [norm_smul, norm_smul, Complex.norm_conj]
              ring
        calc
          Real.sqrt (1 - ‖x‖ ^ 2) *
              ‖x • complementCross q ψ φ + (starRingEnd ℂ) x • complementCross q φ ψ‖ ≤
              Real.sqrt (1 - ‖x‖ ^ 2) *
                (‖x‖ * (‖complementCross q ψ φ‖ + ‖complementCross q φ ψ‖)) :=
            mul_le_mul_of_nonneg_left hphase (Real.sqrt_nonneg _)
          _ = (‖x‖ * Real.sqrt (1 - ‖x‖ ^ 2)) *
              (‖complementCross q ψ φ‖ + ‖complementCross q φ ψ‖) := by ring
          _ ≤ (1 / 2) * (‖complementCross q ψ φ‖ + ‖complementCross q φ ψ‖) :=
            mul_le_mul_of_nonneg_right hsx (add_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖complementCross q ψ φ‖ := by rw [hφnorm]; ring
    _ ≤ (2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n) +
          b * Real.sqrt ((D + 1) * Real.log n / n)) + 2 * Real.sqrt ((D + 1) * Real.log (D + 1) / n) :=
      add_le_add hA2 hA3
    _ ≤ t * Real.sqrt ((D + 1) * Real.log n / n) := hscale

/-- Repaired `A₃ᶜ` bound: one direct cross tail and one `|x|/√2`
remainder tail. -/
theorem measure_tubeA3_compl_le {n D : ℕ} (hn : 0 < n)
    (q : ChannelPoint n D) (ψ : CSphere n)
    (hδ : Real.sqrt ((D + 1) * Real.log (D + 1) / n) < 1) :
    complexSphereMeasure n (tubeA3 q ψ)ᶜ ≤
      ((D + 1 : ℝ≥0∞) ^ 2 + 1) *
        ENNReal.ofReal ((1 - ((D + 1) * Real.log (D + 1) / n) / 2) ^ (n - 1)) := by
  let δ := Real.sqrt ((D + 1) * Real.log (D + 1) / n)
  have hrad : (0 : ℝ) ≤ (D + 1) * Real.log (D + 1) / n := by
    apply div_nonneg
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D + 1)))
    · exact_mod_cast hn.le
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hsub : (tubeA3 q ψ)ᶜ ⊆
      {θ : CSphere n | δ < ‖complementCross q ψ θ‖} ∪
        {θ | δ < ‖(θ : CVector n) - normalizedRemainder ψ θ‖} := by
    intro θ hθ
    have hθ' : 2 * δ < ‖complementCross q ψ (normalizedRemainder ψ θ)‖ := by
      simpa only [tubeA3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, δ] using hθ
    have hcross := complementCross_add_second_norm_le q ψ (θ : CVector n)
      (normalizedRemainder ψ θ - (θ : CVector n))
    have hvec : (θ : CVector n) + (normalizedRemainder ψ θ - (θ : CVector n)) =
        normalizedRemainder ψ θ := by abel
    have hψ : ‖(ψ : CVector n)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using ψ.property
    rw [hvec, hψ, one_mul, norm_sub_rev] at hcross
    by_cases hc : δ < ‖complementCross q ψ θ‖
    · exact Or.inl hc
    by_cases hd : δ < ‖(θ : CVector n) - normalizedRemainder ψ θ‖
    · exact Or.inr hd
    have hcle : ‖complementCross q ψ θ‖ ≤ δ := le_of_not_gt hc
    have hdle : ‖(θ : CVector n) - normalizedRemainder ψ θ‖ ≤ δ := le_of_not_gt hd
    exfalso
    linarith
  have hC := measure_complementCross_tail hn q ψ hδ0 hδ
  have hD := measure_remainder_distance_tail hn ψ hδ0 hδ
  have hδsq : δ ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ hδ0 zero_le_one).mpr hδ
  have hold0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have holdnew : 1 - δ ^ 2 ≤ 1 - δ ^ 2 / 2 := by nlinarith [sq_nonneg δ]
  have hpow : (1 - δ ^ 2) ^ (n - 1) ≤ (1 - δ ^ 2 / 2) ^ (n - 1) :=
    pow_le_pow_left₀ hold0 holdnew _
  have hEnn : ENNReal.ofReal ((1 - δ ^ 2) ^ (n - 1)) ≤
      ENNReal.ofReal ((1 - δ ^ 2 / 2) ^ (n - 1)) := ENNReal.ofReal_le_ofReal hpow
  calc
    complexSphereMeasure n (tubeA3 q ψ)ᶜ ≤ complexSphereMeasure n
        ({θ : CSphere n | δ < ‖complementCross q ψ θ‖} ∪
          {θ | δ < ‖(θ : CVector n) - normalizedRemainder ψ θ‖}) := measure_mono hsub
    _ ≤ complexSphereMeasure n {θ : CSphere n | δ < ‖complementCross q ψ θ‖} +
        complexSphereMeasure n {θ | δ < ‖(θ : CVector n) - normalizedRemainder ψ θ‖} :=
      measure_union_le _ _
    _ ≤ (D + 1 : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((1 - δ ^ 2) ^ (n - 1)) +
        ENNReal.ofReal ((1 - δ ^ 2 / 2) ^ (n - 1)) := add_le_add hC hD
    _ ≤ (D + 1 : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((1 - δ ^ 2 / 2) ^ (n - 1)) +
        ENNReal.ofReal ((1 - δ ^ 2 / 2) ^ (n - 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hEnn bot_le) le_rfl
    _ = ((D + 1 : ℝ≥0∞) ^ 2 + 1) * ENNReal.ofReal ((1 - δ ^ 2 / 2) ^ (n - 1)) := by ring
    _ = ((D + 1 : ℝ≥0∞) ^ 2 + 1) *
        ENNReal.ofReal ((1 - ((D + 1) * Real.log (D + 1) / n) / 2) ^ (n - 1)) := by
      rw [Real.sq_sqrt hrad]

/-- Repaired `A₂ᶜ` bound: one remainder tail and the typical-channel
bad-input mass at most one half. -/
theorem measure_tubeA2_compl_le {n D : ℕ} (hn : 0 < n) {b : ℝ} (hb0 : 0 ≤ b)
    {q : ChannelPoint n D} (hq : q ∈ Typical b) (ψ : CSphere n)
    (hδ : Real.sqrt ((D + 1) * Real.log (D + 1) / n) < 1) :
    complexSphereMeasure n (tubeA2 b q ψ)ᶜ ≤
      ENNReal.ofReal ((1 - ((D + 1) * Real.log (D + 1) / n) / 2) ^ (n - 1)) +
        (1 : ℝ≥0∞) / 2 := by
  let δ := Real.sqrt ((D + 1) * Real.log (D + 1) / n)
  have hrad : (0 : ℝ) ≤ (D + 1) * Real.log (D + 1) / n := by
    apply div_nonneg
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D + 1)))
    · exact_mod_cast hn.le
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hsub : (tubeA2 b q ψ)ᶜ ⊆
      {θ : CSphere n | δ < ‖(θ : CVector n) - normalizedRemainder ψ θ‖} ∪ BadInputs b q := by
    intro θ hθ
    have hθ' : 2 * δ + b * Real.sqrt ((D + 1) * Real.log n / n) <
        ‖complementCross q (normalizedRemainder ψ θ) (normalizedRemainder ψ θ) -
          maximallyMixed (D + 1)‖ := by
      simpa only [tubeA2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, δ] using hθ
    by_cases hd : δ < ‖(θ : CVector n) - normalizedRemainder ψ θ‖
    · exact Or.inl hd
    by_cases hb : θ ∈ BadInputs b q
    · exact Or.inr hb
    have hdle : ‖(θ : CVector n) - normalizedRemainder ψ θ‖ ≤ δ := le_of_not_gt hd
    have hg : θ ∈ GoodInputs b q := by
      simpa only [BadInputs, Set.mem_compl_iff, not_not] using hb
    have hgc : ‖complementCross q (WithLp.ofLp (θ : CVector n)) (WithLp.ofLp (θ : CVector n)) -
        maximallyMixed (D + 1)‖ ≤ b * Real.sqrt ((D + 1) * Real.log n / n) := by
      rw [← complementCross_self_eq_output q θ]
      have hg' : ‖(randomComplementOutputFixedInput θ q).1 - maximallyMixed (D + 1)‖ ≤
          b * Real.sqrt (Real.log n / n) := by
        simpa only [GoodInputs, Ball, Set.mem_ofPred_eq] using hg
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hR0 : 0 ≤ Real.log n / n := div_nonneg (Real.log_nonneg hn1) (by positivity)
      have hd1 : (1 : ℝ) ≤ D + 1 := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le D) : 1 ≤ D + 1)
      have hrad : Real.log n / n ≤ (D + 1) * Real.log n / n := by
        calc
          Real.log n / n = 1 * (Real.log n / n) := by ring
          _ ≤ (D + 1) * (Real.log n / n) := mul_le_mul_of_nonneg_right hd1 hR0
          _ = (D + 1) * Real.log n / n := by ring
      exact hg'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hb0)
    have hθnorm : ‖(θ : CVector n)‖ ≤ 1 := by
      have heq : ‖(θ : CVector n)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
      exact heq.le
    have hdiff := complementCross_self_sub_self_norm_le q
      (u := normalizedRemainder ψ θ) (v := (θ : CVector n))
      (normalizedRemainder_norm_le_one ψ θ) hθnorm
    have hnormrev : ‖normalizedRemainder ψ θ - (θ : CVector n)‖ =
        ‖(θ : CVector n) - normalizedRemainder ψ θ‖ := norm_sub_rev _ _
    rw [hnormrev] at hdiff
    have hbound : ‖complementCross q (normalizedRemainder ψ θ) (normalizedRemainder ψ θ) -
        maximallyMixed (D + 1)‖ ≤
        2 * ‖(θ : CVector n) - normalizedRemainder ψ θ‖ +
          ‖complementCross q (WithLp.ofLp (θ : CVector n)) (WithLp.ofLp (θ : CVector n)) -
            maximallyMixed (D + 1)‖ := by
      calc
        _ = ‖(complementCross q (normalizedRemainder ψ θ) (normalizedRemainder ψ θ) -
              complementCross q (WithLp.ofLp (θ : CVector n)) (WithLp.ofLp (θ : CVector n))) +
            (complementCross q (WithLp.ofLp (θ : CVector n)) (WithLp.ofLp (θ : CVector n)) -
              maximallyMixed (D + 1))‖ := by congr 1; abel
        _ ≤ ‖complementCross q (normalizedRemainder ψ θ) (normalizedRemainder ψ θ) -
              complementCross q (WithLp.ofLp (θ : CVector n)) (WithLp.ofLp (θ : CVector n))‖ +
            ‖complementCross q (WithLp.ofLp (θ : CVector n)) (WithLp.ofLp (θ : CVector n)) -
              maximallyMixed (D + 1)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hdiff le_rfl
    exfalso
    linarith
  have hD := measure_remainder_distance_tail hn ψ hδ0 hδ
  have hB := measure_badInputs_le_half_of_typical hn hq
  calc
    complexSphereMeasure n (tubeA2 b q ψ)ᶜ ≤ complexSphereMeasure n
        ({θ : CSphere n | δ < ‖(θ : CVector n) - normalizedRemainder ψ θ‖} ∪ BadInputs b q) :=
      measure_mono hsub
    _ ≤ complexSphereMeasure n {θ : CSphere n | δ < ‖(θ : CVector n) - normalizedRemainder ψ θ‖} +
        complexSphereMeasure n (BadInputs b q) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((1 - δ ^ 2 / 2) ^ (n - 1)) + (1 : ℝ≥0∞) / 2 := add_le_add hD hB
    _ = ENNReal.ofReal ((1 - ((D + 1) * Real.log (D + 1) / n) / 2) ^ (n - 1)) +
        (1 : ℝ≥0∞) / 2 := by
      rw [Real.sq_sqrt hrad]

/-- **FKM Lemma 11, tube lower bound.**  The center is explicitly in
the image of the complementary channel.  The Euclidean remainder estimate uses
the weaker `|x|/√2` tail, giving exactly the displayed `β′`. -/
theorem lemma11_tube_bound {n D : ℕ} (hn : 1 < n) {γ b t : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hb0 : 0 ≤ b) (ht : b + 4 ≤ t)
    (hd : D + 1 ≤ n)
    (hδ : Real.sqrt ((D + 1) * Real.log (D + 1) / n) < 1)
    (q : ChannelPoint n D) (hq : q ∈ Typical b) (ρ : DensityState (D + 1))
    (hρ : ∃ ψ : CSphere n, ρ = randomComplementOutputFixedInput ψ q) :
    ENNReal.ofReal ((1 / 2 - (((D + 1 : ℕ) : ℝ) ^ 2 + 2) *
        (1 - ((D + 1 : ℕ) : ℝ) * Real.log (D + 1) / (2 * (n : ℝ))) ^ (n - 1)) *
        (1 - γ) ^ (n - 1)) ≤
      complexSphereMeasure n {θ | randomComplementOutput (q, θ) ∈ Tube γ b t n ρ} := by
  obtain ⟨ψ, rfl⟩ := hρ
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let P : ℝ := (1 - ((D + 1 : ℕ) : ℝ) * Real.log (D + 1) /
    (2 * (n : ℝ))) ^ (n - 1)
  let C : ℝ := ((D + 1 : ℕ) : ℝ) ^ 2 + 2
  let I : Set (CSphere n) := tubeA2 b q ψ ∩ tubeA3 q ψ
  let T : Set (CSphere n) := tubeA1 γ ψ ∩ I
  let Z : Set (CSphere n) := {θ | ‖overlap ψ θ‖ < 1}
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hform : 1 - ((D + 1 : ℕ) : ℝ) * Real.log (D + 1) / (2 * (n : ℝ)) =
      1 - ((D + 1) * Real.log (D + 1) / n) / 2 := by
    norm_num only [Nat.cast_add, Nat.cast_one]
    field_simp [hnR.ne']
  have hA2 := measure_tubeA2_compl_le hn0 hb0 hq ψ hδ
  have hA3 := measure_tubeA3_compl_le hn0 q ψ hδ
  rw [← hform] at hA2 hA3
  have hδ0 : 0 ≤ Real.sqrt ((D + 1) * Real.log (D + 1) / n) := Real.sqrt_nonneg _
  have hrad : (0 : ℝ) ≤ (D + 1) * Real.log (D + 1) / n := by
    apply div_nonneg
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D + 1)))
    · exact hnR.le
  have hδsq : Real.sqrt ((D + 1) * Real.log (D + 1) / n) ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ hδ0 zero_le_one).mpr hδ
  have hP0 : 0 ≤ P := by
    apply pow_nonneg
    rw [hform, ← Real.sq_sqrt hrad]
    nlinarith
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hI : MeasurableSet I := (measurableSet_tubeA2 b q ψ).inter (measurableSet_tubeA3 q ψ)
  have hUnion : complexSphereMeasure n ((tubeA2 b q ψ)ᶜ ∪ (tubeA3 q ψ)ᶜ) ≤
      ENNReal.ofReal (C * P + 1 / 2) := by
    calc
      complexSphereMeasure n ((tubeA2 b q ψ)ᶜ ∪ (tubeA3 q ψ)ᶜ) ≤
          complexSphereMeasure n (tubeA2 b q ψ)ᶜ + complexSphereMeasure n (tubeA3 q ψ)ᶜ :=
        measure_union_le _ _
      _ ≤ (ENNReal.ofReal P + (1 : ℝ≥0∞) / 2) +
          ((D + 1 : ℝ≥0∞) ^ 2 + 1) * ENNReal.ofReal P := add_le_add hA2 hA3
      _ = ENNReal.ofReal (C * P + 1 / 2) := by
        rw [ENNReal.ofReal_add (mul_nonneg hC0 hP0) (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_mul hC0]
        have hC' : ENNReal.ofReal C = (D + 1 : ℝ≥0∞) ^ 2 + 2 := by
          dsimp [C]
          rw [ENNReal.ofReal_add (sq_nonneg ((D + 1 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ ((D + 1 : ℕ) : ℝ)),
            ENNReal.ofReal_natCast]
          norm_num
        rw [hC']
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 : ℝ≥0∞) / 2 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
            ENNReal.ofReal_ofNat]
        rw [hhalf]
        ring
  have hIcompl : complexSphereMeasure n Iᶜ ≤ ENNReal.ofReal (C * P + 1 / 2) := by
    rw [show Iᶜ = (tubeA2 b q ψ)ᶜ ∪ (tubeA3 q ψ)ᶜ by
      dsimp [I]
      exact Set.compl_inter _ _]
    exact hUnion
  rw [prob_compl_eq_one_sub hI] at hIcompl
  have hIlower : ENNReal.ofReal (1 / 2 - C * P) ≤ complexSphereMeasure n I := by
    have hK0 : 0 ≤ C * P + 1 / 2 := by positivity
    have hrewrite : (1 : ℝ) - (C * P + 1 / 2) = 1 / 2 - C * P := by ring
    rw [← hrewrite, ENNReal.ofReal_sub 1 hK0, ENNReal.ofReal_one]
    apply tsub_le_iff_right.mpr
    have h := tsub_le_iff_right.mp hIcompl
    simpa only [add_comm] using h
  have hZ : complexSphereMeasure n Zᶜ = 0 := by
    have hset : Zᶜ = {θ | ‖overlap ψ θ‖ = 1} := by
      ext θ
      simp only [Z, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      constructor
      · intro h
        exact le_antisymm (norm_overlap_le_one ψ θ) h
      · intro h
        rw [h]
    rw [hset]
    exact overlap_eq_one_null_of_limit hn ψ
  have hTZ : complexSphereMeasure n (T ∩ Z) = complexSphereMeasure n T :=
    measure_inter_conull hZ
  have hsub : T ∩ Z ⊆ {θ | randomComplementOutput (q, θ) ∈
      Tube γ b t n (randomComplementOutputFixedInput ψ q)} := by
    intro θ hθ
    exact tube_mem_of_mem_A1A2A3 hn0 hγ0 hγ1 ht hd q ψ ⟨θ, hθ.2⟩
      hθ.1.1 hθ.1.2.1 hθ.1.2.2
  have hG0 : 0 ≤ (1 - γ) ^ (n - 1) := pow_nonneg (sub_nonneg.mpr hγ1.le) _
  rw [show (1 / 2 - (((D + 1 : ℕ) : ℝ) ^ 2 + 2) *
      (1 - ((D + 1 : ℕ) : ℝ) * Real.log (D + 1) / (2 * (n : ℝ))) ^ (n - 1)) *
      (1 - γ) ^ (n - 1) = (1 - γ) ^ (n - 1) * (1 / 2 - C * P) by
        dsimp [C, P]
        ring]
  rw [ENNReal.ofReal_mul hG0]
  calc
    ENNReal.ofReal ((1 - γ) ^ (n - 1)) * ENNReal.ofReal (1 / 2 - C * P) ≤
        ENNReal.ofReal ((1 - γ) ^ (n - 1)) * complexSphereMeasure n I :=
      mul_le_mul_of_nonneg_left hIlower bot_le
    _ = complexSphereMeasure n (tubeA1 γ ψ) * complexSphereMeasure n I := by
      rw [measure_tubeA1 hn0 hn ψ hγ0 hγ1]
    _ = complexSphereMeasure n T := (measure_tubeA1_inter_tubeA2A3 hn γ q ψ).symm
    _ = complexSphereMeasure n (T ∩ Z) := hTZ.symm
    _ ≤ complexSphereMeasure n {θ | randomComplementOutput (q, θ) ∈
        Tube γ b t n (randomComplementOutputFixedInput ψ q)} := measure_mono hsub

/-- The constant from Lemma 11 as a function of the two dimensions. -/
def lemma11Beta (d n : ℕ) : ℝ :=
  1 / 2 - ((d : ℝ) ^ 2 + 2) *
    (1 - (d : ℝ) * Real.log d / (2 * (n : ℝ))) ^ (n - 1)

/-- The exact limiting constant. -/
def lemma11BetaLimit (d : ℕ) : ℝ :=
  1 / 2 - ((d : ℝ) ^ 2 + 2) * Real.exp (-((d : ℝ) * Real.log d / 2))

private theorem tendsto_one_sub_div_pow_pred_tube (a : ℝ) :
    Tendsto (fun n : ℕ => (1 - a / (n : ℝ)) ^ (n - 1)) atTop
      (𝓝 (Real.exp (-a))) := by
  have hdiv : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat a
  have hbase : Tendsto (fun n : ℕ => 1 - a / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hpow : Tendsto (fun n : ℕ => (1 - a / (n : ℝ)) ^ n) atTop
      (𝓝 (Real.exp (-a))) := by
    simpa only [neg_div, sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-a)
  have hinv : Tendsto (fun n : ℕ => (1 - a / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using hbase.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hmul := hpow.mul hinv
  have hne : ∀ᶠ n : ℕ in atTop, 1 - a / (n : ℝ) ≠ 0 := by
    have hopen : Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (by norm_num)
    filter_upwards [hbase.eventually hopen] with n hn
    exact ne_of_gt hn
  have heq : (fun n : ℕ => (1 - a / (n : ℝ)) ^ n * (1 - a / (n : ℝ))⁻¹) =ᶠ[atTop]
      (fun n : ℕ => (1 - a / (n : ℝ)) ^ (n - 1)) := by
    filter_upwards [hne, eventually_gt_atTop 0] with n hn hn0
    rw [pow_sub₀ _ hn (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn0))]
    simp
  have h := hmul.congr' heq
  simpa using h

/-- The finite-dimensional constant has the expected exponential
limit. -/
theorem tendsto_lemma11Beta (d : ℕ) :
    Tendsto (lemma11Beta d) atTop (𝓝 (lemma11BetaLimit d)) := by
  let a : ℝ := (d : ℝ) * Real.log d / 2
  have hprev := tendsto_one_sub_div_pow_pred_tube a
  have hmain : Tendsto (fun n : ℕ =>
      (1 - (d : ℝ) * Real.log d / (2 * (n : ℝ))) ^ (n - 1)) atTop
      (𝓝 (Real.exp (-a))) := by
    apply hprev.congr'
    filter_upwards [] with n
    congr 2
    dsimp [a]
    ring
  have h := hmain.const_mul ((d : ℝ) ^ 2 + 2)
  have h' := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h
  change Tendsto (fun n => lemma11Beta d n) atTop (𝓝 (lemma11BetaLimit d))
  simpa only [lemma11Beta, lemma11BetaLimit, a] using h'

private theorem lemma11BetaLimit_exp_le_inv_three {d : ℕ} (hd : 6 ≤ d) :
    Real.exp (-((d : ℝ) * Real.log d / 2)) ≤ ((d : ℝ) ^ 3)⁻¹ := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hexp : Real.exp (-((d : ℝ) * Real.log d / 2)) ≤
      Real.exp (-(3 * Real.log d)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have heq : Real.exp (-(3 * Real.log d)) = ((d : ℝ) ^ 3)⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hdpos]
  rwa [heq] at hexp

private theorem lemma11BetaLimit_exp_five :
    Real.exp (-((5 : ℝ) * Real.log 5 / 2)) = (25 * Real.sqrt 5)⁻¹ := by
  have hsplit : (5 : ℝ) * Real.log 5 / 2 =
      2 * Real.log 5 + Real.log 5 / 2 := by ring
  have htwo : Real.exp (2 * Real.log 5) = 25 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    norm_num
  have hhalf : Real.exp (Real.log 5 / 2) = Real.sqrt 5 := by
    rw [← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      Real.exp_log (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]
  rw [Real.exp_neg, hsplit, Real.exp_add, htwo, hhalf]

/-- The limiting constant is positive in every dimension `d ≥ 5`. -/
theorem lemma11BetaLimit_pos {d : ℕ} (hd : 5 ≤ d) : 0 < lemma11BetaLimit d := by
  by_cases hd5 : d = 5
  · subst d
    have hsqrt : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsquare : (54 : ℝ) < 25 * Real.sqrt 5 := by
      have hs : (54 : ℝ) ^ 2 < (25 * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num
      have hnonneg : 0 ≤ 25 * Real.sqrt 5 := by positivity
      exact (sq_lt_sq₀ (by norm_num) hnonneg).mp hs
    have hfrac : 27 * (25 * Real.sqrt 5)⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ) < 25 * Real.sqrt 5)]
      linarith
    dsimp [lemma11BetaLimit]
    rw [lemma11BetaLimit_exp_five]
    norm_num at hfrac ⊢
    linarith
  · have hd6 : 6 ≤ d := by omega
    have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd6
    have hdpos : (0 : ℝ) < d := by linarith
    have hpoly : ((d : ℝ) ^ 2 + 2) * ((d : ℝ) ^ 3)⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 3)]
      have hmul : 6 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
        nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (sub_nonneg.mpr hdR)]
      nlinarith [sq_nonneg (d : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left (lemma11BetaLimit_exp_le_inv_three hd6)
      (by positivity : 0 ≤ (d : ℝ) ^ 2 + 2)
    dsimp [lemma11BetaLimit]
    linarith

/-- Eventual positivity of the finite-dimensional constant. -/
theorem eventually_lemma11Beta_pos {d : ℕ} (hd : 5 ≤ d) :
    ∀ᶠ n in atTop, 0 < lemma11Beta d n := by
  exact (tendsto_order.mp (tendsto_lemma11Beta d)).1 0 (lemma11BetaLimit_pos hd)

/-- An explicit eventual range for positivity, packaged as a natural
threshold. -/
theorem exists_lemma11Beta_pos_threshold {d : ℕ} (hd : 5 ≤ d) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < lemma11Beta d n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lemma11Beta_pos hd)
  exact ⟨N, hN⟩

/-- The logarithmic scale used by the tube tail tends to zero. -/
theorem eventually_tube_log_scale_lt_one (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((d : ℝ) * Real.log d / (n : ℝ)) < 1 := by
  have hbase : Tendsto (fun n : ℕ => (d : ℝ) * Real.log d / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat ((d : ℝ) * Real.log d)
  have hsqrt := (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hbase
  simpa only [Function.comp_def] using (tendsto_order.mp hsqrt).2 1 (by norm_num)

/-- A single eventual range supplying all dimension and scale side conditions
for the applied Lemma 11, together with positivity of its constant. -/
theorem eventually_lemma11_conditions {d : ℕ} (hd : 5 ≤ d) :
    ∀ᶠ n in atTop, 1 < n ∧ d ≤ n ∧
      Real.sqrt ((d : ℝ) * Real.log d / (n : ℝ)) < 1 ∧ 0 < lemma11Beta d n := by
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop d,
    eventually_tube_log_scale_lt_one d, eventually_lemma11Beta_pos hd]
    with n hn hdn hscale hβ
  exact ⟨hn, hdn, hscale, hβ⟩

/-- Eventual applied form of Lemma 11.  All auxiliary small-`n`
side conditions are established in the common eventual range. -/
theorem eventually_lemma11_tube_bound {D : ℕ} {γ b t : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hb0 : 0 ≤ b) (ht : b + 4 ≤ t)
    (hd : 5 ≤ D + 1) :
    ∀ᶠ n in atTop, ∀ (q : ChannelPoint n D), q ∈ Typical b →
      ∀ (ρ : DensityState (D + 1)),
        (∃ ψ : CSphere n, ρ = randomComplementOutputFixedInput ψ q) →
        ENNReal.ofReal (lemma11Beta (D + 1) n * (1 - γ) ^ (n - 1)) ≤
          complexSphereMeasure n {θ | randomComplementOutput (q, θ) ∈ Tube γ b t n ρ} := by
  filter_upwards [eventually_lemma11_conditions hd] with n hn q hq ρ hρ
  have hscale : Real.sqrt ((D + 1) * Real.log (D + 1) / n) < 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hn.2.2.1
  have hbound := lemma11_tube_bound hn.1 hγ0 hγ1 hb0 ht hn.2.1 hscale q hq ρ hρ
  simpa only [lemma11Beta, Nat.cast_add, Nat.cast_one] using hbound

end

end Tensorization.FKM
