module

public import Tensorization.RelativeEntropy.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

open scoped BigOperators RealInnerProductSpace InnerProductSpace ComplexOrder Matrix
  Matrix.Norms.L2Operator

noncomputable section

private theorem re_inner_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (v : E) : RCLike.re ⟪T v, v⟫_ℂ =
    ∑ i, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr v i‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  rw [← b.sum_inner_mul_inner (T v) v, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← inner_conj_symm, ← b.repr_apply_apply, ← b.repr_apply_apply,
    hT.eigenvectorBasis_apply_self_apply hn]
  simp only [RCLike.ofReal_alg, map_mul]
  dsimp [b]
  simp [Complex.conj_ofReal, mul_assoc, RCLike.conj_mul]
  left
  norm_cast

private theorem eigenvalue_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (v : E) (k : Fin n)
    (hzero : ∀ j, k < j → (hT.eigenvectorBasis hn).repr v j = 0) :
    hT.eigenvalues hn k * ‖v‖ ^ 2 ≤ RCLike.re ⟪T v, v⟫_ℂ := by
  let b := hT.eigenvectorBasis hn
  rw [re_inner_eq_sum hT hn, ← b.sum_sq_norm_inner_right v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hjk : k < j
  · have hz : ‖⟪b j, v⟫_ℂ‖ ^ 2 = 0 := by
      rw [← b.repr_apply_apply, hzero j hjk]
      simp
    simp [hz, hzero j hjk]
  · have hjk' : j ≤ k := le_of_not_gt hjk
    have heig : hT.eigenvalues hn k ≤ hT.eigenvalues hn j :=
      hT.eigenvalues_antitone hn hjk'
    simpa only [← b.repr_apply_apply] using
      mul_le_mul_of_nonneg_right heig (sq_nonneg ‖⟪b j, v⟫_ℂ‖)

private theorem re_inner_le_eigenvalue_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (v : E) (k : Fin n)
    (hzero : ∀ j, j < k → (hT.eigenvectorBasis hn).repr v j = 0) :
    RCLike.re ⟪T v, v⟫_ℂ ≤ hT.eigenvalues hn k * ‖v‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  rw [re_inner_eq_sum hT hn, ← b.sum_sq_norm_inner_right v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hjk : j < k
  · have hz : ‖⟪b j, v⟫_ℂ‖ ^ 2 = 0 := by
      rw [← b.repr_apply_apply, hzero j hjk]
      simp
    simp [hz, hzero j hjk]
  · have hkj' : k ≤ j := le_of_not_gt hjk
    have heig : hT.eigenvalues hn j ≤ hT.eigenvalues hn k :=
      hT.eigenvalues_antitone hn hkj'
    simpa only [← b.repr_apply_apply] using
      mul_le_mul_of_nonneg_right heig (sq_nonneg ‖⟪b j, v⟫_ℂ‖)

private theorem exists_eigenbasis_intersection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (i : Fin n) :
    ∃ v : E, v ≠ 0 ∧
      (∀ j, j < i → (hA.eigenvectorBasis hn).repr v j = 0) ∧
      (∀ j, i < j → (hB.eigenvectorBasis hn).repr v j = 0) := by
  classical
  let bA := hA.eigenvectorBasis hn
  let bB := hB.eigenvectorBasis hn
  let k : ℕ := i.val
  let idx : Fin (k + 1) → Fin n := fun l => ⟨l.val, by
    have hk : k < n := by exact i.isLt
    omega⟩
  let M : Matrix (Fin k) (Fin (k + 1)) ℂ := fun j l =>
    ⟪bA ⟨j.val, by exact lt_trans j.isLt i.isLt⟩, bB (idx l)⟫_ℂ
  let T := M.mulVecLin
  have hrange : Module.finrank ℂ T.range ≤ k := by
    calc
      Module.finrank ℂ T.range ≤ Module.finrank ℂ (Fin k → ℂ) := Submodule.finrank_le _
      _ = k := by simp [Module.finrank_fintype_fun_eq_card]
  have hnullity := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℂ (Fin (k + 1) → ℂ) = k + 1 := by
    simp [Module.finrank_fintype_fun_eq_card]
  rw [hdomain] at hnullity
  have hker : 0 < Module.finrank ℂ T.ker := by omega
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  let v : E := ∑ l : Fin (k + 1), w.1 l • bB (idx l)
  have hidx : Function.Injective idx := by
    intro a b hab
    apply Fin.ext
    exact congrArg (fun z : Fin n => z.val) hab
  have hvB (l : Fin (k + 1)) : bB.repr v (idx l) = w.1 l := by
    simp [v, Pi.single_apply, hidx.eq_iff]
  have hv0 : v ≠ 0 := by
    intro hv
    apply hw
    apply Subtype.ext
    funext l
    have hc := hvB l
    rw [hv] at hc
    simpa using hc.symm
  refine ⟨v, hv0, ?_, ?_⟩
  · intro j hji
    let j' : Fin k := ⟨j.val, by
      have : j.val < i.val := hji
      exact this⟩
    have hrow := congrFun (LinearMap.mem_ker.mp w.2) j'
    change Matrix.mulVec M w.1 j' = 0 at hrow
    have heq : bA.repr v j = 0 := by
      rw [bA.repr_apply_apply]
      have hj : j = ⟨j.val, by exact lt_trans hji i.isLt⟩ := by
        apply Fin.ext
        rfl
      rw [hj]
      simpa only [T, M, Matrix.mulVecLin, Matrix.mulVecLin_apply,
        Matrix.mulVecBilin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, v, inner_sum,
        inner_smul_right, mul_comm] using hrow
    exact heq
  · intro j hij
    rw [bB.repr_apply_apply]
    simp only [v, inner_sum, inner_smul_right]
    apply Finset.sum_eq_zero
    intro l hl
    have hne : idx l ≠ j := by
      intro heq
      have hv := congrArg Fin.val heq
      have hlt : i.val < j.val := hij
      dsimp [idx, k] at hv
      omega
    have hne' : j ≠ idx l := Ne.symm hne
    simp [hne']

/-- Internal Courant–Fischer comparison in unnormalised Rayleigh form. The proof
uses a rank–nullity intersection of eigenvector subspaces, not an unsorted root
list estimate. -/
theorem courantFischer_eigenvalue_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (i : Fin n) (c : ℝ)
    (hbound : ∀ v : E, RCLike.re ⟪B v, v⟫_ℂ ≤
      RCLike.re ⟪A v, v⟫_ℂ + c * ‖v‖ ^ 2) :
    hB.eigenvalues hn i ≤ hA.eigenvalues hn i + c := by
  obtain ⟨v, hv0, hvA, hvB⟩ := exists_eigenbasis_intersection hA hB hn i
  have hnorm : 0 < ‖v‖ ^ 2 := by positivity
  have htop := eigenvalue_mul_norm_sq_le hB hn v i hvB
  have hbottom := re_inner_le_eigenvalue_mul_norm_sq hA hn v i hvA
  have hle := hbound v
  have hmain : hB.eigenvalues hn i * ‖v‖ ^ 2 ≤
      (hA.eigenvalues hn i + c) * ‖v‖ ^ 2 := by
    nlinarith
  exact le_of_mul_le_mul_right hmain hnorm

/-- Cauchy–Schwarz with the existing `ℓ²` operator norm. -/
theorem re_inner_toEuclideanLin_le_opNorm {d : ℕ} (D : CMatrix d)
    (v : EuclideanSpace ℂ (Fin d)) :
    RCLike.re ⟪Matrix.toEuclideanLin D v, v⟫_ℂ ≤ ‖D‖ * ‖v‖ ^ 2 := by
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) D
  have hcoe : (T : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) =
      Matrix.toEuclideanLin D := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin D
  have hinner : RCLike.re ⟪Matrix.toEuclideanLin D v, v⟫_ℂ = T.reApplyInnerSelf v := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    change RCLike.re ⟪Matrix.toEuclideanLin D v, v⟫_ℂ =
      RCLike.re ⟪(T : EuclideanSpace ℂ (Fin d) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin d)) v, v⟫_ℂ
    rw [hcoe]
  rw [hinner]
  calc
    T.reApplyInnerSelf v ≤ |T.reApplyInnerSelf v| := le_abs_self _
    _ ≤ ‖(T v : EuclideanSpace ℂ (Fin d))‖ * ‖v‖ := by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := by
      exact mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v)
    _ = ‖D‖ * ‖v‖ ^ 2 := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      ring

private theorem eigenvalues₀_le_of_rayleigh {d : ℕ} {A B : CMatrix d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card (Fin d)))
    (c : ℝ)
    (hbound : ∀ v : EuclideanSpace ℂ (Fin d),
      RCLike.re ⟪Matrix.toEuclideanLin B v, v⟫_ℂ ≤
        RCLike.re ⟪Matrix.toEuclideanLin A v, v⟫_ℂ + c * ‖v‖ ^ 2) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues finrank_euclideanSpace i ≤
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace i + c :=
  courantFischer_eigenvalue_le (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace i c hbound

/-- One-sided sorted Weyl estimate in the existing descending-eigenvalue API. -/
theorem eigenvalue_sub_le_opNorm {d : ℕ} {A B : CMatrix d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin d) :
    hA.eigenvalues i ≤ hB.eigenvalues i + ‖A - B‖ := by
  have h := eigenvalues₀_le_of_rayleigh hB hA
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm i) ‖A - B‖ (by
      intro v
      have hnorm := re_inner_toEuclideanLin_le_opNorm (A - B) v
      simp only [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub] at hnorm
      linarith)
  simpa only [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀] using h

/-- Sorted-eigenvalue Weyl inequality, uniformly over coordinates, used in FKM
arXiv:0905.3697 (4.14)–(4.16). Both sides use Mathlib's descending Hermitian
eigenvalue ordering and the `ℓ²` operator norm. -/
theorem abs_eigenvalue_sub_le_opNorm {d : ℕ} {A B : CMatrix d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin d) :
    |hA.eigenvalues i - hB.eigenvalues i| ≤ ‖A - B‖ := by
  rw [abs_le]
  constructor
  · have h := eigenvalue_sub_le_opNorm hB hA i
    rw [norm_sub_rev] at h
    linarith
  · have h := eigenvalue_sub_le_opNorm hA hB i
    linarith

/-- The Frobenius norm as its explicit square-root sum. This is exactly the
formula of `Matrix.frobenius_norm_def`, kept separate from the operator norm. -/
noncomputable def matrixFrobeniusNorm {d : ℕ} (A : CMatrix d) : ℝ :=
  (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ (1 / 2 : ℝ)

theorem matrixFrobeniusNorm_nonneg {d : ℕ} (A : CMatrix d) :
    0 ≤ matrixFrobeniusNorm A := by
  unfold matrixFrobeniusNorm
  positivity

private theorem matrixFrobeniusNorm_mulVec_le {d : ℕ} (D : CMatrix d) (v : Fin d → ℂ) :
    ‖WithLp.toLp 2 (D *ᵥ v)‖ ≤ matrixFrobeniusNorm D * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (D *ᵥ v)‖ ^ 2 ≤
      (matrixFrobeniusNorm D * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow (i : Fin d) : ‖(D *ᵥ v) i‖ ^ 2 ≤
        (∑ j, ‖D i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
      calc
        ‖(D *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖D i j‖ * ‖v j‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          calc
            ‖(D *ᵥ v) i‖ ≤ ∑ j, ‖D i j * v j‖ := by
              change ‖∑ j, D i j * v j‖ ≤ _
              exact norm_sum_le _ _
            _ = ∑ j, ‖D i j‖ * ‖v j‖ := by simp
        _ ≤ (∑ j, ‖D i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j => ‖D i j‖) (fun j => ‖v j‖)
        _ = (∑ j, ‖D i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ i, ‖(D *ᵥ v) i‖ ^ 2) ≤
          ∑ i, (∑ j, ‖D i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hrow i)
      _ = (∑ i, ∑ j, ‖D i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [← Finset.sum_mul]
      _ = (matrixFrobeniusNorm D * ‖WithLp.toLp 2 v‖) ^ 2 := by
        have hS : 0 ≤ ∑ i, ∑ j, ‖D i j‖ ^ 2 := by positivity
        rw [matrixFrobeniusNorm, ← Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt hS]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (matrixFrobeniusNorm_nonneg D) (norm_nonneg _))).mp hsq

/-- Explicit comparison `‖D‖ₒₚ ≤ ‖D‖_F`; no norm is silently exchanged. -/
theorem opNorm_le_matrixFrobeniusNorm {d : ℕ} (D : CMatrix d) :
    ‖D‖ ≤ matrixFrobeniusNorm D := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (matrixFrobeniusNorm_nonneg D)
  intro v
  exact matrixFrobeniusNorm_mulVec_le D v.ofLp

/-- Sorted Weyl estimate with the explicit operator-norm/Frobenius comparison. -/
theorem abs_eigenvalue_sub_le_matrixFrobeniusNorm {d : ℕ} {A B : CMatrix d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin d) :
    |hA.eigenvalues i - hB.eigenvalues i| ≤ matrixFrobeniusNorm (A - B) :=
  (abs_eigenvalue_sub_le_opNorm hA hB i).trans (opNorm_le_matrixFrobeniusNorm (A - B))

/-- FKM (4.14)–(4.16): `Q = R + E` with Hermitian `R,E`, using the same
 descending eigenvalue convention on both sides. -/
theorem abs_eigenvalue_add_le_opNorm {d : ℕ} {R E : CMatrix d}
    (hR : R.IsHermitian) (_hE : E.IsHermitian) (hQ : (R + E).IsHermitian) (i : Fin d) :
    |hQ.eigenvalues i - hR.eigenvalues i| ≤ ‖E‖ := by
  have h := abs_eigenvalue_sub_le_opNorm hQ hR i
  rw [show R + E - R = E by abel] at h
  exact h

/-- Frobenius form of the applied `Q = R + E` perturbation bound. -/
theorem abs_eigenvalue_add_le_matrixFrobeniusNorm {d : ℕ} {R E : CMatrix d}
    (hR : R.IsHermitian) (_hE : E.IsHermitian) (hQ : (R + E).IsHermitian) (i : Fin d) :
    |hQ.eigenvalues i - hR.eigenvalues i| ≤ matrixFrobeniusNorm E := by
  have h := abs_eigenvalue_sub_le_matrixFrobeniusNorm hQ hR i
  rw [show R + E - R = E by abel] at h
  exact h

end

end Tensorization
