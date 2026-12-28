module

public import Tensorization.Analysis.Loewner.Regularization
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

noncomputable section

namespace Tensorization

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator Topology ContDiff Polynomial
  ContinuousLinearMap
open Filter Set Function MeasureTheory

/-- The continuous first divided difference, with the derivative on the diagonal. -/
def divDiff1 (f : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if t = s then deriv f t else (f t - f s) / (t - s)

/-- The Löwner matrix associated to a finite family of scalars. -/
def loewnerMatrix (f : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => divDiff1 f (x i) (x j)

@[simp] theorem divDiff1_same (f : ℝ → ℝ) (t : ℝ) : divDiff1 f t t = deriv f t := by
  simp [divDiff1]

theorem divDiff1_of_ne (f : ℝ → ℝ) {t s : ℝ} (h : t ≠ s) :
    divDiff1 f t s = (f t - f s) / (t - s) := by
  simp [divDiff1, h]

@[simp] theorem divDiff1_id (t s : ℝ) : divDiff1 id t s = 1 := by
  by_cases h : t = s
  · subst t
    simp
  · rw [divDiff1_of_ne _ h]
    exact div_self (sub_ne_zero.mpr h)

theorem divDiff1_comm (f : ℝ → ℝ) (t s : ℝ) : divDiff1 f t s = divDiff1 f s t := by
  by_cases h : t = s
  · subst t
    rfl
  · rw [divDiff1_of_ne _ h, divDiff1_of_ne _ (Ne.symm h)]
    field_simp
    ring

@[simp] theorem divDiff1_const (c t s : ℝ) : divDiff1 (fun _ => c) t s = 0 := by
  by_cases h : t = s
  · subst t
    simp
  · simp [divDiff1_of_ne _ h]

theorem divDiff1_add (f g : ℝ → ℝ) (t s : ℝ) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) :
    divDiff1 (fun x => f x + g x) t s = divDiff1 f t s + divDiff1 g t s := by
  by_cases h : t = s
  · subst t
    simp only [divDiff1_same]
    change deriv (f + g) s = deriv f s + deriv g s
    exact deriv_add hf hg
  · simp only [divDiff1_of_ne _ h]
    ring

theorem divDiff1_neg (f : ℝ → ℝ) (t s : ℝ) :
    divDiff1 (fun x => -f x) t s = -divDiff1 f t s := by
  by_cases h : t = s
  · subst t
    rw [divDiff1_same, divDiff1_same]
    change deriv (-f) s = -deriv f s
    exact deriv.neg
  · simp only [divDiff1_of_ne _ h]
    ring

theorem divDiff1_pow_two (t s : ℝ) : divDiff1 (fun x : ℝ => x ^ 2) t s = t + s := by
  by_cases h : t = s
  · subst t
    rw [divDiff1_same, deriv_pow_field]
    norm_num
    ring
  · rw [divDiff1_of_ne _ h]
    field_simp
    ring

theorem divDiff1_pow (n : ℕ) (t s : ℝ) :
    divDiff1 (fun x : ℝ => x ^ n) t s = ∑ i ∈ Finset.range n, t ^ i * s ^ (n - 1 - i) := by
  by_cases h : t = s
  · subst t
    rw [divDiff1_same, deriv_pow_field, geom_sum₂_self]
  · rw [divDiff1_of_ne _ h]
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    rw [geom_sum₂_mul]

theorem divDiff1_const_mul (a : ℝ) (f : ℝ → ℝ) (t s : ℝ) (hf : DifferentiableAt ℝ f t) :
    divDiff1 (fun x => a * f x) t s = a * divDiff1 f t s := by
  by_cases h : t = s
  · subst t
    rw [divDiff1_same, divDiff1_same, deriv_const_mul _ hf]
  · simp only [divDiff1_of_ne _ h]
    ring

/-- The derivative of a scalar polynomial evaluated on matrices, in the direction `H`. -/
def matrixPolynomialDeriv {n : ℕ} (p : ℝ[X]) (A H : CMatrix n) : CMatrix n :=
  p.sum fun k a => (a : ℂ) • ∑ i ∈ Finset.range k, A ^ (k.pred - i) * H * A ^ i

theorem hasDerivAt_matrixPolynomial {n : ℕ} (p : ℝ[X]) (A H : CMatrix n) :
    HasDerivAt (fun t : ℝ => Polynomial.aeval (A + t • H) p)
      (matrixPolynomialDeriv p A H) 0 := by
  have hline : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    convert (hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id (0 : ℝ)).smul_const H) using 1
    · funext x
      simp
    · simp
  have hterm (k : ℕ) (a : ℝ) : HasDerivAt
      (fun t : ℝ => algebraMap ℝ (CMatrix n) a * (A + t • H) ^ k)
      ((a : ℂ) • ∑ i ∈ Finset.range k, A ^ (k.pred - i) * H * A ^ i) 0 := by
    have hfull := (hasFDerivAt_pow' (𝕜 := ℂ) k (x := A)).const_mul
      (algebraMap ℝ (CMatrix n) a)
    have hfull' : HasFDerivAt
        (fun X : CMatrix n => algebraMap ℝ (CMatrix n) a * X ^ k)
        (algebraMap ℝ (CMatrix n) a • ∑ i ∈ Finset.range k,
          MulOpposite.op (A ^ i) • A ^ (k.pred - i) • ContinuousLinearMap.id ℂ (CMatrix n))
        (A + (0 : ℝ) • H) := by
      simpa only [zero_smul, add_zero] using hfull
    have hcomp := (hfull'.restrictScalars ℝ).comp_hasDerivAt 0 hline
    convert hcomp using 1 <;> simp [Function.comp_def]
  have hsum := HasDerivAt.fun_sum (u := p.support) (fun k _ => hterm k (p.coeff k))
  convert hsum using 1
  · funext t
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  · rfl

theorem matrixPolynomialDeriv_add {n : ℕ} (p q : ℝ[X]) (A H : CMatrix n) :
    matrixPolynomialDeriv (p + q) A H =
      matrixPolynomialDeriv p A H + matrixPolynomialDeriv q A H := by
  unfold matrixPolynomialDeriv
  rw [Polynomial.sum_add_index]
  · simp
  · intro k a b
    rw [Complex.ofReal_add, add_smul]

theorem matrixPolynomialDeriv_monomial {n : ℕ} (k : ℕ) (a : ℝ) (d : Fin n → ℝ)
    (H : CMatrix n) (i j : Fin n) :
    matrixPolynomialDeriv ((Polynomial.monomial k) a)
        (Matrix.diagonal fun i => (d i : ℂ)) H i j =
      (divDiff1 (fun x : ℝ => a * x ^ k) (d j) (d i) : ℂ) * H i j := by
  rw [matrixPolynomialDeriv, Polynomial.sum_monomial_index _ _ (by simp)]
  rw [divDiff1_const_mul _ _ _ _ (differentiableAt_pow k), divDiff1_pow]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_pow, Pi.pow_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Nat.pred_eq_sub_one, ite_true, eq_comm]
  rw [mul_assoc, Finset.sum_mul]
  apply congrArg (fun z : ℂ => (a : ℂ) * z)
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Polynomial matrix derivatives have the Daleckiĭ–Kreĭn Hadamard form at a diagonal
matrix. The reversed scalar arguments match the power sum; `divDiff1_comm` removes the reversal. -/
theorem matrixPolynomialDeriv_diagonal {n : ℕ} (p : ℝ[X]) (d : Fin n → ℝ)
    (H : CMatrix n) (i j : Fin n) :
    matrixPolynomialDeriv p (Matrix.diagonal fun i => (d i : ℂ)) H i j =
      (divDiff1 (fun x => p.eval x) (d j) (d i) : ℂ) * H i j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [matrixPolynomialDeriv_add]
      simp only [Matrix.add_apply, hp, hq, Polynomial.eval_add]
      rw [divDiff1_add _ _ _ _ (Polynomial.differentiableAt _) (Polynomial.differentiableAt _)]
      simp [Complex.ofReal_add, add_mul]
  | monomial k a =>
      simpa only [Polynomial.eval_monomial] using matrixPolynomialDeriv_monomial k a d H i j

private theorem aeval_unitary_conj {n : ℕ} (U : unitary (CMatrix n)) (p : ℝ[X])
    (A : CMatrix n) :
    Polynomial.aeval ((U : CMatrix n) * A * star U) p =
      (U : CMatrix n) * Polynomial.aeval A p * star U := by
  let φ := (Unitary.conjStarAlgAut ℝ (CMatrix n)) U
  change Polynomial.aeval (φ A) p = φ (Polynomial.aeval A p)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow]
      have hc : φ (algebraMap ℝ (CMatrix n) a) = algebraMap ℝ (CMatrix n) a :=
        φ.toAlgEquiv.commutes a
      rw [hc]

/-- A formal antiderivative of a real polynomial. -/
noncomputable def polynomialPrimitive (p : ℝ[X]) : ℝ[X] :=
  p.sum fun n a => Polynomial.monomial (n + 1) (a / (n + 1))

@[simp] theorem derivative_polynomialPrimitive (p : ℝ[X]) :
    (polynomialPrimitive p).derivative = p := by
  rw [polynomialPrimitive, Polynomial.sum_def, Polynomial.derivative_sum]
  simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel]
  have hterm (n : ℕ) : p.coeff n / (n + 1) * (n + 1 : ℕ) = p.coeff n := by
    field_simp
    norm_num [Nat.cast_add, Nat.cast_one]
  simp_rw [hterm]
  exact Polynomial.sum_monomial_eq p

/-- The primitive normalized to agree with `f` at zero. -/
noncomputable def anchoredPrimitive (f : ℝ → ℝ) (p : ℝ[X]) : ℝ[X] :=
  polynomialPrimitive p + Polynomial.C (f 0 - (polynomialPrimitive p).eval 0)

@[simp] theorem derivative_anchoredPrimitive (f : ℝ → ℝ) (p : ℝ[X]) :
    (anchoredPrimitive f p).derivative = p := by
  simp [anchoredPrimitive]

@[simp] theorem eval_anchoredPrimitive_zero (f : ℝ → ℝ) (p : ℝ[X]) :
    (anchoredPrimitive f p).eval 0 = f 0 := by
  simp [anchoredPrimitive]

/-- The polynomial matrix derivative transforms by the corresponding unitary conjugation. -/
theorem matrixPolynomialDeriv_conj {n : ℕ} (U : unitary (CMatrix n)) (p : ℝ[X])
    (A H : CMatrix n) :
    matrixPolynomialDeriv p ((U : CMatrix n) * A * (star U : CMatrix n)) H =
      (U : CMatrix n) * matrixPolynomialDeriv p A
        ((star U : CMatrix n) * H * (U : CMatrix n)) * (star U : CMatrix n) := by
  let K : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  let E : CMatrix n →L[ℂ] CMatrix n :=
    (ContinuousLinearMap.mulLeftRight ℂ (CMatrix n)) (U : CMatrix n) (star U : CMatrix n)
  have hleft := hasDerivAt_matrixPolynomial p ((U : CMatrix n) * A * (star U : CMatrix n)) H
  have hbase := hasDerivAt_matrixPolynomial p A K
  have hright := (E.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hbase
  have hfun : (fun t : ℝ =>
      Polynomial.aeval ((U : CMatrix n) * A * (star U : CMatrix n) + t • H) p) =
      (fun t : ℝ => E (Polynomial.aeval (A + t • K) p)) := by
    funext t
    have hline : (U : CMatrix n) * A * (star U : CMatrix n) + t • H =
        (U : CMatrix n) * (A + t • K) * (star U : CMatrix n) := by
      dsimp [K]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc,
        Unitary.mul_star_self_of_mem U.property, one_mul]
      rw [mul_assoc H (U : CMatrix n) (star U : CMatrix n),
        Unitary.mul_star_self_of_mem U.property, mul_one]
    rw [hline]
    simpa only [E, ContinuousLinearMap.mulLeftRight_apply, Unitary.coe_star] using
      (aeval_unitary_conj U p (A + t • K))
  rw [hfun] at hleft
  have heq := hleft.unique hright
  change matrixPolynomialDeriv p ((U : CMatrix n) * A * (star U : CMatrix n)) H = E _ at heq
  exact heq

theorem matrixPolynomialDeriv_neg {n : ℕ} (p : ℝ[X]) (A H : CMatrix n) :
    matrixPolynomialDeriv (-p) A H = -matrixPolynomialDeriv p A H := by
  simp only [matrixPolynomialDeriv, Polynomial.sum_def, Polynomial.support_neg,
    Polynomial.coeff_neg, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]

theorem matrixPolynomialDeriv_sub {n : ℕ} (p q : ℝ[X]) (A H : CMatrix n) :
    matrixPolynomialDeriv (p - q) A H =
      matrixPolynomialDeriv p A H - matrixPolynomialDeriv q A H := by
  rw [sub_eq_add_neg, matrixPolynomialDeriv_add, matrixPolynomialDeriv_neg, sub_eq_add_neg]

/-- The operator norm of a matrix is bounded by the square of its dimension times any
entrywise bound. This crude estimate is sufficient for compact-uniform CFC approximation. -/
theorem matrix_norm_le_card_mul {n : ℕ} (A : CMatrix n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j, ‖A i j‖ ≤ M) : ‖A‖ ≤ (n * n : ℕ) * M := by
  have hsingle (i j : Fin n) : ‖Matrix.single i j (A i j)‖ ≤ M := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro x
    conv_lhs => rw [← WithLp.toLp_ofLp 2 x]
    rw [Matrix.toEuclideanCLM_toLp, Matrix.single_mulVec_eq]
    change ‖(A i j * x.ofLp j) •
      (PiLp.single 2 i (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ ≤ M * ‖x‖
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (h i j) (norm_nonneg x))
  rw [Matrix.matrix_eq_sum_single A]
  calc
    ‖∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (A i j)‖ ≤
        ∑ i : Fin n, ‖∑ j : Fin n, Matrix.single i j (A i j)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖Matrix.single i j (A i j)‖ := by
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsingle i j
    _ = (n * n : ℕ) * M := by
      simp [nsmul_eq_mul]
      ring

private theorem matrix_entry_norm_le {n : ℕ} (A : CMatrix n) (i j : Fin n) :
    ‖A i j‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
  have hentry : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A.col j)‖ := by
    simpa only [Matrix.col_apply] using PiLp.norm_apply_le (WithLp.toLp 2 (A.col j)) i
  apply hentry.trans
  have h' : ‖WithLp.toLp 2 (A.col j)‖ ≤
      ‖A‖ * ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin n))‖ := by
    simpa only [WithLp.ofLp_toLp, Matrix.mulVec_single_one,
      PiLp.continuousLinearEquiv_symm_apply] using h
  exact h'.trans (by simp)

theorem divDiff1_eq_integral_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t s : ℝ) :
    divDiff1 f t s = ∫ u in (0 : ℝ)..1, deriv f (s + u * (t - s)) := by
  by_cases h : t = s
  · subst t
    simp
  · have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun v => f (s + v * (t - s)) / (t - s))
          (deriv f (s + u * (t - s))) u := by
      intro u _
      have hline : HasDerivAt (fun v : ℝ => s + v * (t - s)) (t - s) u := by
        simpa only [id_eq, one_mul] using
          ((hasDerivAt_id u).mul_const (t - s)).const_add s
      have hcomp := (hdiff (s + u * (t - s))).hasDerivAt.comp u hline
      have hdiv := hcomp.div_const (t - s)
      simpa only [Function.comp_def, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)] using hdiv
    have hint : IntervalIntegrable (fun u => deriv f (s + u * (t - s))) volume 0 1 :=
      ((hf.continuous_deriv le_rfl).comp (by fun_prop)).intervalIntegrable _ _
    rw [divDiff1_of_ne _ h]
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, zero_mul, add_zero] at hInt
    rw [hInt]
    field_simp
    rw [show s + (t - s) = t by ring]

/-- Continuously differentiable functions have jointly continuous first divided differences. -/
theorem continuous_divDiff1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (uncurry (divDiff1 f)) := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q => deriv f (q.1.2 + q.2 * (q.1.1 - q.1.2))
  have hF : ContDiff ℝ 0 F := by
    rw [contDiff_zero]
    exact (hf.continuous_deriv le_rfl).comp (by fun_prop)
  have hI := hF.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1) (μ := volume)
  apply hI.continuous.congr
  intro p
  exact (divDiff1_eq_integral_deriv hf p.1 p.2).symm

private theorem contDiff_polynomial_eval (p : ℝ[X]) : ContDiff ℝ 1 (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a =>
      simp only [Polynomial.eval_monomial]
      fun_prop

private theorem contDiff_two_polynomial_eval (p : ℝ[X]) : ContDiff ℝ 2 (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a =>
      simp only [Polynomial.eval_monomial]
      fun_prop

/-- On a convex set, a polynomial's divided differences are bounded by any uniform
bound on its derivative. -/
theorem abs_divDiff1_polynomial_le (p : ℝ[X]) {K : Set ℝ} (hK : Convex ℝ K) {M : ℝ}
    (hM : ∀ x ∈ K, ‖p.derivative.eval x‖ ≤ M) {t s : ℝ} (ht : t ∈ K) (hs : s ∈ K) :
    ‖divDiff1 (fun x => p.eval x) t s‖ ≤ M := by
  have hp : ContDiff ℝ 1 (fun x => p.eval x) := contDiff_polynomial_eval p
  have hderiv (x : ℝ) : deriv (fun y => p.eval y) x = p.derivative.eval x :=
    (Polynomial.hasDerivAt p x).deriv
  rw [divDiff1_eq_integral_deriv hp]
  simp_rw [hderiv]
  calc
    ‖∫ u in (0 : ℝ)..1, p.derivative.eval (s + u * (t - s))‖ ≤ M * |1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
        have hu01 : u ∈ Icc (0 : ℝ) 1 := by
          have hu' := uIoc_subset_uIcc hu
          rwa [uIcc_of_le zero_le_one] at hu'
        apply hM
        convert hK hs ht (sub_nonneg.mpr hu01.2) hu01.1 (by ring) using 1 ; ring_nf)
    _ = M := by ring

set_option maxHeartbeats 800000 in
/-- A uniform derivative bound controls the matrix polynomial derivative in every
Hermitian direction. The dimension-squared factor is an explicit finite-dimensional artifact. -/
theorem norm_matrixPolynomialDeriv_le {n : ℕ} (p : ℝ[X]) {K : Set ℝ} (hK : Convex ℝ K)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ K, ‖p.derivative.eval x‖ ≤ M)
    {A : CMatrix n} (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ K) (H : CMatrix n) :
    ‖matrixPolynomialDeriv p A H‖ ≤ (n * n : ℕ) * (M * ‖H‖) := by
  have hdiag (d : Fin n → ℝ) (hd : ∀ i, d i ∈ K) (D : CMatrix n) :
      ‖matrixPolynomialDeriv p (Matrix.diagonal fun i => (d i : ℂ)) D‖ ≤
        (n * n : ℕ) * (M * ‖D‖) := by
    refine matrix_norm_le_card_mul (n := n)
      (A := matrixPolynomialDeriv p (Matrix.diagonal fun i => (d i : ℂ)) D)
      (M := M * ‖D‖) (mul_nonneg hM0 (norm_nonneg _)) ?_
    intro i j
    rw [matrixPolynomialDeriv_diagonal]
    have hdiv := abs_divDiff1_polynomial_le p hK hM (hd j) (hd i)
    simp only [norm_mul, Complex.norm_real]
    exact mul_le_mul hdiv (matrix_entry_norm_le D i j) (norm_nonneg _) hM0
  let U := hA.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)
  let H' : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  have hAeq : A = (U : CMatrix n) * D * (star U : CMatrix n) := by
    change A = ((Unitary.conjStarAlgAut ℂ (CMatrix n)) U) D
    exact hA.spectral_theorem
  have hH' : ‖H'‖ = ‖H‖ := by
    dsimp [H']
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [hAeq, matrixPolynomialDeriv_conj, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  change ‖matrixPolynomialDeriv p D H'‖ ≤ _
  rw [← hH']
  exact hdiag hA.eigenvalues (fun i => hspec (hA.eigenvalues_mem_spectrum_real i)) H'

/-- The continuous second divided difference, written as a parametric integral so that
coincident arguments require no special case. For `C²` functions it agrees with the
usual recurrence and has value `f''(t) / 2` on the full diagonal. -/
def divDiff2 (f : ℝ → ℝ) (t s r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u * divDiff1 (deriv f)
    (s + u * (t - s)) (s + u * (r - s))

@[simp] theorem divDiff2_same (f : ℝ → ℝ) (t : ℝ) :
    divDiff2 f t t t = deriv (deriv f) t / 2 := by
  simp only [divDiff2, sub_self, mul_zero, add_zero, divDiff1_same]
  rw [intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

private theorem contDiff_one_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 f :=
  hf.of_le (by norm_num)

private theorem contDiff_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  simpa only [show (2 : ℕ∞) = 1 + 1 by norm_num] using hf.deriv'

/-- Hansen's recurrence for the second divided difference. -/
theorem divDiff2_of_ne {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {t s r : ℝ} (h : t ≠ r) :
    divDiff2 f t s r = (divDiff1 f t s - divDiff1 f r s) / (t - r) := by
  let a : ℝ → ℝ := fun u => s + u * (t - s)
  let b : ℝ → ℝ := fun u => s + u * (r - s)
  have hcont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  have hpoint (u : ℝ) : u * divDiff1 (deriv f) (a u) (b u) =
      (deriv f (a u) - deriv f (b u)) / (t - r) := by
    by_cases hu : u = 0
    · simp [hu, a, b]
    · have hab : a u ≠ b u := by
        intro heq
        apply hu
        have : u * (t - r) = 0 := by
          dsimp [a, b] at heq
          linear_combination heq
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h)
      rw [divDiff1_of_ne _ hab]
      have hsub : a u - b u = u * (t - r) := by
        dsimp [a, b]
        ring
      rw [hsub]
      field_simp
  rw [divDiff2]
  change (∫ u in (0 : ℝ)..1, u * divDiff1 (deriv f) (a u) (b u)) = _
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ => hpoint u)]
  simp only [div_eq_mul_inv]
  have hInta : IntervalIntegrable (fun u => deriv f (a u)) volume 0 1 :=
    (hcont.comp ha).intervalIntegrable _ _
  have hIntb : IntervalIntegrable (fun u => deriv f (b u)) volume 0 1 :=
    (hcont.comp hb).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hInta hIntb]
  change ((∫ u in (0 : ℝ)..1, deriv f (a u)) -
    (∫ u in (0 : ℝ)..1, deriv f (b u))) * (t - r)⁻¹ = _
  rw [show (∫ u in (0 : ℝ)..1, deriv f (a u)) = divDiff1 f t s from
      (divDiff1_eq_integral_deriv (contDiff_one_of_two hf) t s).symm,
    show (∫ u in (0 : ℝ)..1, deriv f (b u)) = divDiff1 f r s from
      (divDiff1_eq_integral_deriv (contDiff_one_of_two hf) r s).symm]

/-- At a repeated outer argument, the second divided difference is the derivative of
the first divided difference in its first argument. -/
theorem divDiff2_eq_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t s : ℝ) :
    divDiff2 f t s t = deriv (fun x => divDiff1 f x s) t := by
  let F : ℝ → ℝ → ℝ := fun x u => deriv f (s + u * (x - s))
  have hF : ContDiff ℝ 1 (uncurry F) := by
    exact (contDiff_deriv_of_two hf).comp (by fun_prop)
  have hInt := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := fun x u => F x u) (x₀ := t) (u := Set.univ) (a := (0 : ℝ)) (b := 1)
    (μ := volume) (isOpen_univ.mem_nhds (Set.mem_univ t))
    (hF.contDiffOn.mono (Set.subset_univ _))
  have hfun : (fun x => ∫ u in (0 : ℝ)..1, F x u) = (fun x => divDiff1 f x s) := by
    funext x
    exact (divDiff1_eq_integral_deriv (contDiff_one_of_two hf) x s).symm
  rw [hfun] at hInt
  have hout := hInt.hasDerivAt
  have hpoint (u : ℝ) : fderiv ℝ (fun x => F x u) t 1 =
      u * deriv (deriv f) (s + u * (t - s)) := by
    have hline : HasDerivAt (fun x : ℝ => s + u * (x - s)) u t := by
      convert ((hasDerivAt_id t).sub_const s).const_mul u |>.const_add s using 1 <;> simp
    have hcomp := (hf.differentiable_deriv_two (s + u * (t - s))).hasDerivAt.comp t hline
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hcomp.hasFDerivAt.fderiv
    simpa only [F, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm, mul_one] using heq
  have hFswap : ContDiff ℝ 1 (uncurry (fun u x => F x u)) :=
    (contDiff_deriv_of_two hf).comp (by fun_prop)
  have hφsmooth : ContDiff ℝ 0 (fun u => fderiv ℝ (fun x => F x u) t) :=
    hFswap.fderiv (n := 0) (g := fun _ : ℝ => t) contDiff_const (by norm_num)
  have hφint : IntervalIntegrable (fun u => fderiv ℝ (fun x => F x u) t) volume 0 1 :=
    hφsmooth.continuous.intervalIntegrable _ _
  have houtDeriv : deriv (fun x => divDiff1 f x s) t =
      ∫ u in (0 : ℝ)..1, fderiv ℝ (fun x => F x u) t 1 := by
    rw [hout.deriv, ContinuousLinearMap.intervalIntegral_apply hφint]
  calc
    divDiff2 f t s t = ∫ u in (0 : ℝ)..1, u * deriv (deriv f) (s + u * (t - s)) := by
      rw [divDiff2]
      simp only [divDiff1_same]
    _ = ∫ u in (0 : ℝ)..1, fderiv ℝ (fun x => F x u) t 1 :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ => (hpoint u).symm)
    _ = deriv (fun x => divDiff1 f x s) t := houtDeriv.symm

/-- The second divided difference of a `C²` function is jointly continuous. -/
theorem continuous_divDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (uncurry (uncurry (divDiff2 f))) := by
  let F : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun q => q.2 * divDiff1 (deriv f)
    (q.1.1.2 + q.2 * (q.1.1.1 - q.1.1.2))
    (q.1.1.2 + q.2 * (q.1.2 - q.1.1.2))
  have hF : ContDiff ℝ 0 F := by
    rw [contDiff_zero]
    have harg : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        (q.1.1.2 + q.2 * (q.1.1.1 - q.1.1.2),
          q.1.1.2 + q.2 * (q.1.2 - q.1.1.2))) := by fun_prop
    exact continuous_snd.mul ((continuous_divDiff1 (contDiff_deriv_of_two hf)).comp harg)
  have hI := hF.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1) (μ := volume)
  apply hI.continuous.congr
  intro p
  rfl

/-- The quadratic second divided difference is identically one, including every diagonal. -/
theorem divDiff2_pow_two (t s r : ℝ) : divDiff2 (fun x : ℝ => x ^ 2) t s r = 1 := by
  rw [divDiff2]
  have hderiv : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    rw [deriv_pow_field]
    norm_num
  rw [hderiv]
  have hpoint (u : ℝ) : u * divDiff1 (fun x : ℝ => 2 * x)
      (s + u * (t - s)) (s + u * (r - s)) = 2 * u := by
    by_cases h : s + u * (t - s) = s + u * (r - s)
    · rw [← h, divDiff1_same]
      simp
      ring
    · rw [divDiff1_of_ne _ h]
      field_simp
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ => hpoint u),
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

theorem divDiff2_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (t s r : ℝ) :
    divDiff2 (fun x => f x + g x) t s r = divDiff2 f t s r + divDiff2 g t s r := by
  have hderiv : deriv (fun x => f x + g x) = fun x => deriv f x + deriv g x := by
    funext x
    exact deriv_add (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)
  rw [divDiff2, divDiff2, divDiff2, hderiv]
  have hIntf : IntervalIntegrable (fun u => u * divDiff1 (deriv f)
      (s + u * (t - s)) (s + u * (r - s))) volume 0 1 := by
    have harg : Continuous (fun u : ℝ => (s + u * (t - s), s + u * (r - s))) := by fun_prop
    exact (continuous_id.mul
      ((continuous_divDiff1 (contDiff_deriv_of_two hf)).comp harg)).intervalIntegrable _ _
  have hIntg : IntervalIntegrable (fun u => u * divDiff1 (deriv g)
      (s + u * (t - s)) (s + u * (r - s))) volume 0 1 := by
    have harg : Continuous (fun u : ℝ => (s + u * (t - s), s + u * (r - s))) := by fun_prop
    exact (continuous_id.mul
      ((continuous_divDiff1 (contDiff_deriv_of_two hg)).comp harg)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hIntf hIntg]
  apply intervalIntegral.integral_congr_ae
  apply Eventually.of_forall
  intro u _
  rw [divDiff1_add (deriv f) (deriv g) _ _
    ((contDiff_deriv_of_two hf).differentiable (by norm_num) _)
    ((contDiff_deriv_of_two hg).differentiable (by norm_num) _)]
  ring

theorem divDiff2_const_mul (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t s r : ℝ) :
    divDiff2 (fun x => a * f x) t s r = a * divDiff2 f t s r := by
  have hderiv : deriv (fun x => a * f x) = fun x => a * deriv f x := by
    funext x
    exact deriv_const_mul _ (hf.differentiable (by norm_num) x)
  rw [divDiff2, divDiff2, hderiv, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  apply Eventually.of_forall
  intro u _
  rw [divDiff1_const_mul a (deriv f) _ _
    ((contDiff_deriv_of_two hf).differentiable (by norm_num) _)]
  ring

private theorem divDiff2_swap_left_of_distinct {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {t s r : ℝ} (hts : t ≠ s) (htr : t ≠ r) (hsr : s ≠ r) :
    divDiff2 f t s r = divDiff2 f s t r := by
  rw [divDiff2_of_ne hf htr, divDiff2_of_ne hf hsr]
  rw [divDiff1_of_ne _ hts, divDiff1_of_ne _ (Ne.symm hsr),
    divDiff1_of_ne _ (Ne.symm hts), divDiff1_of_ne _ (Ne.symm htr)]
  field_simp
  ring

private theorem divDiff2_swap_right_of_distinct {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {t s r : ℝ} (hts : t ≠ s) (htr : t ≠ r) (hsr : s ≠ r) :
    divDiff2 f t s r = divDiff2 f t r s := by
  rw [divDiff2_of_ne hf htr, divDiff2_of_ne hf hts]
  rw [divDiff1_of_ne _ hts, divDiff1_of_ne _ (Ne.symm hsr),
    divDiff1_of_ne _ htr, divDiff1_of_ne _ hsr]
  field_simp
  ring

private theorem continuous_triple_limit_eq {F G : (ℝ × ℝ) × ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) {y : ℕ → (ℝ × ℝ) × ℝ}
    {p : (ℝ × ℝ) × ℝ} (hy : Tendsto y atTop (𝓝 p))
    (h : ∀ᶠ k in atTop, F (y k) = G (y k)) : F p = G p := by
  apply tendsto_nhds_unique (hF.continuousAt.tendsto.comp hy)
  exact (hG.continuousAt.tendsto.comp hy).congr' (h.mono fun _ h => h.symm)

private theorem divDiff2_swap_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t s r : ℝ) :
    divDiff2 f t s r = divDiff2 f s t r := by
  let δ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos : ∀ k, 0 < δ k := by intro k; dsimp [δ]; positivity
  have hpair : ∀ {a b c d : ℝ}, c ≠ d → ∀ᶠ k in atTop,
      a + c * δ k ≠ b + d * δ k := by
    intro a b c d hcd
    by_cases hab : a = b
    · subst b
      apply Eventually.of_forall
      intro k hk
      have hzero : (c - d) * δ k = 0 := by linarith
      exact hcd (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (hδpos k).ne'))
    · have hlim : Tendsto (fun k => (a + c * δ k) - (b + d * δ k)) atTop (𝓝 (a - b)) := by
        convert (tendsto_const_nhds.add (hδ.const_mul c)).sub
          (tendsto_const_nhds.add (hδ.const_mul d)) using 1 ; ring_nf
      exact (hlim.eventually_ne (sub_ne_zero.mpr hab)).mono (fun k hk => sub_ne_zero.mp hk)
  let y : ℕ → (ℝ × ℝ) × ℝ := fun k => ((t + δ k, s + 2 * δ k), r + 3 * δ k)
  have hy : Tendsto y atTop (𝓝 ((t, s), r)) := by
    have h1 : Tendsto (fun k => t + δ k) atTop (𝓝 t) := by simpa using tendsto_const_nhds.add hδ
    have h2 : Tendsto (fun k => s + 2 * δ k) atTop (𝓝 s) := by
      simpa using tendsto_const_nhds.add (hδ.const_mul 2)
    have h3 : Tendsto (fun k => r + 3 * δ k) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add (hδ.const_mul 3)
    change Tendsto (fun k => ((t + δ k, s + 2 * δ k), r + 3 * δ k)) atTop (𝓝 ((t, s), r))
    simp only [nhds_prod_eq]
    exact (h1.prodMk h2).prodMk h3
  have hne : ∀ᶠ k in atTop, t + δ k ≠ s + 2 * δ k ∧
      t + δ k ≠ r + 3 * δ k ∧ s + 2 * δ k ≠ r + 3 * δ k := by
    simpa only [one_mul] using (hpair (a := t) (b := s) (by norm_num : (1 : ℝ) ≠ 2)).and
      ((hpair (a := t) (b := r) (by norm_num : (1 : ℝ) ≠ 3)).and
        (hpair (a := s) (b := r) (by norm_num : (2 : ℝ) ≠ 3)))
  apply continuous_triple_limit_eq (continuous_divDiff2 hf)
    ((continuous_divDiff2 hf).comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ((p.1.2, p.1.1), p.2)))) hy
  exact hne.mono (fun k hk => divDiff2_swap_left_of_distinct hf hk.1 hk.2.1 hk.2.2)

private theorem divDiff2_swap_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t s r : ℝ) :
    divDiff2 f t s r = divDiff2 f t r s := by
  let δ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos : ∀ k, 0 < δ k := by intro k; dsimp [δ]; positivity
  have hpair : ∀ {a b c d : ℝ}, c ≠ d → ∀ᶠ k in atTop,
      a + c * δ k ≠ b + d * δ k := by
    intro a b c d hcd
    by_cases hab : a = b
    · subst b
      apply Eventually.of_forall
      intro k hk
      have hzero : (c - d) * δ k = 0 := by linarith
      exact hcd (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (hδpos k).ne'))
    · have hlim : Tendsto (fun k => (a + c * δ k) - (b + d * δ k)) atTop (𝓝 (a - b)) := by
        convert (tendsto_const_nhds.add (hδ.const_mul c)).sub
          (tendsto_const_nhds.add (hδ.const_mul d)) using 1 ; ring_nf
      exact (hlim.eventually_ne (sub_ne_zero.mpr hab)).mono (fun k hk => sub_ne_zero.mp hk)
  let y : ℕ → (ℝ × ℝ) × ℝ := fun k => ((t + δ k, s + 2 * δ k), r + 3 * δ k)
  have hy : Tendsto y atTop (𝓝 ((t, s), r)) := by
    have h1 : Tendsto (fun k => t + δ k) atTop (𝓝 t) := by simpa using tendsto_const_nhds.add hδ
    have h2 : Tendsto (fun k => s + 2 * δ k) atTop (𝓝 s) := by
      simpa using tendsto_const_nhds.add (hδ.const_mul 2)
    have h3 : Tendsto (fun k => r + 3 * δ k) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add (hδ.const_mul 3)
    change Tendsto (fun k => ((t + δ k, s + 2 * δ k), r + 3 * δ k)) atTop (𝓝 ((t, s), r))
    simp only [nhds_prod_eq]
    exact (h1.prodMk h2).prodMk h3
  have hne : ∀ᶠ k in atTop, t + δ k ≠ s + 2 * δ k ∧
      t + δ k ≠ r + 3 * δ k ∧ s + 2 * δ k ≠ r + 3 * δ k := by
    simpa only [one_mul] using (hpair (a := t) (b := s) (by norm_num : (1 : ℝ) ≠ 2)).and
      ((hpair (a := t) (b := r) (by norm_num : (1 : ℝ) ≠ 3)).and
        (hpair (a := s) (b := r) (by norm_num : (2 : ℝ) ≠ 3)))
  apply continuous_triple_limit_eq (continuous_divDiff2 hf)
    ((continuous_divDiff2 hf).comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ((p.1.1, p.2), p.1.2)))) hy
  exact hne.mono (fun k hk => divDiff2_swap_right_of_distinct hf hk.1 hk.2.1 hk.2.2)

/-- The complete homogeneous sum `∑ a+b+c=m-2, t^a*s^b*r^c`, arranged so that
its degree recurrence is a finite-sum calculation. -/
def powTripleSum (m : ℕ) (t s r : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (m - 1), t ^ a *
    ∑ b ∈ Finset.range (m - 1 - a), s ^ b * r ^ (m - 2 - a - b)

/-- Splitting off the largest outer exponent gives the complete-homogeneous recurrence. -/
theorem powTripleSum_add_two (m : ℕ) (t s r : ℝ) :
    powTripleSum (m + 2) t s r = r * powTripleSum (m + 1) t s r +
      ∑ a ∈ Finset.range (m + 1), t ^ a * s ^ (m - a) := by
  simp only [powTripleSum]
  have h₁ : m + 2 - 1 = m + 1 := by omega
  have h₂ : m + 2 - 2 = m := by omega
  have h₃ : m + 1 - 1 = m := by omega
  have h₄ : m + 1 - 2 = m - 1 := by omega
  simp only [h₁, h₂, h₃, h₄]
  rw [Finset.sum_range_succ]
  have hlast : t ^ m * ∑ b ∈ Finset.range (m + 1 - m),
      s ^ b * r ^ (m - m - b) = t ^ m := by simp
  rw [hlast, (Commute.all t s).geom_sum₂_succ_eq]
  have hsum :
      (∑ a ∈ Finset.range m, t ^ a *
        ∑ b ∈ Finset.range (m + 1 - a), s ^ b * r ^ (m - a - b)) =
        (∑ a ∈ Finset.range m, t ^ a * s ^ (m - a)) +
          r * ∑ a ∈ Finset.range m, t ^ a *
            ∑ b ∈ Finset.range (m - a), s ^ b * r ^ (m - 1 - a - b) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    rw [show m + 1 - a = (m - a) + 1 by omega,
      (Commute.all s r).geom_sum₂_succ_eq]
    ring_nf
    apply congrArg (fun z : ℝ => t ^ a * s ^ (m - a) + z)
    apply congrArg (fun z : ℝ => t ^ a * r * z)
    apply Finset.sum_congr rfl
    intro x hx
    congr 2
    omega
  have hgeom : (∑ a ∈ Finset.range m, t ^ a * s ^ (m - a)) =
      s * ∑ a ∈ Finset.range m, t ^ a * s ^ (m - 1 - a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    rw [show m - a = (m - 1 - a) + 1 by omega, pow_succ]
    ring
  rw [hsum, hgeom]
  ring

private theorem powTripleSum_mul_sub (m : ℕ) (t s r : ℝ) :
    (t - r) * powTripleSum (m + 2) t s r =
      (∑ a ∈ Finset.range (m + 2), t ^ a * s ^ (m + 1 - a)) -
        ∑ a ∈ Finset.range (m + 2), r ^ a * s ^ (m + 1 - a) := by
  induction m with
  | zero => simp [powTripleSum, Finset.sum_range_succ]
  | succ m ih =>
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at *
      have ih' : (t - r) * powTripleSum (m + 1 + 1) t s r =
          (∑ a ∈ Finset.range (m + 1 + 1), t ^ a * s ^ (m + 1 - a)) -
            ∑ a ∈ Finset.range (m + 1 + 1), r ^ a * s ^ (m + 1 - a) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih
      rw [powTripleSum_add_two, mul_add]
      rw [show (t - r) * (r * powTripleSum (m + 1 + 1) t s r) =
        r * ((t - r) * powTripleSum (m + 1 + 1) t s r) by ring, ih']
      have hG (x y : ℝ) :
          (∑ a ∈ Finset.range (m + 2 + 1), x ^ a * y ^ (m + 2 - a)) =
            y ^ (m + 2) + x * ∑ a ∈ Finset.range (m + 2), x ^ a * y ^ (m + 1 - a) := by
        calc
          _ = ∑ a ∈ Finset.range (m + 2 + 1), y ^ a * x ^ (m + 2 - a) :=
            geom_sum₂_comm x y _
          _ = y ^ (m + 2) + x * ∑ a ∈ Finset.range (m + 2), y ^ a * x ^ (m + 1 - a) :=
            (Commute.all y x).geom_sum₂_succ_eq
          _ = _ := by
            apply congrArg (fun z : ℝ => y ^ (m + 2) + x * z)
            simpa only [show m + 2 - 1 = m + 1 by omega] using
              (geom_sum₂_comm y x (m + 2))
      simp only [Nat.add_comm, Nat.add_left_comm] at hG ⊢
      rw [hG, hG]
      ring

private theorem divDiff2_pow_of_ne (m : ℕ) {t s r : ℝ} (h : t ≠ r) :
    divDiff2 (fun x : ℝ => x ^ m) t s r = powTripleSum m t s r := by
  cases m with
  | zero =>
      rw [divDiff2_of_ne (f := fun x : ℝ => x ^ 0) (by fun_prop) h]
      simp [powTripleSum]
  | succ m =>
      cases m with
      | zero =>
          simp only [Nat.zero_add]
          rw [divDiff2_of_ne (f := fun x : ℝ => x ^ 1) (by fun_prop) h]
          simp only [divDiff1]
          split_ifs <;> simp [powTripleSum] <;> field_simp <;> ring_nf
          all_goals exact Or.inl trivial
      | succ m =>
          rw [divDiff2_of_ne (by fun_prop) h, divDiff1_pow, divDiff1_pow]
          apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
          rw [mul_comm (powTripleSum (m + 1 + 1) t s r) (t - r)]
          exact (powTripleSum_mul_sub m t s r).symm

/-- The second divided difference of every monomial is the complete homogeneous sum. -/
theorem divDiff2_pow (m : ℕ) (t s r : ℝ) :
    divDiff2 (fun x : ℝ => x ^ m) t s r = powTripleSum m t s r := by
  let δ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos : ∀ k, 0 < δ k := by intro k; dsimp [δ]; positivity
  let y : ℕ → (ℝ × ℝ) × ℝ := fun k => ((t + δ k, s), r + 2 * δ k)
  have hy : Tendsto y atTop (𝓝 ((t, s), r)) := by
    have hleft : Tendsto (fun k => t + δ k) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add hδ
    have hright : Tendsto (fun k => r + 2 * δ k) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add (hδ.const_mul 2)
    change Tendsto (fun k => ((t + δ k, s), r + 2 * δ k)) atTop (𝓝 ((t, s), r))
    simp only [nhds_prod_eq]
    exact (hleft.prodMk tendsto_const_nhds).prodMk hright
  have hne : ∀ᶠ k in atTop, t + δ k ≠ r + 2 * δ k := by
    by_cases htr : t = r
    · subst r
      apply Eventually.of_forall
      intro k hk
      have : δ k = 0 := by linarith
      exact (hδpos k).ne' this
    · have hdiff : Tendsto (fun k => (t + δ k) - (r + 2 * δ k)) atTop (𝓝 (t - r)) := by
        convert (tendsto_const_nhds.add hδ).sub
          (tendsto_const_nhds.add (hδ.const_mul 2)) using 1 ; simp
      exact (hdiff.eventually_ne (sub_ne_zero.mpr htr)).mono (fun k hk => sub_ne_zero.mp hk)
  have hcont1 : Continuous (uncurry (uncurry (divDiff2 (fun x : ℝ => x ^ m)))) :=
    continuous_divDiff2 (by fun_prop)
  have hcont2 : Continuous (uncurry (uncurry (powTripleSum m))) := by
    unfold powTripleSum
    fun_prop
  have hlim1 := hcont1.continuousAt.tendsto.comp hy
  have hlim2 := hcont2.continuousAt.tendsto.comp hy
  apply tendsto_nhds_unique hlim1
  apply hlim2.congr'
  exact hne.mono (fun k hk => (divDiff2_pow_of_ne m hk).symm)

/-- Cyclic symmetry of the complete homogeneous sum, inherited from second divided differences. -/
theorem powTripleSum_cyclic (m : ℕ) (t s r : ℝ) :
    powTripleSum m t s r = powTripleSum m r t s := by
  rw [← divDiff2_pow, ← divDiff2_pow]
  exact (divDiff2_swap_right (by fun_prop) _ _ _).trans
    (divDiff2_swap_left (by fun_prop) _ _ _)

/-- A uniform second-derivative bound controls the second divided difference with factor `1/2`. -/
theorem abs_divDiff2_polynomial_le (p : ℝ[X]) {K : Set ℝ} (hK : Convex ℝ K) {M : ℝ}
    (hM : ∀ x ∈ K, ‖p.derivative.derivative.eval x‖ ≤ M) {t s r : ℝ}
    (ht : t ∈ K) (hs : s ∈ K) (hr : r ∈ K) :
    ‖divDiff2 (fun x => p.eval x) t s r‖ ≤ M / 2 := by
  have hderiv (x : ℝ) : deriv (fun y => p.eval y) x = p.derivative.eval x :=
    (Polynomial.hasDerivAt p x).deriv
  rw [divDiff2]
  have hfun : deriv (fun y => p.eval y) = fun x => p.derivative.eval x := funext hderiv
  rw [hfun]
  calc
    ‖∫ u in (0 : ℝ)..1, u * divDiff1 (fun x => p.derivative.eval x)
        (s + u * (t - s)) (s + u * (r - s))‖ ≤
        ∫ u in (0 : ℝ)..1, u * M := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
        ((by fun_prop : Continuous (fun u : ℝ => u * M)).intervalIntegrable _ _)
      apply Eventually.of_forall
      intro u hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have harg1 : s + u * (t - s) ∈ K := by
        convert hK hs ht (sub_nonneg.mpr hu01.2) hu01.1 (by ring) using 1 ; ring_nf
      have harg2 : s + u * (r - s) ∈ K := by
        convert hK hs hr (sub_nonneg.mpr hu01.2) hu01.1 (by ring) using 1 ; ring_nf
      have hdiv := abs_divDiff1_polynomial_le p.derivative hK hM harg1 harg2
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hu01.1]
      exact mul_le_mul_of_nonneg_left hdiv hu01.1
    _ = M / 2 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
      ring

/-- The second derivative of one summand in the noncommutative power derivative. -/
def powSecondTerm (m i : ℕ) (A H : CMatrix n) : CMatrix n :=
  (∑ j ∈ Finset.range (m - 1 - i), A ^ (m - 1 - i - 1 - j) * H * A ^ j) * H * A ^ i +
    A ^ (m - 1 - i) * H * ∑ j ∈ Finset.range i, A ^ (i - 1 - j) * H * A ^ j

/-- The second derivative of `A ↦ A^m` in the same direction twice. -/
def powSecondMatrix (m : ℕ) (A H : CMatrix n) : CMatrix n :=
  ∑ i ∈ Finset.range m, powSecondTerm m i A H

private theorem hasDerivAt_pow_line_complex {n : ℕ} (m : ℕ) (A H : CMatrix n) :
    HasDerivAt (fun z : ℂ => (A + z • H) ^ m)
      (∑ i ∈ Finset.range m, A ^ (m.pred - i) * H * A ^ i) 0 := by
  have hline : HasDerivAt (fun z : ℂ => A + z • H) H 0 := by
    convert (hasDerivAt_const (0 : ℂ) A).add ((hasDerivAt_id (0 : ℂ)).smul_const H) using 1
    · funext z
      simp
    · simp
  have hfull := hasFDerivAt_pow' (𝕜 := ℂ) m (x := A)
  have hfull' : HasFDerivAt (fun X : CMatrix n => X ^ m)
      (∑ i ∈ Finset.range m, MulOpposite.op (A ^ i) • A ^ (m.pred - i) •
        ContinuousLinearMap.id ℂ (CMatrix n)) (A + (0 : ℂ) • H) := by
    simpa only [zero_smul, add_zero] using hfull
  have hcomp := hfull'.comp_hasDerivAt 0 hline
  convert hcomp using 1 <;> simp [Function.comp_def]

private theorem hasDerivAt_powSecondMatrix {n : ℕ} (m : ℕ) (A H : CMatrix n) :
    HasDerivAt (fun z : ℂ => matrixPolynomialDeriv ((Polynomial.monomial m) (1 : ℝ))
      (A + z • H) H) (powSecondMatrix m A H) 0 := by
  have hterm (i : ℕ) : HasDerivAt
      (fun z : ℂ => (A + z • H) ^ (m - 1 - i) * H * (A + z • H) ^ i)
      (powSecondTerm m i A H) 0 := by
    have hleft := (hasDerivAt_pow_line_complex (m - 1 - i) A H).mul_const H
    have hright := hasDerivAt_pow_line_complex i A H
    have hmul := hleft.mul hright
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp hmul a) b
    simpa [powSecondTerm, Matrix.mul_apply, Nat.pred_eq_sub_one] using he
  have hsum := HasDerivAt.fun_sum (u := Finset.range m) (fun i _ => hterm i)
  rw [powSecondMatrix]
  convert hsum using 1
  · funext z
    rw [matrixPolynomialDeriv, Polynomial.sum_monomial_index _ _ (by simp)]
    simp only [Complex.ofReal_one, one_smul, Nat.pred_eq_sub_one]

/-- The second derivative of a polynomial CFC line, with both directions equal to `H`. -/
def matrixPolynomialSecondDeriv {n : ℕ} (p : ℝ[X]) (A H : CMatrix n) : CMatrix n :=
  p.sum fun k a => (a : ℂ) • powSecondMatrix k A H

theorem matrixPolynomialSecondDeriv_add {n : ℕ} (p q : ℝ[X]) (A H : CMatrix n) :
    matrixPolynomialSecondDeriv (p + q) A H =
      matrixPolynomialSecondDeriv p A H + matrixPolynomialSecondDeriv q A H := by
  unfold matrixPolynomialSecondDeriv
  rw [Polynomial.sum_add_index]
  · simp
  · intro k a b
    rw [Complex.ofReal_add, add_smul]

theorem matrixPolynomialSecondDeriv_neg {n : ℕ} (p : ℝ[X]) (A H : CMatrix n) :
    matrixPolynomialSecondDeriv (-p) A H = -matrixPolynomialSecondDeriv p A H := by
  simp only [matrixPolynomialSecondDeriv, Polynomial.sum_def, Polynomial.support_neg,
    Polynomial.coeff_neg, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]

theorem matrixPolynomialSecondDeriv_sub {n : ℕ} (p q : ℝ[X]) (A H : CMatrix n) :
    matrixPolynomialSecondDeriv (p - q) A H =
      matrixPolynomialSecondDeriv p A H - matrixPolynomialSecondDeriv q A H := by
  rw [sub_eq_add_neg, matrixPolynomialSecondDeriv_add, matrixPolynomialSecondDeriv_neg,
    sub_eq_add_neg]

theorem hasDerivAt_matrixPolynomialDeriv {n : ℕ} (p : ℝ[X]) (A H : CMatrix n) :
    HasDerivAt (fun z : ℂ => matrixPolynomialDeriv p (A + z • H) H)
      (matrixPolynomialSecondDeriv p A H) 0 := by
  have hterm (k : ℕ) (a : ℝ) : HasDerivAt
      (fun z : ℂ => (a : ℂ) • matrixPolynomialDeriv ((Polynomial.monomial k) (1 : ℝ))
        (A + z • H) H)
      ((a : ℂ) • powSecondMatrix k A H) 0 := by
    have hmul := HasDerivAt.const_smul (𝕜 := ℂ) (a : ℂ)
      (hasDerivAt_powSecondMatrix k A H)
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp hmul i) j
    simpa [smul_eq_mul] using he
  have hsum := HasDerivAt.fun_sum (u := p.support) (fun k _ => hterm k (p.coeff k))
  convert hsum using 1
  · funext z
    apply Finset.sum_congr rfl
    intro k hk
    rw [matrixPolynomialDeriv, Polynomial.sum_monomial_index _ _ (by simp)]
    simp only [Complex.ofReal_one, one_smul, Nat.pred_eq_sub_one]
  · rfl

/-- The quadratic form associated to a fixed complex vector, as a continuous linear map. -/
noncomputable def matrixQuadCLM {n : ℕ} (xi : Fin n → ℂ) : CMatrix n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => star xi ⬝ᵥ (M *ᵥ xi)
      map_add' := by
        intro A B
        simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := by
        intro c A
        simp [Matrix.smul_mulVec, dotProduct_smul] }

@[simp] theorem matrixQuadCLM_apply {n : ℕ} (xi : Fin n → ℂ) (M : CMatrix n) :
    matrixQuadCLM xi M = star xi ⬝ᵥ (M *ᵥ xi) := rfl

/-- The second derivative of a polynomial first-derivative quadratic form on a real line. -/
theorem hasDerivAt_quadratic_matrixPolynomialDeriv {n : ℕ} (p : ℝ[X])
    (A H : CMatrix n) (xi : Fin n → ℂ) :
    HasDerivAt (fun t : ℝ => star xi ⬝ᵥ (matrixPolynomialDeriv p (A + t • H) H *ᵥ xi))
      (star xi ⬝ᵥ (matrixPolynomialSecondDeriv p A H *ᵥ xi)) 0 := by
  have hquad := (matrixQuadCLM xi).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_matrixPolynomialDeriv p A H)
  have hreal := hquad.comp_ofReal
  simpa only [Function.comp_def, matrixQuadCLM_apply,
    RCLike.real_smul_eq_coe_smul] using! hreal

private theorem hasDerivAt_quadratic_matrixPolynomialDeriv_at {n : ℕ} (p : ℝ[X])
    (A H : CMatrix n) (xi : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => star xi ⬝ᵥ (matrixPolynomialDeriv p (A + u • H) H *ᵥ xi))
      (star xi ⬝ᵥ (matrixPolynomialSecondDeriv p (A + t • H) H *ᵥ xi)) t := by
  have hbase := hasDerivAt_quadratic_matrixPolynomialDeriv p (A + t • H) H xi
  have hbase' : HasDerivAt
      (fun u : ℝ => star xi ⬝ᵥ (matrixPolynomialDeriv p ((A + t • H) + u • H) H *ᵥ xi))
      (star xi ⬝ᵥ (matrixPolynomialSecondDeriv p (A + t • H) H *ᵥ xi)) (id t - t) := by
    simpa only [id_eq, sub_self] using hbase
  have hcomp := hbase'.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => x - t) t
    ((hasDerivAt_id t).sub_const t)
  have hfun : (fun x : ℝ => star xi ⬝ᵥ
      (matrixPolynomialDeriv p ((A + t • H) + (x - t) • H) H *ᵥ xi)) =
      (fun x : ℝ => star xi ⬝ᵥ (matrixPolynomialDeriv p (A + x • H) H *ᵥ xi)) := by
    funext x
    have hmat : (A + t • H) + (x - t) • H = A + x • H := by module
    rw [hmat]
  rw [← hfun]
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using! hcomp

/-- The polynomial second matrix derivative transforms by unitary conjugation. -/
theorem matrixPolynomialSecondDeriv_conj {n : ℕ} (U : unitary (CMatrix n)) (p : ℝ[X])
    (A H : CMatrix n) :
    matrixPolynomialSecondDeriv p ((U : CMatrix n) * A * (star U : CMatrix n)) H =
      (U : CMatrix n) * matrixPolynomialSecondDeriv p A
        ((star U : CMatrix n) * H * (U : CMatrix n)) * (star U : CMatrix n) := by
  let K : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  let E : CMatrix n →L[ℂ] CMatrix n :=
    (ContinuousLinearMap.mulLeftRight ℂ (CMatrix n)) (U : CMatrix n) (star U : CMatrix n)
  have hleft := hasDerivAt_matrixPolynomialDeriv p ((U : CMatrix n) * A * (star U : CMatrix n)) H
  have hbase := hasDerivAt_matrixPolynomialDeriv p A K
  have hright := E.hasFDerivAt.comp_hasDerivAt 0 hbase
  have hfun : (fun z : ℂ => matrixPolynomialDeriv p
      ((U : CMatrix n) * A * (star U : CMatrix n) + z • H) H) =
      (fun z : ℂ => E (matrixPolynomialDeriv p (A + z • K) K)) := by
    funext z
    have hline : (U : CMatrix n) * A * (star U : CMatrix n) + z • H =
        (U : CMatrix n) * (A + z • K) * (star U : CMatrix n) := by
      dsimp [K]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc,
        Unitary.mul_star_self_of_mem U.property, one_mul]
      rw [mul_assoc H (U : CMatrix n) (star U : CMatrix n),
        Unitary.mul_star_self_of_mem U.property, mul_one]
    rw [hline, matrixPolynomialDeriv_conj]
    rfl
  rw [hfun] at hleft
  have heq := hleft.unique hright
  change matrixPolynomialSecondDeriv p ((U : CMatrix n) * A * (star U : CMatrix n)) H = E _ at heq
  exact heq

private theorem sum_triangle_truncate (m : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ c ∈ Finset.range m, ∑ b ∈ Finset.range (m - 1 - c), F c b) =
      ∑ c ∈ Finset.range (m - 1), ∑ b ∈ Finset.range (m - 1 - c), F c b := by
  symm
  apply Finset.sum_subset (fun x hx => by
    simp only [Finset.mem_range] at hx ⊢
    omega)
  intro c hc hc'
  simp only [Finset.mem_range] at hc hc'
  have hzero : m - 1 - c = 0 := by omega
  simp [hzero]

private theorem sum_triangle_reindex (m : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ c ∈ Finset.range m, ∑ a ∈ Finset.range c, F c a) =
      ∑ a ∈ Finset.range (m - 1), ∑ b ∈ Finset.range (m - 1 - a), F (a + b + 1) a := by
  let s := (Finset.range m).sigma (fun c => Finset.range c)
  let t := (Finset.range (m - 1)).sigma (fun a => Finset.range (m - 1 - a))
  have h := Finset.sum_bij (s := s) (t := t)
    (f := fun z : Σ _ : ℕ, ℕ => F z.1 z.2)
    (g := fun z : Σ _ : ℕ, ℕ => F (z.1 + z.2 + 1) z.1)
    (fun z _ => ⟨z.2, z.1 - 1 - z.2⟩) (by
      intro z hz
      simp only [s, t, Finset.mem_sigma, Finset.mem_range] at hz ⊢
      omega)
    (by
      intro z₁ hz₁ z₂ hz₂ heq
      simp only [s, Finset.mem_sigma, Finset.mem_range] at hz₁ hz₂
      have hfst : z₁.2 = z₂.2 := congrArg Sigma.fst heq
      have hsnd : z₁.1 - 1 - z₁.2 = z₂.1 - 1 - z₂.2 :=
        congrArg Sigma.snd heq
      have hleft : z₁.1 = z₂.1 := by omega
      apply Sigma.ext hleft
      exact heq_of_eq hfst)
    (by
      intro z hz
      simp only [t, Finset.mem_sigma, Finset.mem_range] at hz
      refine ⟨⟨z.1 + z.2 + 1, z.1⟩, ?_, ?_⟩
      · simp only [s, Finset.mem_sigma, Finset.mem_range]
        omega
      · apply Sigma.ext (x := ⟨z.1, z.1 + z.2 + 1 - 1 - z.1⟩) (y := z) rfl
        dsimp
        exact heq_of_eq (by omega))
    (by
      intro z hz
      simp only [s, Finset.mem_sigma, Finset.mem_range] at hz
      dsimp
      congr 1 ; omega)
  simpa only [s, t, Finset.sum_sigma] using h

private theorem sum_rotate {ι κ : Type*} {n : ℕ} (s : Finset ι) (t : ι → Finset κ)
    (F : ι → κ → Fin n → ℂ) :
    (∑ a ∈ s, ∑ b ∈ t a, ∑ k : Fin n, F a b k) =
      ∑ k : Fin n, ∑ a ∈ s, ∑ b ∈ t a, F a b k := by
  calc
    _ = ∑ a ∈ s, ∑ k : Fin n, ∑ b ∈ t a, F a b k := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Entries of the second derivative of a matrix power at a diagonal base. -/
theorem powSecondMatrix_apply_diagonal {n : ℕ} (m : ℕ) (d : Fin n → ℝ)
    (H : CMatrix n) (i j : Fin n) :
    powSecondMatrix m (Matrix.diagonal fun i => (d i : ℂ)) H i j =
      2 * ∑ p, (powTripleSum m (d p) (d i) (d j) : ℂ) * H i p * H p j := by
  classical
  simp [powSecondMatrix, powSecondTerm, Matrix.mul_apply,
    Matrix.diagonal_pow, Matrix.diagonal_apply]
  ring_nf
  simp_rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hcomm (c : ℕ) :
      (∑ k : Fin n, ∑ l ∈ Finset.range (m - 1 - c),
        (d i : ℂ) ^ (m - 1 - c - 1 - l) * H i k * (d k : ℂ) ^ l * H k j * (d j : ℂ) ^ c) =
        ∑ l ∈ Finset.range (m - 1 - c), ∑ k : Fin n,
          (d i : ℂ) ^ (m - 1 - c - 1 - l) * H i k * (d k : ℂ) ^ l * H k j * (d j : ℂ) ^ c := by
    exact Finset.sum_comm
  have hcomm2 (c : ℕ) :
      (∑ k : Fin n, ∑ l ∈ Finset.range c,
        (d i : ℂ) ^ (m - 1 - c) * H i k *
          ((d j : ℂ) ^ l * (d k : ℂ) ^ (c - 1 - l) * H k j)) =
        ∑ l ∈ Finset.range c, ∑ k : Fin n,
          (d i : ℂ) ^ (m - 1 - c) * H i k *
            ((d j : ℂ) ^ l * (d k : ℂ) ^ (c - 1 - l) * H k j) := by
    exact Finset.sum_comm
  simp_rw [hcomm, hcomm2]
  rw [sum_triangle_truncate, sum_triangle_reindex]
  have hfirst :
      (∑ c ∈ Finset.range (m - 1), ∑ b ∈ Finset.range (m - 1 - c), ∑ k,
        (d i : ℂ) ^ (m - 1 - c - 1 - b) * H i k * (d k : ℂ) ^ b * H k j * (d j : ℂ) ^ c) =
        ∑ x : Fin n, (powTripleSum m (d j) (d x) (d i) : ℂ) * H i x * H x j := by
    simp only [powTripleSum, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [sum_rotate]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro x hx
    have hexp : m - 1 - k - 1 - x = m - 2 - k - x := by
      simp only [Finset.mem_range] at hk hx
      omega
    rw [hexp]
    ring
  have hsecond :
      (∑ a ∈ Finset.range (m - 1), ∑ b ∈ Finset.range (m - 1 - a), ∑ k,
        (d i : ℂ) ^ (m - 1 - (a + b + 1)) * H i k *
          ((d j : ℂ) ^ a * (d k : ℂ) ^ (a + b + 1 - 1 - a) * H k j)) =
        ∑ x : Fin n, (powTripleSum m (d j) (d x) (d i) : ℂ) * H i x * H x j := by
    simp only [powTripleSum, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [sum_rotate]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro x hx
    have hexp₁ : m - 1 - (k + x + 1) = m - 2 - k - x := by
      simp only [Finset.mem_range] at hk hx
      omega
    have hexp₂ : k + x + 1 - 1 - k = x := by omega
    rw [hexp₁, hexp₂]
    ring
  rw [hfirst, hsecond]
  have hcyclic (x : Fin n) : powTripleSum m (d j) (d x) (d i) =
      powTripleSum m (d x) (d i) (d j) := by
    rw [powTripleSum_cyclic, powTripleSum_cyclic]
  simp_rw [hcyclic]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Quadratic form of the second derivative of a matrix power at a diagonal base. -/
theorem powSecondMatrix_quadratic_diagonal {n : ℕ} (m : ℕ) (d : Fin n → ℝ)
    (H : CMatrix n) (xi : Fin n → ℂ) :
    star xi ⬝ᵥ (powSecondMatrix m (Matrix.diagonal fun i => (d i : ℂ)) H *ᵥ xi) =
      2 * ∑ p, ∑ i, ∑ j, (powTripleSum m (d p) (d i) (d j) : ℂ) *
        star (xi i) * H i p * H p j * xi j := by
  classical
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  calc
    star xi ⬝ᵥ (powSecondMatrix m D H *ᵥ xi) =
        ∑ i, ∑ j, star (xi i) * powSecondMatrix m D H i j * xi j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.star_apply]
      ring
    _ = ∑ i, ∑ j, star (xi i) *
        (2 * ∑ p, (powTripleSum m (d p) (d i) (d j) : ℂ) * H i p * H p j) * xi j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show D = Matrix.diagonal (fun i => (d i : ℂ)) from rfl,
        powSecondMatrix_apply_diagonal]
    _ = ∑ i, ∑ j, ∑ p, 2 * ((powTripleSum m (d p) (d i) (d j) : ℂ) *
        star (xi i) * H i p * H p j * xi j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = ∑ p, ∑ i, ∑ j, 2 * ((powTripleSum m (d p) (d i) (d j) : ℂ) *
        star (xi i) * H i p * H p j * xi j) := by
      calc
        _ = ∑ i, ∑ p, ∑ j, 2 * ((powTripleSum m (d p) (d i) (d j) : ℂ) *
            star (xi i) * H i p * H p j * xi j) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

/-- Entries of a polynomial second CFC derivative at a diagonal base. -/
theorem matrixPolynomialSecondDeriv_apply_diagonal {n : ℕ} (p : ℝ[X]) (d : Fin n → ℝ)
    (H : CMatrix n) (i j : Fin n) :
    matrixPolynomialSecondDeriv p (Matrix.diagonal fun i => (d i : ℂ)) H i j =
      2 * ∑ x, (divDiff2 (fun y => p.eval y) (d x) (d i) (d j) : ℂ) * H i x * H x j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [matrixPolynomialSecondDeriv_add]
      simp only [Matrix.add_apply, hp, hq, Polynomial.eval_add]
      simp_rw [divDiff2_add (contDiff_two_polynomial_eval p) (contDiff_two_polynomial_eval q)]
      simp only [Complex.ofReal_add]
      simp_rw [add_mul, Finset.sum_add_distrib]
      ring
  | monomial k a =>
      rw [matrixPolynomialSecondDeriv, Polynomial.sum_monomial_index _ _ (by simp)]
      simp only [Matrix.smul_apply, powSecondMatrix_apply_diagonal, smul_eq_mul,
        Polynomial.eval_monomial]
      simp_rw [divDiff2_const_mul a (f := fun x : ℝ => x ^ k) (by fun_prop), divDiff2_pow]
      simp only [Complex.ofReal_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- The second divided-difference formula for a polynomial quadratic form at a diagonal base. -/
theorem matrixPolynomialSecondDeriv_quadratic_diagonal {n : ℕ} (p : ℝ[X]) (d : Fin n → ℝ)
    (H : CMatrix n) (xi : Fin n → ℂ) :
    star xi ⬝ᵥ (matrixPolynomialSecondDeriv p
      (Matrix.diagonal fun i => (d i : ℂ)) H *ᵥ xi) =
      2 * ∑ x, ∑ i, ∑ j, (divDiff2 (fun y => p.eval y) (d x) (d i) (d j) : ℂ) *
        star (xi i) * H i x * H x j * xi j := by
  classical
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  calc
    star xi ⬝ᵥ (matrixPolynomialSecondDeriv p D H *ᵥ xi) =
        ∑ i, ∑ j, star (xi i) * matrixPolynomialSecondDeriv p D H i j * xi j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.star_apply]
      ring
    _ = ∑ i, ∑ j, star (xi i) *
        (2 * ∑ x, (divDiff2 (fun y => p.eval y) (d x) (d i) (d j) : ℂ) * H i x * H x j) * xi j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show D = Matrix.diagonal (fun i => (d i : ℂ)) from rfl,
        matrixPolynomialSecondDeriv_apply_diagonal]
    _ = ∑ i, ∑ j, ∑ x, 2 * ((divDiff2 (fun y => p.eval y) (d x) (d i) (d j) : ℂ) *
        star (xi i) * H i x * H x j * xi j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x, ∑ i, ∑ j, 2 * ((divDiff2 (fun y => p.eval y) (d x) (d i) (d j) : ℂ) *
        star (xi i) * H i x * H x j * xi j) := by
      calc
        _ = ∑ i, ∑ x, ∑ j, 2 * ((divDiff2 (fun y => p.eval y) (d x) (d i) (d j) : ℂ) *
            star (xi i) * H i x * H x j * xi j) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- A dimension-cubed second-derivative bound, sufficient for uniform approximation. -/
theorem norm_matrixPolynomialSecondDeriv_le {n : ℕ} (p : ℝ[X]) {K : Set ℝ} (hK : Convex ℝ K)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ K, ‖p.derivative.derivative.eval x‖ ≤ M)
    {A : CMatrix n} (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ K) (H : CMatrix n) :
    ‖matrixPolynomialSecondDeriv p A H‖ ≤ (n * n * n : ℕ) * (M * ‖H‖ ^ 2) := by
  have hdiag (d : Fin n → ℝ) (hd : ∀ i, d i ∈ K) (B : CMatrix n) :
      ‖matrixPolynomialSecondDeriv p (Matrix.diagonal fun i => (d i : ℂ)) B‖ ≤
        (n * n * n : ℕ) * (M * ‖B‖ ^ 2) := by
    have hnonneg : 0 ≤ (n : ℝ) * (M * ‖B‖ ^ 2) := by positivity
    have hentry (i j : Fin n) :
        ‖matrixPolynomialSecondDeriv p (Matrix.diagonal fun i => (d i : ℂ)) B i j‖ ≤
          (n : ℝ) * (M * ‖B‖ ^ 2) := by
      rw [matrixPolynomialSecondDeriv_apply_diagonal, Finset.mul_sum]
      calc
        ‖∑ x : Fin n, 2 * ((divDiff2 (fun y => p.eval y) (d x) (d i) (d j) : ℂ) *
            B i x * B x j)‖ ≤
            ∑ x : Fin n, ‖2 * ((divDiff2 (fun y => p.eval y) (d x) (d i) (d j) : ℂ) *
              B i x * B x j)‖ := norm_sum_le _ _
        _ ≤ ∑ _x : Fin n, 2 * ((M / 2) * ‖B‖ * ‖B‖) := by
          apply Finset.sum_le_sum
          intro x _
          have hdiv := abs_divDiff2_polynomial_le p hK hM (hd x) (hd i) (hd j)
          have hMdiv : 0 ≤ M / 2 := by positivity
          simp only [norm_mul, Complex.norm_real, Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul
              (mul_le_mul hdiv (matrix_entry_norm_le B i x) (norm_nonneg _) hMdiv)
              (matrix_entry_norm_le B x j) (norm_nonneg _)
              (mul_nonneg hMdiv (norm_nonneg _))) (by norm_num)
        _ = (n : ℝ) * (M * ‖B‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    have hmat := matrix_norm_le_card_mul
      (A := matrixPolynomialSecondDeriv p (Matrix.diagonal fun i => (d i : ℂ)) B)
      (M := (n : ℝ) * (M * ‖B‖ ^ 2)) hnonneg hentry
    convert hmat using 1 ; push_cast ; ring
  let U := hA.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)
  let H' : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  have hAeq : A = (U : CMatrix n) * D * (star U : CMatrix n) := by
    change A = ((Unitary.conjStarAlgAut ℂ (CMatrix n)) U) D
    exact hA.spectral_theorem
  have hH' : ‖H'‖ = ‖H‖ := by
    dsimp [H']
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [hAeq, matrixPolynomialSecondDeriv_conj, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  change ‖matrixPolynomialSecondDeriv p D H'‖ ≤ _
  rw [← hH']
  exact hdiag hA.eigenvalues (fun i => hspec (hA.eigenvalues_mem_spectrum_real i)) H'

theorem tendstoUniformlyOn_anchoredPrimitive {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {R : ℝ} (hR : 0 ≤ R) (p : ℕ → ℝ[X])
    (hp : TendstoUniformlyOn (fun k x => (p k).eval x) (deriv f) atTop (Icc (-R) R)) :
    TendstoUniformlyOn (fun k x => (anchoredPrimitive f (p k)).eval x) f atTop (Icc (-R) R) := by
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η : ℝ := ε / (R + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hp η hη)
  filter_upwards [eventually_atTop.mpr ⟨N, hN⟩] with k hk
  intro x hx
  have hderiv (y : ℝ) : HasDerivAt
      (fun z => (anchoredPrimitive f (p k)).eval z - f z) ((p k).eval y - deriv f y) y := by
    convert (Polynomial.hasDerivAt (anchoredPrimitive f (p k)) y).sub
      (hf.differentiable (by norm_num) y).hasDerivAt using 1
    simp
  have hint : IntervalIntegrable (fun y => (p k).eval y - deriv f y) volume 0 x :=
    ((contDiff_polynomial_eval (p k)).continuous.sub
      (hf.continuous_deriv le_rfl)).intervalIntegrable _ _
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := x) (f := fun z => (anchoredPrimitive f (p k)).eval z - f z)
    (f' := fun y => (p k).eval y - deriv f y) (fun y _ => hderiv y) hint
  have hI' : (∫ y in (0 : ℝ)..x, ((p k).eval y - deriv f y)) =
      (anchoredPrimitive f (p k)).eval x - f x := by
    simpa using hI
  have hnorm : ‖∫ y in (0 : ℝ)..x, ((p k).eval y - deriv f y)‖ ≤ η * |x - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hyK : y ∈ Icc (-R) R := uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 hx) hy
    simpa only [dist_eq_norm, norm_sub_rev] using (hk y hyK).le
  have hxR : |x - 0| ≤ R := by
    rw [abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    dist (f x) ((anchoredPrimitive f (p k)).eval x) =
        ‖(anchoredPrimitive f (p k)).eval x - f x‖ := by rw [dist_eq_norm, norm_sub_rev]
    _ = ‖∫ y in (0 : ℝ)..x, ((p k).eval y - deriv f y)‖ := congrArg norm hI'.symm
    _ ≤ η * |x - 0| := hnorm
    _ ≤ η * R := mul_le_mul_of_nonneg_left hxR hη.le
    _ < ε := by
      calc
        η * R = ε * R / (R + 1) := by dsimp [η]; ring
        _ < ε := by
          rw [div_lt_iff₀ (by linarith : 0 < R + 1)]
          nlinarith

private theorem tendsto_divDiff1_polynomial_of_approx {f : ℝ → ℝ} {r q : ℕ → ℝ[X]}
    (hqr : ∀ k, (q k).derivative = r k)
    (hr : TendstoUniformlyOn (fun k x => (r k).eval x) (deriv f) atTop K)
    (hq : TendstoUniformlyOn (fun k x => (q k).eval x) f atTop K)
    {t s : ℝ} (ht : t ∈ K) (hs : s ∈ K) :
    Tendsto (fun k => divDiff1 (fun x => (q k).eval x) t s) atTop
      (𝓝 (divDiff1 f t s)) := by
  by_cases hts : t = s
  · subst s
    simp only [divDiff1_same]
    apply (hr.tendsto_at ht).congr'
    apply Eventually.of_forall
    intro k
    dsimp only
    rw [(Polynomial.hasDerivAt (q k) t).deriv, hqr]
  · simp only [divDiff1_of_ne _ hts]
    exact ((hq.tendsto_at ht).sub (hq.tendsto_at hs)).div_const (t - s)

theorem tendsto_divDiff2_polynomial_of_approx {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {p r q : ℕ → ℝ[X]} (hqr : ∀ k, (q k).derivative = r k)
    (hrp : ∀ k, (r k).derivative = p k)
    (hp : TendstoUniformlyOn (fun k x => (p k).eval x) (deriv (deriv f)) atTop K)
    (hr : TendstoUniformlyOn (fun k x => (r k).eval x) (deriv f) atTop K)
    (hq : TendstoUniformlyOn (fun k x => (q k).eval x) f atTop K)
    {t s u : ℝ} (ht : t ∈ K) (hs : s ∈ K) (hu : u ∈ K) :
    Tendsto (fun k => divDiff2 (fun x => (q k).eval x) t s u) atTop
      (𝓝 (divDiff2 f t s u)) := by
  have hdiv1 {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) :=
    tendsto_divDiff1_polynomial_of_approx hqr hr hq ha hb
  have hrec {a b c : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hac : a ≠ c) :
      Tendsto (fun k => divDiff2 (fun x => (q k).eval x) a b c) atTop
        (𝓝 (divDiff2 f a b c)) := by
    simp_rw [divDiff2_of_ne (contDiff_two_polynomial_eval _) hac]
    rw [divDiff2_of_ne hf hac]
    exact ((hdiv1 ha hb).sub (hdiv1 hc hb)).div_const (a - c)
  by_cases htu : t = u
  · subst u
    by_cases hts : t = s
    · subst s
      simp only [divDiff2_same]
      apply (hp.tendsto_at ht).div_const 2 |>.congr'
      apply Eventually.of_forall
      intro k
      dsimp only
      have hqder : deriv (fun x => (q k).eval x) = fun x => (r k).eval x := by
        funext x
        rw [(Polynomial.hasDerivAt (q k) x).deriv, hqr]
      have hrder : deriv (fun x => (r k).eval x) = fun x => (p k).eval x := by
        funext x
        rw [(Polynomial.hasDerivAt (r k) x).deriv, hrp]
      rw [hqder, hrder]
    · rw [divDiff2_swap_left hf]
      apply (hrec hs ht ht (Ne.symm hts)).congr'
      apply Eventually.of_forall
      intro k
      exact (divDiff2_swap_left (contDiff_two_polynomial_eval (q k)) t s t).symm
  · exact hrec ht hs hu htu

private theorem uniformCauchySeqOn_quadratic_matrixPolynomialSecondDeriv {n : ℕ}
    {f : ℝ → ℝ} {d : Fin n → ℝ} {H : CMatrix n} (hH : H.IsHermitian)
    {K : Set ℝ} (hK : Convex ℝ K) (p r q : ℕ → ℝ[X])
    (hqr : ∀ k, (q k).derivative = r k) (hrp : ∀ k, (r k).derivative = p k)
    (hp : TendstoUniformlyOn (fun k x => (p k).eval x) (deriv (deriv f)) atTop K)
    (xi : Fin n → ℂ)
    (hspec : ∀ t ∈ Ioo (-1 : ℝ) 1, spectrum ℝ (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) ⊆ K) :
    UniformCauchySeqOn
      (fun k t => star xi ⬝ᵥ (matrixPolynomialSecondDeriv (q k)
        (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H *ᵥ xi)) atTop (Ioo (-1 : ℝ) 1) := by
  have hD : (Matrix.diagonal (fun i => (d i : ℂ)) : CMatrix n).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let C : ℝ := ‖matrixQuadCLM xi‖ * (n * n * n : ℕ) * ‖H‖ ^ 2
  let c : ℝ := C + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; linarith
  let η : ℝ := ε / (2 * c)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hp η hη)
  refine ⟨N, ?_⟩
  intro k hk l hl t ht
  have hAt : (Matrix.diagonal (fun i => (d i : ℂ)) + t • H).IsHermitian :=
    hD.add (hH.smul (IsSelfAdjoint.all t))
  have hdiff : ‖matrixPolynomialSecondDeriv (q k - q l)
      (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H‖ ≤
        (n * n * n : ℕ) * ((2 * η) * ‖H‖ ^ 2) := by
    apply norm_matrixPolynomialSecondDeriv_le (q k - q l) hK (by positivity) _ hAt (hspec t ht) H
    intro x hx
    simp only [Polynomial.derivative_sub, hqr, hrp, Polynomial.eval_sub]
    have hk' := hN k hk x hx
    have hl' := hN l hl x hx
    calc
      ‖(p k).eval x - (p l).eval x‖ =
          ‖((p k).eval x - deriv (deriv f) x) + (deriv (deriv f) x - (p l).eval x)‖ := by
        congr 1
        ring
      _ ≤ ‖(p k).eval x - deriv (deriv f) x‖ + ‖deriv (deriv f) x - (p l).eval x‖ :=
        norm_add_le _ _
      _ ≤ 2 * η := by
        have hk'' : ‖(p k).eval x - deriv (deriv f) x‖ < η := by
          simpa only [dist_eq_norm, norm_sub_rev] using hk'
        have hl'' : ‖deriv (deriv f) x - (p l).eval x‖ < η := by
          simpa only [dist_eq_norm] using hl'
        linarith
  have heq : star xi ⬝ᵥ (matrixPolynomialSecondDeriv (q k)
        (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H *ᵥ xi) -
      star xi ⬝ᵥ (matrixPolynomialSecondDeriv (q l)
        (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H *ᵥ xi) =
      matrixQuadCLM xi (matrixPolynomialSecondDeriv (q k - q l)
        (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H) := by
    rw [matrixPolynomialSecondDeriv_sub, map_sub]
    rfl
  rw [dist_eq_norm, heq]
  calc
    ‖matrixQuadCLM xi (matrixPolynomialSecondDeriv (q k - q l)
        (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H)‖ ≤
        ‖matrixQuadCLM xi‖ * ‖matrixPolynomialSecondDeriv (q k - q l)
          (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H‖ :=
      (matrixQuadCLM xi).le_opNorm _
    _ ≤ ‖matrixQuadCLM xi‖ * ((n * n * n : ℕ) * ((2 * η) * ‖H‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
    _ = C * (2 * η) := by dsimp [C]; ring
    _ < ε := by
      dsimp [η, c]
      field_simp [ne_of_gt hc]
      nlinarith

private theorem uniformCauchySeqOn_matrixPolynomialDeriv {n : ℕ} {f : ℝ → ℝ}
    {d : Fin n → ℝ} {H : CMatrix n} (hH : H.IsHermitian) {K : Set ℝ} (hK : Convex ℝ K)
    (p q : ℕ → ℝ[X]) (hpq : ∀ k, (q k).derivative = p k)
    (hp : TendstoUniformlyOn (fun k x => (p k).eval x) (deriv f) atTop K)
    (hspec : ∀ t ∈ Ioo (-1 : ℝ) 1, spectrum ℝ (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) ⊆ K) :
    UniformCauchySeqOn
      (fun k t => matrixPolynomialDeriv (q k)
        (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H) atTop (Ioo (-1 : ℝ) 1) := by
  have hD : (Matrix.diagonal (fun i => (d i : ℂ)) : CMatrix n).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let C : ℝ := (n * n : ℕ)
  let c : ℝ := C * ‖H‖ + 1
  have hC : 0 ≤ C := by positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let η : ℝ := ε / (2 * c)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hp η hη)
  refine ⟨N, ?_⟩
  intro k hk l hl t ht
  have hAt : (Matrix.diagonal (fun i => (d i : ℂ)) + t • H).IsHermitian :=
    hD.add (hH.smul (IsSelfAdjoint.all t))
  rw [dist_eq_norm, ← matrixPolynomialDeriv_sub]
  have hdiff : ‖matrixPolynomialDeriv (q k - q l)
      (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H‖ ≤ C * ((2 * η) * ‖H‖) := by
    apply norm_matrixPolynomialDeriv_le (q k - q l) hK (by positivity) _ hAt (hspec t ht) H
    intro x hx
    rw [Polynomial.derivative_sub, hpq, hpq, Polynomial.eval_sub]
    have hk' := hN k hk x hx
    have hl' := hN l hl x hx
    calc
      ‖(p k).eval x - (p l).eval x‖ =
          ‖((p k).eval x - deriv f x) + (deriv f x - (p l).eval x)‖ := by congr 1; ring
      _ ≤ ‖(p k).eval x - deriv f x‖ + ‖deriv f x - (p l).eval x‖ := norm_add_le _ _
      _ ≤ 2 * η := by
        have hk'' : ‖(p k).eval x - deriv f x‖ < η := by
          simpa only [dist_eq_norm, norm_sub_rev] using hk'
        have hl'' : ‖deriv f x - (p l).eval x‖ < η := by
          simpa only [dist_eq_norm] using hl'
        linarith
  calc
    ‖matrixPolynomialDeriv (q k - q l)
        (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) H‖ ≤ _ := hdiff
    _ < ε := by
      dsimp [η, c]
      field_simp [ne_of_gt hc]
      nlinarith

private theorem hasDerivAt_hermitianCFC_diagonal_of_approx {n : ℕ} {f : ℝ → ℝ}
    {d : Fin n → ℝ} {H : CMatrix n} (hH : H.IsHermitian)
    {K : Set ℝ} (hK : Convex ℝ K) (p q : ℕ → ℝ[X])
    (hpq : ∀ k, (q k).derivative = p k)
    (hp : TendstoUniformlyOn (fun k x => (p k).eval x) (deriv f) atTop K)
    (hq : TendstoUniformlyOn (fun k x => (q k).eval x) f atTop K)
    (hd : ∀ i, d i ∈ K)
    (hspec : ∀ t ∈ Ioo (-1 : ℝ) 1,
      spectrum ℝ (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) ⊆ K) :
    HasDerivAt
      (fun t : ℝ => hermitianCFC f (Matrix.diagonal (fun i => (d i : ℂ)) + t • H))
      (fun i j => (divDiff1 f (d i) (d j) : ℂ) * H i j) 0 := by
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  let S : Set ℝ := Ioo (-1 : ℝ) 1
  let F : ℕ → ℝ → CMatrix n := fun k t => hermitianCFC (fun x => (q k).eval x) (D + t • H)
  let F' : ℕ → ℝ → CMatrix n := fun k t => matrixPolynomialDeriv (q k) (D + t • H) H
  let G : ℝ → CMatrix n := fun t => limUnder atTop (fun k => F' k t)
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hline (t : ℝ) : (D + t • H).IsHermitian := hD.add (hH.smul (IsSelfAdjoint.all t))
  have hCauchy : UniformCauchySeqOn F' atTop S := by
    exact uniformCauchySeqOn_matrixPolynomialDeriv hH hK p q hpq hp hspec
  have hpoint (t : ℝ) (ht : t ∈ S) : Tendsto (fun k => F' k t) atTop (𝓝 (G t)) :=
    (hCauchy.cauchySeq ht).tendsto_limUnder
  have hUniform : TendstoUniformlyOn F' G atTop S :=
    hCauchy.tendstoUniformlyOn_of_tendsto hpoint
  have hderiv : ∀ᶠ k in atTop, ∀ t ∈ S, HasDerivAt (F k) (F' k t) t := by
    apply Eventually.of_forall
    intro k t ht
    have hbase := hasDerivAt_matrixPolynomial (q k) (D + t • H) H
    have hbase' : HasDerivAt
        (fun u : ℝ => Polynomial.aeval ((D + t • H) + u • H) (q k))
        (matrixPolynomialDeriv (q k) (D + t • H) H) (id t - t) := by
      simpa only [id_eq, sub_self] using hbase
    have hcomp := hbase'.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => x - t) t
      ((hasDerivAt_id t).sub_const t)
    have hcomp' : HasDerivAt
        (fun x : ℝ => Polynomial.aeval ((D + t • H) + (x - t) • H) (q k))
        (matrixPolynomialDeriv (q k) (D + t • H) H) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hcomp
    have hfun : (fun x : ℝ => Polynomial.aeval ((D + t • H) + (x - t) • H) (q k)) = F k := by
      funext x
      have hmat : (D + t • H) + (x - t) • H = D + x • H := by module
      rw [hmat]
      change Polynomial.aeval (D + x • H) (q k) = hermitianCFC (fun y => (q k).eval y) (D + x • H)
      rw [hermitianCFC_eq _ (hline x), ← (hline x).cfc_eq,
        cfc_polynomial (q k) (D + x • H) (hline x).isSelfAdjoint]
    rw [← hfun]
    exact hcomp'
  have hfg : ∀ t ∈ S, Tendsto (fun k => F k t) atTop
      (𝓝 (hermitianCFC f (D + t • H))) := by
    intro t ht
    change Tendsto (fun k => hermitianCFC (fun x => (q k).eval x) (D + t • H)) atTop
      (𝓝 (hermitianCFC f (D + t • H)))
    simp only [hermitianCFC_eq _ (hline t)]
    have hlim : Tendsto (fun k => cfc (fun x => (q k).eval x) (D + t • H)) atTop
        (𝓝 (cfc f (D + t • H))) := by
      apply tendsto_cfc_fun (hq.mono (hspec t ht))
      apply Eventually.of_forall
      intro k
      exact (contDiff_polynomial_eval (q k)).continuous.continuousOn
    simpa only [(hline t).cfc_eq] using hlim
  have hzeroS : (0 : ℝ) ∈ S := by simp [S]
  have hmain := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hUniform hderiv hfg hzeroS
  have hdiv (i j : Fin n) : Tendsto (fun k => divDiff1 (fun x => (q k).eval x) (d j) (d i))
      atTop (𝓝 (divDiff1 f (d j) (d i))) := by
    by_cases hij : d j = d i
    · rw [hij]
      simp only [divDiff1_same]
      have hpoint' := hp.tendsto_at (hd i)
      apply hpoint'.congr'
      apply Eventually.of_forall
      intro k
      change (p k).eval (d i) = deriv (fun x => (q k).eval x) (d i)
      rw [(Polynomial.hasDerivAt (q k) (d i)).deriv, hpq]
    · simp only [divDiff1_of_ne _ hij]
      exact ((hq.tendsto_at (hd j)).sub (hq.tendsto_at (hd i))).div_const (d j - d i)
  have hzero : Tendsto (fun k => F' k 0) atTop
      (𝓝 (fun i j => (divDiff1 f (d i) (d j) : ℂ) * H i j)) := by
    simp only [F', zero_smul, add_zero, D]
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [matrixPolynomialDeriv_diagonal]
    have hofReal := (Complex.continuous_ofReal.tendsto (divDiff1 f (d j) (d i))).comp (hdiv i j)
    simpa only [Function.comp_def, divDiff1_comm] using hofReal.mul_const (H i j)
  have hG0 : G 0 = (fun i j => (divDiff1 f (d i) (d j) : ℂ) * H i j) :=
    tendsto_nhds_unique (hpoint 0 hzeroS) hzero
  rw [hG0] at hmain
  exact hmain

set_option maxHeartbeats 800000 in
/-- First Daleckiĭ–Kreĭn formula at a diagonal Hermitian matrix. The proof uses
compact-uniform polynomial approximation in the function and its derivative. -/
theorem hasDerivAt_hermitianCFC_diagonal {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {d : Fin n → ℝ} {H : CMatrix n} (hH : H.IsHermitian) :
    HasDerivAt
      (fun t : ℝ => hermitianCFC f (Matrix.diagonal (fun i => (d i : ℂ)) + t • H))
      (fun i j => (divDiff1 f (d i) (d j) : ℂ) * H i j) 0 := by
  by_cases hn : n = 0
  · subst n
    have hfun : (fun t : ℝ => hermitianCFC f
        (Matrix.diagonal (fun i => (d i : ℂ)) + t • H)) = fun _ => 0 := by
      funext t
      exact Subsingleton.elim _ _
    have hzero : (fun i j => (divDiff1 f (d i) (d j) : ℂ) * H i j) = (0 : CMatrix 0) :=
      Subsingleton.elim _ _
    rw [hfun, hzero]
    exact hasDerivAt_const (0 : ℝ) (0 : CMatrix 0)
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  let R : ℝ := ‖D‖ + ‖H‖ + 1
  let K : Set ℝ := Icc (-R) R
  have hR : 0 < R := by dsimp [R]; positivity
  have h0 : (0 : ℝ) ∈ K := by
    constructor <;> dsimp [K, R] <;> linarith [norm_nonneg D, norm_nonneg H]
  have hpoly (k : ℕ) : ∃ p : ℝ[X], ∀ x ∈ K, |p.eval x - deriv f x| < 1 / (k + 1 : ℝ) := by
    exact exists_polynomial_near_of_continuousOn (-R) R (deriv f)
      (hf.continuous_deriv le_rfl).continuousOn (1 / (k + 1 : ℝ)) (by positivity)
  let p : ℕ → ℝ[X] := fun k => Classical.choose (hpoly k)
  have hpBound (k : ℕ) : ∀ x ∈ K, |(p k).eval x - deriv f x| < 1 / (k + 1 : ℝ) :=
    Classical.choose_spec (hpoly k)
  let q : ℕ → ℝ[X] := fun k => anchoredPrimitive f (p k)
  have hpq : ∀ k, (q k).derivative = p k := by
    intro k
    simp [q]
  have hp : TendstoUniformlyOn (fun k x => (p k).eval x) (deriv f) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδ := (Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε
    filter_upwards [eventually_atTop.mpr hδ] with k hk
    intro x hx
    have hk' : 1 / (k + 1 : ℝ) < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))]
        using hk
    rw [Real.dist_eq, abs_sub_comm]
    exact (hpBound k x hx).trans hk'
  have hq : TendstoUniformlyOn (fun k x => (q k).eval x) f atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδ0 : Tendsto (fun k : ℕ => (1 / (k + 1 : ℝ)) * R) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const R
    have hδ := (Metric.tendsto_atTop.mp hδ0) ε hε
    filter_upwards [eventually_atTop.mpr hδ] with k hk
    intro x hx
    have hderiv (y : ℝ) : HasDerivAt (fun z => (q k).eval z - f z)
        ((p k).eval y - deriv f y) y := by
      convert (Polynomial.hasDerivAt (q k) y).sub (hf.differentiable (by norm_num) y).hasDerivAt using 1
      simp [hpq]
    have hint : IntervalIntegrable (fun y => (p k).eval y - deriv f y) volume 0 x :=
      ((contDiff_polynomial_eval (p k)).continuous.sub
        (hf.continuous_deriv le_rfl)).intervalIntegrable _ _
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := x) (f := fun z => (q k).eval z - f z)
      (f' := fun y => (p k).eval y - deriv f y) (fun y _ => hderiv y) hint
    have hI' : (∫ y in (0 : ℝ)..x, ((p k).eval y - deriv f y)) = (q k).eval x - f x := by
      simpa [q] using hI
    have hnorm : ‖∫ y in (0 : ℝ)..x, ((p k).eval y - deriv f y)‖ ≤
        (1 / (k + 1 : ℝ)) * |x - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      have hyK : y ∈ K := uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 hx) hy
      simpa only [Real.norm_eq_abs] using (hpBound k y hyK).le
    have hxR : |x - 0| ≤ R := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc
      dist (f x) ((q k).eval x) = ‖(q k).eval x - f x‖ := by rw [dist_eq_norm, norm_sub_rev]
      _ = ‖∫ y in (0 : ℝ)..x, ((p k).eval y - deriv f y)‖ := congrArg norm hI'.symm
      _ ≤ (1 / (k + 1 : ℝ)) * |x - 0| := hnorm
      _ ≤ (1 / (k + 1 : ℝ)) * R :=
        mul_le_mul_of_nonneg_left hxR (by positivity)
      _ < ε := by
        have hnonneg : 0 ≤ (1 / (k + 1 : ℝ)) * R := by positivity
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hk
  have hK : Convex ℝ K := convex_Icc _ _
  have hd : ∀ i, d i ∈ K := by
    intro i
    have hi : d i ∈ spectrum ℝ D := by
      change d i ∈ spectrum ℝ (Matrix.diagonal fun i => (d i : ℂ))
      rw [spectrum_real_diagonal]
      exact Set.mem_range_self i
    have hnorm := spectrum.norm_le_norm_of_mem hi
    rw [Real.norm_eq_abs] at hnorm
    have hR' : ‖D‖ ≤ R := by
      dsimp [R]
      linarith [norm_nonneg D, norm_nonneg H]
    have habs : |d i| ≤ R := hnorm.trans hR'
    exact abs_le.mp habs
  have hspec : ∀ t ∈ Ioo (-1 : ℝ) 1, spectrum ℝ (D + t • H) ⊆ K := by
    intro t ht x hx
    have hnorm := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at hnorm
    have hRsum : ‖D‖ + ‖H‖ ≤ R := by
      dsimp [R]
      linarith [norm_nonneg D, norm_nonneg H]
    have hnorm' : ‖D + t • H‖ ≤ ‖D‖ + ‖H‖ := by
      calc
        ‖D + t • H‖ ≤ ‖D‖ + ‖t • H‖ := norm_add_le _ _
        _ = ‖D‖ + |t| * ‖H‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖D‖ + ‖H‖ := by
          have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          nlinarith [norm_nonneg H]
    have habs : |x| ≤ R := hnorm.trans (hnorm'.trans hRsum)
    exact abs_le.mp habs
  exact hasDerivAt_hermitianCFC_diagonal_of_approx hH hK p q hpq hp hq hd hspec

/-- The first CFC derivative in the eigenbasis of an arbitrary Hermitian base. -/
noncomputable def matrixCFCDerivative {n : ℕ} (f : ℝ → ℝ) {A : CMatrix n}
    (hA : A.IsHermitian) (H : CMatrix n) : CMatrix n :=
  let U := hA.eigenvectorUnitary
  let K : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  (U : CMatrix n) * (Matrix.of fun i j =>
    (divDiff1 f (hA.eigenvalues i) (hA.eigenvalues j) : ℂ) * K i j) * star U

/-- The first Daleckiĭ–Kreĭn formula for an arbitrary Hermitian base and direction. -/
theorem hasDerivAt_hermitianCFC {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {A H : CMatrix n} (hA : A.IsHermitian) (hH : H.IsHermitian) :
    HasDerivAt (fun t : ℝ => hermitianCFC f (A + t • H)) (matrixCFCDerivative f hA H) 0 := by
  let U := hA.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)
  let K : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hK : K.IsHermitian := by
    change IsSelfAdjoint K
    have hmap := hH.isSelfAdjoint.map ((Unitary.conjStarAlgAut ℝ (CMatrix n)) (star U))
    simpa only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_star, K] using hmap
  have hdiag := hasDerivAt_hermitianCFC_diagonal hf hK (d := hA.eigenvalues)
  let E : CMatrix n →L[ℂ] CMatrix n :=
    (ContinuousLinearMap.mulLeftRight ℂ (CMatrix n)) (U : CMatrix n) (star U : CMatrix n)
  have hcomp := (E.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hdiag
  have hfun : (fun t : ℝ => hermitianCFC f (A + t • H)) =
      (fun t : ℝ => E (hermitianCFC f (D + t • K))) := by
    funext t
    have hline : A + t • H = (U : CMatrix n) * (D + t • K) * (star U : CMatrix n) := by
      have hAeq : A = (U : CMatrix n) * D * (star U : CMatrix n) := by
        change A = ((Unitary.conjStarAlgAut ℂ (CMatrix n)) U) D
        exact hA.spectral_theorem
      rw [hAeq]
      dsimp [K]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc,
        Unitary.mul_star_self_of_mem U.property, one_mul]
      rw [mul_assoc H (U : CMatrix n) (star U : CMatrix n),
        Unitary.mul_star_self_of_mem U.property, mul_one]
    rw [hline]
    let hlineK := hD.add (hK.smul (IsSelfAdjoint.all t))
    have hleft : ((U : CMatrix n) * (D + t • K) * (star U : CMatrix n)).IsHermitian := by
      rw [← hline]
      exact hA.add (hH.smul (IsSelfAdjoint.all t))
    rw [hermitianCFC_eq _ hleft, hermitianCFC_eq _ hlineK, ← hleft.cfc_eq, ← hlineK.cfc_eq]
    have hcfc := cfc_unitary_conjugate U hlineK f
    rw [← hlineK.cfc_eq] at hcfc
    simpa only [E, ContinuousLinearMap.mulLeftRight_apply, Unitary.coe_star] using hcfc
  rw [hfun]
  exact hcomp

/-- For a polynomial, the general CFC derivative agrees with the explicit polynomial derivative. -/
theorem matrixCFCDerivative_polynomial {n : ℕ} (p : ℝ[X]) {A H : CMatrix n}
    (hA : A.IsHermitian) (hH : H.IsHermitian) :
    matrixCFCDerivative (fun x => p.eval x) hA H = matrixPolynomialDeriv p A H := by
  have hleft := hasDerivAt_hermitianCFC (contDiff_polynomial_eval p) hA hH
  have hright := hasDerivAt_matrixPolynomial p A H
  have hfun : (fun t : ℝ => hermitianCFC (fun x => p.eval x) (A + t • H)) =
      (fun t : ℝ => Polynomial.aeval (A + t • H) p) := by
    funext t
    have ht : (A + t • H).IsHermitian := hA.add (hH.smul (IsSelfAdjoint.all t))
    rw [hermitianCFC_eq _ ht, ← ht.cfc_eq, cfc_polynomial p (A + t • H) ht.isSelfAdjoint]
  rw [hfun] at hleft
  exact hleft.unique hright

private theorem hasDerivAt_quadratic_hermitianCFC_at {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {A H : CMatrix n} (hA : A.IsHermitian) (hH : H.IsHermitian)
    (xi : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi))
      (star xi ⬝ᵥ (matrixCFCDerivative f
        (hA.add (hH.smul (IsSelfAdjoint.all t))) H *ᵥ xi)) t := by
  let hline : (A + t • H).IsHermitian := hA.add (hH.smul (IsSelfAdjoint.all t))
  have hbase := hasDerivAt_hermitianCFC hf hline hH
  have hbase' : HasDerivAt
      (fun u : ℝ => hermitianCFC f ((A + t • H) + u • H))
      (matrixCFCDerivative f hline H) (id t - t) := by
    simpa only [id_eq, sub_self] using hbase
  have hcomp := hbase'.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => x - t) t
    ((hasDerivAt_id t).sub_const t)
  have hfun : (fun x : ℝ => star xi ⬝ᵥ
      (hermitianCFC f ((A + t • H) + (x - t) • H) *ᵥ xi)) =
      (fun x : ℝ => star xi ⬝ᵥ (hermitianCFC f (A + x • H) *ᵥ xi)) := by
    funext x
    have hmat : (A + t • H) + (x - t) • H = A + x • H := by module
    rw [hmat]
  rw [← hfun]
  have hquad := ((matrixQuadCLM xi).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hcomp
  simpa only [Function.comp_def, matrixQuadCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using! hquad

private theorem tendsto_matrixCFCDerivative_polynomial_of_approx {n : ℕ} {f : ℝ → ℝ}
    {K : Set ℝ} {r q : ℕ → ℝ[X]} (hqr : ∀ k, (q k).derivative = r k)
    (hr : TendstoUniformlyOn (fun k x => (r k).eval x) (deriv f) atTop K)
    (hq : TendstoUniformlyOn (fun k x => (q k).eval x) f atTop K)
    {A : CMatrix n} (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ K) (H : CMatrix n) :
    Tendsto (fun k => matrixCFCDerivative (fun x => (q k).eval x) hA H) atTop
      (𝓝 (matrixCFCDerivative f hA H)) := by
  let U := hA.eigenvectorUnitary
  let B : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  let E : CMatrix n →L[ℂ] CMatrix n :=
    (ContinuousLinearMap.mulLeftRight ℂ (CMatrix n)) (U : CMatrix n) (star U : CMatrix n)
  have he (i : Fin n) : hA.eigenvalues i ∈ K := hspec (hA.eigenvalues_mem_spectrum_real i)
  have hdiv (i j : Fin n) : Tendsto
      (fun k => divDiff1 (fun x => (q k).eval x) (hA.eigenvalues i) (hA.eigenvalues j)) atTop
      (𝓝 (divDiff1 f (hA.eigenvalues i) (hA.eigenvalues j))) :=
    tendsto_divDiff1_polynomial_of_approx hqr hr hq (he i) (he j)
  have hmat : Tendsto (fun k => Matrix.of fun i j =>
      (divDiff1 (fun x => (q k).eval x) (hA.eigenvalues i) (hA.eigenvalues j) : ℂ) * B i j)
      atTop (𝓝 (Matrix.of fun i j =>
        (divDiff1 f (hA.eigenvalues i) (hA.eigenvalues j) : ℂ) * B i j)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [Matrix.of_apply]
    have hofReal := (Complex.continuous_ofReal.tendsto
      (divDiff1 f (hA.eigenvalues i) (hA.eigenvalues j))).comp (hdiv i j)
    simpa only [Function.comp_def] using hofReal.mul_const (B i j)
  have hmap := (E.continuous.tendsto _).comp hmat
  simpa only [matrixCFCDerivative, E, ContinuousLinearMap.mulLeftRight_apply, U, B,
    Unitary.coe_star, Function.comp_def] using hmap

theorem hasDerivAt_quadratic_hermitianCFC_diagonal_of_approx {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {d : Fin n → ℝ} {H : CMatrix n} (hH : H.IsHermitian)
    {K : Set ℝ} (hK : Convex ℝ K) (p r q : ℕ → ℝ[X])
    (hqr : ∀ k, (q k).derivative = r k) (hrp : ∀ k, (r k).derivative = p k)
    (hp : TendstoUniformlyOn (fun k x => (p k).eval x) (deriv (deriv f)) atTop K)
    (hr : TendstoUniformlyOn (fun k x => (r k).eval x) (deriv f) atTop K)
    (hq : TendstoUniformlyOn (fun k x => (q k).eval x) f atTop K)
    (xi : Fin n → ℂ) (hd : ∀ i, d i ∈ K)
    (hspec : ∀ t ∈ Ioo (-1 : ℝ) 1,
      spectrum ℝ (Matrix.diagonal (fun i => (d i : ℂ)) + t • H) ⊆ K) :
    HasDerivAt
      (fun t : ℝ => deriv (fun u : ℝ =>
        star xi ⬝ᵥ (hermitianCFC f
          (Matrix.diagonal (fun i => (d i : ℂ)) + u • H) *ᵥ xi)) t)
      (2 * ∑ x, ∑ i, ∑ j, (divDiff2 f (d x) (d i) (d j) : ℂ) *
        star (xi i) * H i x * H x j * xi j) 0 := by
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  let S : Set ℝ := Ioo (-1 : ℝ) 1
  let F : ℕ → ℝ → ℂ := fun k t =>
    star xi ⬝ᵥ (matrixPolynomialDeriv (q k) (D + t • H) H *ᵥ xi)
  let F' : ℕ → ℝ → ℂ := fun k t =>
    star xi ⬝ᵥ (matrixPolynomialSecondDeriv (q k) (D + t • H) H *ᵥ xi)
  let G : ℝ → ℂ := fun t => deriv (fun u : ℝ =>
    star xi ⬝ᵥ (hermitianCFC f (D + u • H) *ᵥ xi)) t
  let G' : ℝ → ℂ := fun t => limUnder atTop (fun k => F' k t)
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hline (t : ℝ) : (D + t • H).IsHermitian := hD.add (hH.smul (IsSelfAdjoint.all t))
  have hCauchy : UniformCauchySeqOn F' atTop S := by
    exact uniformCauchySeqOn_quadratic_matrixPolynomialSecondDeriv hH hK p r q hqr hrp hp xi hspec
  have hpoint (t : ℝ) (ht : t ∈ S) : Tendsto (fun k => F' k t) atTop (𝓝 (G' t)) :=
    (hCauchy.cauchySeq ht).tendsto_limUnder
  have hUniform : TendstoUniformlyOn F' G' atTop S := hCauchy.tendstoUniformlyOn_of_tendsto hpoint
  have hderiv : ∀ᶠ k in atTop, ∀ t ∈ S, HasDerivAt (F k) (F' k t) t := by
    apply Eventually.of_forall
    intro k t _
    exact hasDerivAt_quadratic_matrixPolynomialDeriv_at (q k) D H xi t
  have hfg : ∀ t ∈ S, Tendsto (fun k => F k t) atTop (𝓝 (G t)) := by
    intro t ht
    have hmat := tendsto_matrixCFCDerivative_polynomial_of_approx hqr hr hq (hline t)
      (hspec t ht) H
    have hfun : (fun k => matrixCFCDerivative (fun x => (q k).eval x) (hline t) H) =
        (fun k => matrixPolynomialDeriv (q k) (D + t • H) H) := by
      funext k
      exact matrixCFCDerivative_polynomial (q k) (hline t) hH
    rw [hfun] at hmat
    have hquad := ((matrixQuadCLM xi).continuous.tendsto _).comp hmat
    have hG : G t = star xi ⬝ᵥ (matrixCFCDerivative f (hline t) H *ᵥ xi) :=
      (hasDerivAt_quadratic_hermitianCFC_at (contDiff_one_of_two hf) hD hH xi t).deriv
    rw [hG]
    simpa only [F, Function.comp_def, matrixQuadCLM_apply] using hquad
  have hzeroS : (0 : ℝ) ∈ S := by simp [S]
  have hmain := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hUniform hderiv hfg hzeroS
  have hdiv (x i j : Fin n) : Tendsto
      (fun k => divDiff2 (fun y => (q k).eval y) (d x) (d i) (d j)) atTop
      (𝓝 (divDiff2 f (d x) (d i) (d j))) :=
    tendsto_divDiff2_polynomial_of_approx hf hqr hrp hp hr hq (hd x) (hd i) (hd j)
  have hzero : Tendsto (fun k => F' k 0) atTop
      (𝓝 (2 * ∑ x, ∑ i, ∑ j, (divDiff2 f (d x) (d i) (d j) : ℂ) *
        star (xi i) * H i x * H x j * xi j)) := by
    simp only [F', zero_smul, add_zero, D]
    simp_rw [matrixPolynomialSecondDeriv_quadratic_diagonal]
    refine tendsto_const_nhds.mul ?_
    apply tendsto_finsetSum
    intro x _
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    have hofReal := (Complex.continuous_ofReal.tendsto (divDiff2 f (d x) (d i) (d j))).comp
      (hdiv x i j)
    simpa only [Function.comp_def] using
      (((hofReal.mul_const (star (xi i))).mul_const (H i x)).mul_const (H x j)).mul_const (xi j)
  have hG'0 : G' 0 = 2 * ∑ x, ∑ i, ∑ j, (divDiff2 f (d x) (d i) (d j) : ℂ) *
      star (xi i) * H i x * H x j * xi j := tendsto_nhds_unique (hpoint 0 hzeroS) hzero
  rw [hG'0] at hmain
  exact hmain

set_option maxHeartbeats 800000 in
/-- Second-order diagonal CFC quadratic form, matching Hansen's Definition 3.3 and
Lemma 3.4 (https://arxiv.org/html/1112.0098). The proof computes monomials using the
complete homogeneous sum, extends to polynomials, and approximates `f''` uniformly.
Two zero-anchored primitives give compact-uniform convergence of `f` and `f'`; the
second-derivative estimate makes the polynomial second quadratic forms uniformly Cauchy.
The general first CFC derivative identifies the pointwise limit on every recentered line. -/
theorem hasDerivAt_quadratic_hermitianCFC_diagonal {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (d : Fin n → ℝ) (H : CMatrix n)
    (hH : H.IsHermitian) (xi : Fin n → ℂ) :
    HasDerivAt
      (fun t : ℝ => deriv (fun u : ℝ =>
        star xi ⬝ᵥ (hermitianCFC f
          (Matrix.diagonal (fun i => (d i : ℂ)) + u • H) *ᵥ xi)) t)
      (2 * ∑ p, ∑ i, ∑ j,
        (divDiff2 f (d p) (d i) (d j) : ℂ) *
          star (xi i) * H i p * H p j * xi j) 0 := by
  by_cases hn : n = 0
  · subst n
    have hquad : (fun u : ℝ => star xi ⬝ᵥ (hermitianCFC f
        (Matrix.diagonal (fun i => (d i : ℂ)) + u • H) *ᵥ xi)) = fun _ => 0 := by
      funext u
      simp [dotProduct, Matrix.mulVec]
    have hfun : (fun t : ℝ => deriv (fun u : ℝ =>
        star xi ⬝ᵥ (hermitianCFC f
          (Matrix.diagonal (fun i => (d i : ℂ)) + u • H) *ᵥ xi)) t) = fun _ => 0 := by
      funext t
      rw [hquad]
      simp
    rw [hfun]
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  let R : ℝ := ‖D‖ + ‖H‖ + 1
  let K : Set ℝ := Icc (-R) R
  have hR : 0 < R := by dsimp [R]; positivity
  have h0 : (0 : ℝ) ∈ K := by
    constructor <;> dsimp [K, R] <;> linarith [norm_nonneg D, norm_nonneg H]
  have hpoly (k : ℕ) : ∃ p : ℝ[X], ∀ x ∈ K,
      |p.eval x - deriv (deriv f) x| < 1 / (k + 1 : ℝ) := by
    exact exists_polynomial_near_of_continuousOn (-R) R (deriv (deriv f))
      ((contDiff_deriv_of_two hf).continuous_deriv le_rfl).continuousOn
      (1 / (k + 1 : ℝ)) (by positivity)
  let p : ℕ → ℝ[X] := fun k => Classical.choose (hpoly k)
  have hpBound (k : ℕ) : ∀ x ∈ K, |(p k).eval x - deriv (deriv f) x| < 1 / (k + 1 : ℝ) :=
    Classical.choose_spec (hpoly k)
  let r : ℕ → ℝ[X] := fun k => anchoredPrimitive (deriv f) (p k)
  let q : ℕ → ℝ[X] := fun k => anchoredPrimitive f (r k)
  have hrp : ∀ k, (r k).derivative = p k := by intro k; simp [r]
  have hqr : ∀ k, (q k).derivative = r k := by intro k; simp [q]
  have hp : TendstoUniformlyOn (fun k x => (p k).eval x) (deriv (deriv f)) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδ := (Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε
    filter_upwards [eventually_atTop.mpr hδ] with k hk
    intro x hx
    have hk' : 1 / (k + 1 : ℝ) < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))]
        using hk
    rw [Real.dist_eq, abs_sub_comm]
    exact (hpBound k x hx).trans hk'
  have hr : TendstoUniformlyOn (fun k x => (r k).eval x) (deriv f) atTop K := by
    exact tendstoUniformlyOn_anchoredPrimitive (contDiff_deriv_of_two hf) hR.le p hp
  have hq : TendstoUniformlyOn (fun k x => (q k).eval x) f atTop K := by
    exact tendstoUniformlyOn_anchoredPrimitive (contDiff_one_of_two hf) hR.le r hr
  have hK : Convex ℝ K := convex_Icc _ _
  have hd : ∀ i, d i ∈ K := by
    intro i
    have hi : d i ∈ spectrum ℝ D := by
      change d i ∈ spectrum ℝ (Matrix.diagonal fun i => (d i : ℂ))
      rw [spectrum_real_diagonal]
      exact Set.mem_range_self i
    have hnorm := spectrum.norm_le_norm_of_mem hi
    rw [Real.norm_eq_abs] at hnorm
    have hR' : ‖D‖ ≤ R := by
      dsimp [R]
      linarith [norm_nonneg D, norm_nonneg H]
    have habs : |d i| ≤ R := hnorm.trans hR'
    exact abs_le.mp habs
  have hspec : ∀ t ∈ Ioo (-1 : ℝ) 1, spectrum ℝ (D + t • H) ⊆ K := by
    intro t ht x hx
    have hnorm := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at hnorm
    have hRsum : ‖D‖ + ‖H‖ ≤ R := by
      dsimp [R]
      linarith [norm_nonneg D, norm_nonneg H]
    have hnorm' : ‖D + t • H‖ ≤ ‖D‖ + ‖H‖ := by
      calc
        ‖D + t • H‖ ≤ ‖D‖ + ‖t • H‖ := norm_add_le _ _
        _ = ‖D‖ + |t| * ‖H‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖D‖ + ‖H‖ := by
          have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          nlinarith [norm_nonneg H]
    have habs : |x| ≤ R := hnorm.trans (hnorm'.trans hRsum)
    exact abs_le.mp habs
  exact hasDerivAt_quadratic_hermitianCFC_diagonal_of_approx hf hH hK p r q hqr hrp hp hr hq
    xi hd hspec

/-- Symmetry in the outer two arguments of the continuous second divided difference. -/
theorem divDiff2_comm_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t s r : ℝ) :
    divDiff2 f t s r = divDiff2 f s t r :=
  divDiff2_swap_left hf t s r

/-- Symmetry in the final two arguments of the continuous second divided difference. -/
theorem divDiff2_comm_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t s r : ℝ) :
    divDiff2 f t s r = divDiff2 f t r s :=
  divDiff2_swap_right hf t s r

end Tensorization
