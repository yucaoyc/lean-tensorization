module

public import Tensorization.Core.Adjoint
public import Tensorization.Core.ChiSquare
public import Tensorization.Analysis.Loewner.Representation

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix
open MeasureTheory

/-- The two-sided Lyapunov resolvent superoperator. Real scalar coefficients
allow both endpoint parameters and act on arbitrary complex matrix directions. -/
def resolventSuperoperator {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ X : CMatrix n) : CMatrix n :=
  (1 - (s : ℝ)) • (X * σ) + (s : ℝ) • (σ * X)

/-- The spectral denominator `(1-s)*σⱼ+s*σᵢ`. -/
def resolventDenom {n : ℕ} (s : Set.Icc (0 : ℝ) 1) (d : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  (1 - (s : ℝ)) * d j + (s : ℝ) * d i

theorem spectralResolventDenom_pos {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (i j : Fin n) :
    0 < resolventDenom s d i j := by
  rcases eq_or_lt_of_le s.property.1 with hs | hs
  · have hs0 : (s : ℝ) = 0 := hs.symm
    simp [resolventDenom, hs0, hd]
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr s.property.2) (hd j).le)
      (mul_pos hs (hd i))

/-- Eigenbasis conjugation as a real star-algebra automorphism. -/
def eigenbasisConj {n : ℕ} (U : unitary (CMatrix n)) :
    CMatrix n ≃⋆ₐ[ℝ] CMatrix n :=
  Unitary.conjStarAlgAut ℝ (CMatrix n) (star U)

private theorem eigenbasisConj_apply {n : ℕ} (U : unitary (CMatrix n))
    (A : CMatrix n) :
    eigenbasisConj U A = (U : CMatrix n)ᴴ * A * U := by
  simp [eigenbasisConj, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
    Matrix.star_eq_conjTranspose]

private theorem unitary_mul_conjTranspose {n : ℕ} (U : unitary (CMatrix n)) :
    (U : CMatrix n) * (U : CMatrix n)ᴴ = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self U

private theorem unitary_conjTranspose_mul {n : ℕ} (U : unitary (CMatrix n)) :
    (U : CMatrix n)ᴴ * (U : CMatrix n) = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self U

private theorem trace_eigenbasisConj {n : ℕ} (U : unitary (CMatrix n))
    (A : CMatrix n) : Matrix.trace (eigenbasisConj U A) = Matrix.trace A := by
  rw [eigenbasisConj_apply, Matrix.trace_mul_cycle, unitary_mul_conjTranspose,
    Matrix.one_mul]

private theorem eigenbasisConj_eq_zero_iff {n : ℕ} (U : unitary (CMatrix n))
    (A : CMatrix n) : eigenbasisConj U A = 0 ↔ A = 0 := by
  have hU := unitary_mul_conjTranspose U
  constructor
  · intro h
    calc
      A = 1 * A * 1 := by simp
      _ = ((U : CMatrix n) * (U : CMatrix n)ᴴ) * A *
          ((U : CMatrix n) * (U : CMatrix n)ᴴ) := by rw [hU]
      _ = (U : CMatrix n) * eigenbasisConj U A * (U : CMatrix n)ᴴ := by
        simp only [eigenbasisConj_apply, Matrix.mul_assoc]
      _ = 0 := by rw [h]; simp
  · rintro rfl
    exact map_zero _

private theorem eigenbasisConj_self {n : ℕ} {σ : CMatrix n} (hσ : σ.IsHermitian) :
    eigenbasisConj hσ.eigenvectorUnitary σ =
      Matrix.diagonal (fun i => (hσ.eigenvalues i : ℂ)) := by
  have hUs := unitary_conjTranspose_mul hσ.eigenvectorUnitary
  calc
    eigenbasisConj hσ.eigenvectorUnitary σ = eigenbasisConj hσ.eigenvectorUnitary
        (Unitary.conjStarAlgAut ℂ (CMatrix n) hσ.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hσ.eigenvalues))) :=
      congrArg _ hσ.spectral_theorem
    _ = _ := by
      simp only [eigenbasisConj_apply, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Matrix.mul_assoc, hUs, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hUs, Matrix.one_mul]
      rfl

/-- The entrywise inverse in a supplied spectral basis. -/
noncomputable def spectralResolventInverse {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (d : Fin n → ℝ) (B : CMatrix n) : CMatrix n :=
  Matrix.of fun i j => B i j / (resolventDenom s d i j : ℂ)

/-- The inverse of `resolventSuperoperator`, constructed in the eigenbasis of
the positive-definite reference matrix. -/
noncomputable def resolventInverse {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ A : CMatrix n) (hσ : σ.PosDef) : CMatrix n :=
  let U := hσ.isHermitian.eigenvectorUnitary
  (U : CMatrix n) *
    spectralResolventInverse s hσ.isHermitian.eigenvalues (eigenbasisConj U A) *
    (U : CMatrix n)ᴴ

/-- The scalar quadratic form of the inverse resolvent in the spectral basis. -/
noncomputable def spectralResolventForm {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ A : CMatrix n) (hσ : σ.PosDef) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j) /
    resolventDenom s hσ.isHermitian.eigenvalues i j

/-- The total resolvent form, zero outside its positive-definite domain. -/
noncomputable def resolventForm {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ A : CMatrix n) : ℝ := by
  classical
  exact if hσ : σ.PosDef then spectralResolventForm s σ A hσ else 0

theorem resolventForm_eq_spectral {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    {σ A : CMatrix n} (hσ : σ.PosDef) :
    resolventForm s σ A = spectralResolventForm s σ A hσ := by
  classical
  rw [resolventForm, dite_eq_left hσ]

private theorem eigenbasisConj_resolventInverse {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ A : CMatrix n) (hσ : σ.PosDef) :
    eigenbasisConj hσ.isHermitian.eigenvectorUnitary (resolventInverse s σ A hσ) =
      spectralResolventInverse s hσ.isHermitian.eigenvalues
        (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A) := by
  have hUs := unitary_conjTranspose_mul hσ.isHermitian.eigenvectorUnitary
  simp only [resolventInverse, eigenbasisConj_apply, Matrix.mul_assoc, hUs,
    Matrix.mul_one]
  rw [← Matrix.mul_assoc, hUs, Matrix.one_mul]

/-- The spectral inverse is a genuine two-sided-resolvent inverse for every
matrix direction, including noncommuting and non-Hermitian directions. -/
theorem resolventSuperoperator_resolventInverse {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ A : CMatrix n) (hσ : σ.PosDef) :
    resolventSuperoperator s σ (resolventInverse s σ A hσ) = A := by
  let U := hσ.isHermitian.eigenvectorUnitary
  have hadd (X Y : CMatrix n) :
      eigenbasisConj U (X + Y) = eigenbasisConj U X + eigenbasisConj U Y := by
    exact map_add (eigenbasisConj U) X Y
  have hsmul (r : ℝ) (X : CMatrix n) :
      eigenbasisConj U (r • X) = r • eigenbasisConj U X := by
    simp [eigenbasisConj_apply]
  have hmul (X Y : CMatrix n) :
      eigenbasisConj U (X * Y) = eigenbasisConj U X * eigenbasisConj U Y := by
    exact map_mul (eigenbasisConj U) X Y
  apply (eigenbasisConj U).injective
  change eigenbasisConj U (resolventSuperoperator s σ (resolventInverse s σ A hσ)) =
    eigenbasisConj U A
  rw [resolventSuperoperator, hadd, hsmul, hsmul, hmul, hmul,
    eigenbasisConj_self, eigenbasisConj_resolventInverse]
  ext i j
  have hD := (spectralResolventDenom_pos s hσ.eigenvalues_pos i j).ne'
  have hDc : (resolventDenom s hσ.isHermitian.eigenvalues i j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hD
  simp only [spectralResolventInverse, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul]
  field_simp [hDc]
  simp only [resolventDenom]
  push_cast
  ring

/-- The real quadratic cost paired with the two-sided resolvent. -/
noncomputable def resolventCost {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ X : CMatrix n) : ℝ :=
  (Matrix.trace (Xᴴ * resolventSuperoperator s σ X)).re

private theorem trace_conjTranspose_mul_diagonal_right {n : ℕ}
    (C : CMatrix n) (d : Fin n → ℝ) :
    Matrix.trace (Cᴴ * (C * Matrix.diagonal (fun i => (d i : ℂ)))) =
      ∑ i, ∑ j, (d j : ℂ) * (Complex.normSq (C i j) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp [Matrix.diagonal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.normSq_eq_conj_mul_self]
  ring

private theorem trace_conjTranspose_mul_diagonal_left {n : ℕ}
    (C : CMatrix n) (d : Fin n → ℝ) :
    Matrix.trace (Cᴴ * (Matrix.diagonal (fun i => (d i : ℂ)) * C)) =
      ∑ i, ∑ j, (d i : ℂ) * (Complex.normSq (C i j) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp [Matrix.diagonal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- The resolvent cost is the diagonal weighted Hilbert–Schmidt sum. -/
theorem resolventCost_spectral {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ X : CMatrix n) (hσ : σ.PosDef) :
    resolventCost s σ X =
      ∑ i, ∑ j, resolventDenom s hσ.isHermitian.eigenvalues i j *
        Complex.normSq (eigenbasisConj hσ.isHermitian.eigenvectorUnitary X i j) := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let d := hσ.isHermitian.eigenvalues
  have hadd (Y Z : CMatrix n) :
      eigenbasisConj U (Y + Z) = eigenbasisConj U Y + eigenbasisConj U Z :=
    map_add _ _ _
  have hsmul (r : ℝ) (Y : CMatrix n) :
      eigenbasisConj U (r • Y) = r • eigenbasisConj U Y := by
    simp [eigenbasisConj_apply]
  have hmul (Y Z : CMatrix n) :
      eigenbasisConj U (Y * Z) = eigenbasisConj U Y * eigenbasisConj U Z :=
    map_mul _ _ _
  have hstar (Y : CMatrix n) : eigenbasisConj U Yᴴ = (eigenbasisConj U Y)ᴴ := by
    exact map_star _ _
  have hS : eigenbasisConj U (resolventSuperoperator s σ X) =
      (1 - (s : ℝ)) • (eigenbasisConj U X *
        Matrix.diagonal (fun i => (d i : ℂ))) +
      (s : ℝ) • (Matrix.diagonal (fun i => (d i : ℂ)) * eigenbasisConj U X) := by
    rw [resolventSuperoperator, hadd, hsmul, hsmul, hmul, hmul,
      eigenbasisConj_self]
  rw [resolventCost, ← trace_eigenbasisConj U, hmul, hstar, hS,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_conjTranspose_mul_diagonal_right,
    trace_conjTranspose_mul_diagonal_left]
  simp [resolventDenom, Complex.re_sum, Finset.mul_sum, add_mul,
    Finset.sum_add_distrib, mul_assoc]
  rfl

private theorem trace_conjTranspose_mul_entrywise {n : ℕ} (C D : CMatrix n) :
    Matrix.trace (Cᴴ * D) =
      ∑ i, ∑ j, (starRingEnd ℂ) (C i j) * D i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  rfl

private theorem scalar_resolvent_variational (a x : ℂ) {d : ℝ} (hd : 0 < d) :
    2 * ((starRingEnd ℂ) a * x).re - d * Complex.normSq x ≤
      Complex.normSq a / d := by
  rw [le_div_iff₀ hd]
  have hre := sq_nonneg (a.re - d * x.re)
  have him := sq_nonneg (a.im - d * x.im)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  nlinarith

private theorem scalar_resolvent_variational_eq (a : ℂ) {d : ℝ} (hd : 0 < d) :
    2 * ((starRingEnd ℂ) a * (a / (d : ℂ))).re -
        d * Complex.normSq (a / (d : ℂ)) = Complex.normSq a / d := by
  have hre := sq_nonneg (a.re - d * (a / (d : ℂ)).re)
  have him := sq_nonneg (a.im - d * (a / (d : ℂ)).im)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  simp only [Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  nlinarith

/-- Completing the square gives the inverse-resolvent variational upper bound
for every complex trial matrix. -/
theorem resolventForm_variational {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ A X : CMatrix n) (hσ : σ.PosDef) :
    2 * (Matrix.trace (Aᴴ * X)).re - resolventCost s σ X ≤ resolventForm s σ A := by
  let U := hσ.isHermitian.eigenvectorUnitary
  have hmul (Y Z : CMatrix n) :
      eigenbasisConj U (Y * Z) = eigenbasisConj U Y * eigenbasisConj U Z :=
    map_mul _ _ _
  have hstar (Y : CMatrix n) : eigenbasisConj U Yᴴ = (eigenbasisConj U Y)ᴴ := by
    exact map_star _ _
  rw [resolventForm_eq_spectral s hσ, ← trace_eigenbasisConj U (Aᴴ * X),
    hmul, hstar, trace_conjTranspose_mul_entrywise, resolventCost_spectral s σ X hσ]
  simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact scalar_resolvent_variational _ _ (spectralResolventDenom_pos s hσ.eigenvalues_pos i j)

/-- Equality in the variational formula holds at the explicit spectral inverse. -/
theorem resolventForm_variational_eq {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ A : CMatrix n) (hσ : σ.PosDef) :
    2 * (Matrix.trace (Aᴴ * resolventInverse s σ A hσ)).re -
      resolventCost s σ (resolventInverse s σ A hσ) = resolventForm s σ A := by
  let U := hσ.isHermitian.eigenvectorUnitary
  have hmul (Y Z : CMatrix n) :
      eigenbasisConj U (Y * Z) = eigenbasisConj U Y * eigenbasisConj U Z :=
    map_mul _ _ _
  have hstar (Y : CMatrix n) : eigenbasisConj U Yᴴ = (eigenbasisConj U Y)ᴴ := by
    exact map_star _ _
  rw [resolventForm_eq_spectral s hσ, ← trace_eigenbasisConj U
      (Aᴴ * resolventInverse s σ A hσ), hmul, hstar,
    trace_conjTranspose_mul_entrywise, resolventCost_spectral s σ _ hσ]
  dsimp [U]
  simp only [eigenbasisConj_resolventInverse, spectralResolventInverse,
    Matrix.of_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact scalar_resolvent_variational_eq _ (spectralResolventDenom_pos s hσ.eigenvalues_pos i j)

private theorem trace_re_mul_nonneg {n : ℕ} {P Q : CMatrix n}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (Matrix.trace (P * Q)).re := by
  let S := CFC.sqrt P
  have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hS : S.IsHermitian := hSpsd.isHermitian
  have hprod : (S * Q * S).PosSemidef := by
    simpa only [hS.eq] using hQ.conjTranspose_mul_mul_same S
  have htr := hprod.trace_nonneg
  have heq : Matrix.trace (P * Q) = Matrix.trace (S * Q * S) := by
    calc
      Matrix.trace (P * Q) = Matrix.trace ((S * S) * Q) := by
        rw [CFC.sqrt_mul_sqrt_self P hP.nonneg]
      _ = Matrix.trace (S * (S * Q)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((S * Q) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * Q * S) := rfl
  rw [heq]
  exact (Complex.nonneg_iff.mp htr).1

private theorem trace_re_mul_le_of_le {n : ℕ} {C D σ : CMatrix n}
    (h : C ≤ D) (hσ : σ.PosSemidef) :
    (Matrix.trace (C * σ)).re ≤ (Matrix.trace (D * σ)).re := by
  have hnon := trace_re_mul_nonneg h hσ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnon
  linarith

private theorem resolventCost_eq_left_right {n : ℕ} (s : Set.Icc (0 : ℝ) 1)
    (σ X : CMatrix n) :
    resolventCost s σ X = (1 - (s : ℝ)) * (Matrix.trace (Xᴴ * X * σ)).re +
      (s : ℝ) * (Matrix.trace (Xᴴ * σ * X)).re := by
  simp [resolventCost, resolventSuperoperator, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.mul_assoc]

/-- The two Schwarz inequalities give contraction of the resolvent cost after
pulling an output trial matrix back by the channel adjoint. -/
theorem resolventCost_adjoint_le {n m : ℕ} (E : QuantumChannel n m)
    (s : Set.Icc (0 : ℝ) 1) (σ : CMatrix n) (hσ : σ.PosDef) (Y : CMatrix m) :
    resolventCost s σ (E.adjoint Y) ≤ resolventCost s (E.apply σ) Y := by
  let Z := E.adjoint Y
  have hadj (C : CMatrix m) :
      Matrix.trace (E.adjoint C * σ) = Matrix.trace (C * E.apply σ) := by
    calc
      Matrix.trace (E.adjoint C * σ) = Matrix.trace (σ * E.adjoint C) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace (E.apply σ * C) := (E.adjoint_trace σ C).symm
      _ = Matrix.trace (C * E.apply σ) := Matrix.trace_mul_comm _ _
  have hleft : (Matrix.trace (Zᴴ * Z * σ)).re ≤
      (Matrix.trace (Yᴴ * Y * E.apply σ)).re := by
    calc
      _ ≤ (Matrix.trace (E.adjoint (Yᴴ * Y) * σ)).re :=
        trace_re_mul_le_of_le (E.schwarz Y) hσ.posSemidef
      _ = _ := by rw [hadj]
  have hright : (Matrix.trace (Zᴴ * σ * Z)).re ≤
      (Matrix.trace (Yᴴ * E.apply σ * Y)).re := by
    calc
      _ = (Matrix.trace (Z * Zᴴ * σ)).re :=
        congrArg Complex.re (Matrix.trace_mul_cycle Zᴴ σ Z)
      _ ≤ (Matrix.trace (E.adjoint (Y * Yᴴ) * σ)).re :=
        trace_re_mul_le_of_le (E.schwarz_right Y) hσ.posSemidef
      _ = (Matrix.trace (Y * Yᴴ * E.apply σ)).re := by rw [hadj]
      _ = _ := congrArg Complex.re (Matrix.trace_mul_cycle Yᴴ (E.apply σ) Y).symm
  rw [resolventCost_eq_left_right, resolventCost_eq_left_right]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr s.property.2))
    (mul_le_mul_of_nonneg_left hright s.property.1)

/-- Every weighted resolvent form contracts under every Kraus channel. -/
theorem resolventForm_dpi {n m : ℕ} (E : QuantumChannel n m)
    (s : Set.Icc (0 : ℝ) 1) (σ : CMatrix n) (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) (A : CMatrix n) :
    resolventForm s (E.apply σ) (E.apply A) ≤ resolventForm s σ A := by
  let Y := resolventInverse s (E.apply σ) (E.apply A) hEσ
  have hcost := resolventCost_adjoint_le E s σ hσ Y
  have hupper := resolventForm_variational s σ A (E.adjoint Y) hσ
  rw [← resolventForm_variational_eq s (E.apply σ) (E.apply A) hEσ]
  change 2 * (Matrix.trace ((E.apply A)ᴴ * Y)).re - resolventCost s (E.apply σ) Y ≤ _
  rw [E.adjoint_hs]
  exact (sub_le_sub_left hcost _).trans hupper

/-- Positivity of the scalar denominator in the coordinates used by the weight
representation. -/
theorem resolventScalarDenom_pos (s : Set.Icc (0 : ℝ) 1) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : 0 < (1 - (s : ℝ)) * y + (s : ℝ) * x := by
  rcases eq_or_lt_of_le s.property.1 with hs | hs
  · have hs0 : (s : ℝ) = 0 := hs.symm
    simp [hs0, hy]
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr s.property.2) hy.le) (mul_pos hs hx)

/-- Exact scaled scalar factor for the probability-integral representation:
`κ(x/y)/y = ∫ ((1-s)y+sx)⁻¹`, including the additional spectral weight `w`. -/
theorem WeightFunction.chiSq_weight_integral (kappa : WeightFunction)
    (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (hμ : ∀ x > 0, kappa.toFun x = ∫ (s : Set.Icc (0 : ℝ) 1),
      ((1 - (s : ℝ)) + (s : ℝ) * x)⁻¹ ∂(μ : Measure _))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℝ) :
    kappa.toFun (x / y) * w / y = ∫ (s : Set.Icc (0 : ℝ) 1),
      w * ((1 - (s : ℝ)) * y + (s : ℝ) * x)⁻¹ ∂(μ : Measure _) := by
  calc
    kappa.toFun (x / y) * w / y = ∫ (s : Set.Icc (0 : ℝ) 1),
        (((1 - (s : ℝ)) + (s : ℝ) * (x / y))⁻¹ * w) / y ∂(μ : Measure _) := by
      rw [integral_div, integral_mul_const, ← hμ (x / y) (div_pos hx hy)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with s
      have hD0 := resolventDenom_pos s.property (div_pos hx hy)
      have hD := resolventScalarDenom_pos s hx hy
      field_simp [hy.ne', hD0.ne', hD.ne']

/-- Integrability of each scalar spectral resolvent term. -/
theorem integrable_chiSq_resolvent_term (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℝ) :
    Integrable (fun (s : Set.Icc (0 : ℝ) 1) =>
      w * ((1 - (s : ℝ)) * y + (s : ℝ) * x)⁻¹) (μ : Measure _) := by
  have hInt := (integrable_resolvent_kernel (div_pos hx hy) μ).const_mul (w / y)
  apply hInt.congr
  filter_upwards with s
  have hD0 := resolventDenom_pos s.property (div_pos hx hy)
  have hD := resolventScalarDenom_pos s hx hy
  field_simp [hy.ne', hD0.ne', hD.ne']

private theorem spectralChiSqForm_eigenbasis {n : ℕ} (κ : ℝ → ℝ)
    (σ A : CMatrix n) (hσ : σ.PosDef) :
    spectralChiSqForm κ σ A hσ =
      ∑ i, ∑ j, κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
        Complex.normSq (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j) /
          hσ.isHermitian.eigenvalues j := by
  have hconj : (star hσ.isHermitian.eigenvectorUnitary : CMatrix n) * A *
      hσ.isHermitian.eigenvectorUnitary =
        eigenbasisConj hσ.isHermitian.eigenvectorUnitary A := by
    rw [eigenbasisConj_apply]
    rfl
  simp only [spectralChiSqForm, hconj]

/-- Integration of the scalar Löwner representation gives the spectral
chi-square form. No operator- or superoperator-valued integral is used. -/
theorem spectralChiSqForm_eq_integral {n : ℕ} (kappa : WeightFunction)
    (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (hμ : ∀ x > 0, kappa.toFun x = ∫ (s : Set.Icc (0 : ℝ) 1),
      ((1 - (s : ℝ)) + (s : ℝ) * x)⁻¹ ∂(μ : Measure _))
    (σ A : CMatrix n) (hσ : σ.PosDef) :
    spectralChiSqForm kappa.toFun σ A hσ =
      ∫ s, spectralResolventForm s σ A hσ ∂(μ : Measure _) := by
  rw [spectralChiSqForm_eigenbasis]
  unfold spectralResolventForm
  calc
    (∑ i, ∑ j, kappa.toFun
          (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
        Complex.normSq (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j) /
          hσ.isHermitian.eigenvalues j) =
        ∑ i, ∑ j, ∫ s, Complex.normSq
          (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j) /
          resolventDenom s hσ.isHermitian.eigenvalues i j ∂(μ : Measure _) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simpa only [resolventDenom, div_eq_mul_inv] using
        kappa.chiSq_weight_integral μ hμ (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)
          (Complex.normSq (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j))
    _ = ∑ i, ∫ s, ∑ j, Complex.normSq
          (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j) /
          resolventDenom s hσ.isHermitian.eigenvalues i j ∂(μ : Measure _) := by
      apply Finset.sum_congr rfl
      intro i _
      symm
      apply integral_finsetSum
      intro j _
      simpa only [resolventDenom, div_eq_mul_inv] using
        integrable_chiSq_resolvent_term μ (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)
          (Complex.normSq (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j))
    _ = _ := by
      symm
      apply integral_finsetSum
      intro i _
      apply integrable_finsetSum
      intro j _
      simpa only [resolventDenom, div_eq_mul_inv] using
        integrable_chiSq_resolvent_term μ (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)
          (Complex.normSq (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j))

private theorem integrable_spectralResolventForm {n : ℕ}
    (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (σ A : CMatrix n) (hσ : σ.PosDef) :
    Integrable (fun s => spectralResolventForm s σ A hσ) (μ : Measure _) := by
  unfold spectralResolventForm
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  simpa only [resolventDenom, div_eq_mul_inv] using
    integrable_chiSq_resolvent_term μ (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)
      (Complex.normSq (eigenbasisConj hσ.isHermitian.eigenvectorUnitary A i j))

/-- General quantum chi-square data processing for every weight in the paper's
class `eqn::set_K`, every rectangular Kraus channel, and every matrix direction. -/
theorem chiSqForm_dpi {n m : ℕ} (kappa : WeightFunction) (E : QuantumChannel n m)
    (σ : CMatrix n) (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef)
    (A : CMatrix n) :
    chiSqForm kappa.toFun (E.apply σ) (E.apply A) ≤ chiSqForm kappa.toFun σ A := by
  obtain ⟨μ, hμ⟩ := kappa.probability_integral_resolvent
  rw [chiSqForm_eq_spectral _ hEσ, chiSqForm_eq_spectral _ hσ,
    spectralChiSqForm_eq_integral kappa μ hμ _ _ hEσ,
    spectralChiSqForm_eq_integral kappa μ hμ _ _ hσ]
  apply integral_mono_ae
  · exact integrable_spectralResolventForm μ _ _ hEσ
  · exact integrable_spectralResolventForm μ _ _ hσ
  · filter_upwards with s
    rw [← resolventForm_eq_spectral s hEσ, ← resolventForm_eq_spectral s hσ]
    exact resolventForm_dpi E s σ hσ hEσ A

/-- State-direction form of `chiSqForm_dpi`, with `A = ρ - σ`. -/
theorem chiSqForm_state_dpi {n m : ℕ} (kappa : WeightFunction) (E : QuantumChannel n m)
    (σ ρ : CMatrix n) (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) :
    chiSqForm kappa.toFun (E.apply σ) (E.apply ρ - E.apply σ) ≤
      chiSqForm kappa.toFun σ (ρ - σ) := by
  simpa only [QuantumChannel.map_sub] using chiSqForm_dpi kappa E σ hσ hEσ (ρ - σ)

/-- Positivity of the weighted form follows from positivity of the weight on
positive ratios and positivity of every spectral denominator. -/
theorem chiSqForm_nonneg {n : ℕ} (kappa : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) : 0 ≤ chiSqForm kappa.toFun σ A := by
  rw [chiSqForm_eq_spectral _ hσ, spectralChiSqForm_eigenbasis]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg
    (mul_nonneg (kappa.positive (div_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j))).le
      (Complex.normSq_nonneg _)) (hσ.eigenvalues_pos j).le

/-- The form is strictly positive in every nonzero Hermitian direction. -/
theorem chiSqForm_pos {n : ℕ} (kappa : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) (_hA : A.IsHermitian) (hA : A ≠ 0) :
    0 < chiSqForm kappa.toFun σ A := by
  rw [chiSqForm_eq_spectral _ hσ, spectralChiSqForm_eigenbasis]
  let U := hσ.isHermitian.eigenvectorUnitary
  have hB : eigenbasisConj U A ≠ 0 := by
    intro h
    exact hA ((eigenbasisConj_eq_zero_iff U A).mp h)
  obtain ⟨i, j, hij⟩ : ∃ i j, eigenbasisConj U A i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hB
    ext i j
    exact h i j
  have hterm (i j : Fin n) : 0 ≤ kappa.toFun
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
      Complex.normSq (eigenbasisConj U A i j) / hσ.isHermitian.eigenvalues j :=
    div_nonneg
      (mul_nonneg (kappa.positive (div_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j))).le
        (Complex.normSq_nonneg _)) (hσ.eigenvalues_pos j).le
  apply Finset.sum_pos'
  · intro p _
    exact Finset.sum_nonneg fun q _ => hterm p q
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro q _
      exact hterm i q
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      exact div_pos (mul_pos
        (kappa.positive (div_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)))
        (Complex.normSq_pos.mpr hij)) (hσ.eigenvalues_pos j)

end

end Tensorization
