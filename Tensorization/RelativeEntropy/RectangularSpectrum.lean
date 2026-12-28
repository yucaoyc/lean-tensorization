module

public import Tensorization.RelativeEntropy.Basic

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder _root_.Matrix

/-- Rectangular characteristic polynomials agree after adjoining the appropriate zero roots. -/
theorem charpoly_mul_conjTranspose_padding {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    Polynomial.X ^ n * (A * Aᴴ).charpoly =
      Polynomial.X ^ m * (Aᴴ * A).charpoly := by
  simpa only [Fintype.card_fin] using Matrix.charpoly_mul_comm' A Aᴴ

/-- The canonical Hermitian eigenvalues, retaining their multiplicities. -/
noncomputable def hermitianEigenvalueMultiset {n : ℕ}
    (A : CMatrix n) (hA : A.IsHermitian) : Multiset ℝ :=
  Multiset.map hA.eigenvalues Finset.univ.val

/-- The nonzero canonical Hermitian eigenvalues, retaining their multiplicities. -/
noncomputable def nonzeroHermitianEigenvalueMultiset {n : ℕ}
    (A : CMatrix n) (hA : A.IsHermitian) : Multiset ℝ := by
  classical
  exact (hermitianEigenvalueMultiset A hA).filter (· ≠ 0)

private theorem nonzeroHermitianEigenvalueMultiset_eq_roots {n : ℕ}
    (A : CMatrix n) (hA : A.IsHermitian) :
    nonzeroHermitianEigenvalueMultiset A hA =
      (A.charpoly.roots.map Complex.re).filter (· ≠ 0) := by
  classical
  unfold nonzeroHermitianEigenvalueMultiset hermitianEigenvalueMultiset
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  congr 2

/-- The nonzero Hermitian spectra of `A Aᴴ` and `Aᴴ A` agree with multiplicity,
including both rectangular dimension orders and zero dimensions. -/
theorem nonzeroHermitianEigenvalueMultiset_mul_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    nonzeroHermitianEigenvalueMultiset (A * Aᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self A) =
      nonzeroHermitianEigenvalueMultiset (Aᴴ * A)
        (Matrix.isHermitian_conjTranspose_mul_self A) := by
  classical
  rw [nonzeroHermitianEigenvalueMultiset_eq_roots,
    nonzeroHermitianEigenvalueMultiset_eq_roots]
  have hroots := congrArg Polynomial.roots (charpoly_mul_conjTranspose_padding A)
  have hleft : Polynomial.X ^ n * (A * Aᴴ).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hright : Polynomial.X ^ m * (Aᴴ * A).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.roots_mul hleft, Polynomial.roots_mul hright,
    Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hroots
  have hfiltered := congrArg
    (fun s : Multiset ℂ => (s.map Complex.re).filter (· ≠ 0)) hroots
  simpa [Multiset.map_nsmul, Multiset.filter_add, Multiset.filter_nsmul,
    Multiset.filter_singleton] using hfiltered

private theorem sum_map_filter_ne_zero (s : Multiset ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (s.map f).sum = ((s.filter (· ≠ 0)).map f).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      by_cases ha : a = 0
      · subst a
        simpa [hf] using ih
      · simpa [ha] using ih

private theorem entropy_eq_nonzero_multiset_sum {n : ℕ}
    (A : CMatrix n) (hA : A.IsHermitian) :
    vonNeumannEntropy A =
      ((nonzeroHermitianEigenvalueMultiset A hA).map Real.negMulLog).sum := by
  classical
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues A hA]
  change (Finset.univ.val.map (fun i => Real.negMulLog (hA.eigenvalues i))).sum = _
  rw [show (Finset.univ.val.map (fun i => Real.negMulLog (hA.eigenvalues i))) =
      (hermitianEigenvalueMultiset A hA).map Real.negMulLog by
    simp only [hermitianEigenvalueMultiset, Multiset.map_map, Function.comp_def]]
  exact sum_map_filter_ne_zero _ _ Real.negMulLog_zero

/-- Rectangular Gram matrices have the same von Neumann entropy. -/
theorem vonNeumannEntropy_mul_conjTranspose_comm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    vonNeumannEntropy (A * Aᴴ) = vonNeumannEntropy (Aᴴ * A) := by
  rw [entropy_eq_nonzero_multiset_sum (A * Aᴴ)
      (Matrix.isHermitian_mul_conjTranspose_self A),
    entropy_eq_nonzero_multiset_sum (Aᴴ * A)
      (Matrix.isHermitian_conjTranspose_mul_self A),
    nonzeroHermitianEigenvalueMultiset_mul_conjTranspose]

end

end Tensorization
