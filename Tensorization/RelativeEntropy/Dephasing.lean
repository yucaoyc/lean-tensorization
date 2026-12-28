module

public import Tensorization.RelativeEntropy.Augmented

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder _root_.Matrix

private theorem isHermitian_blockMatrix_zero {N : ℕ} (a : ℝ) {B : CMatrix N}
    (hB : B.IsHermitian) : (blockMatrix N a 0 B).IsHermitian := by
  let A : CMatrix 1 := Matrix.diagonal fun _ => (a : ℂ)
  have hA : A.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  exact (hA.fromBlocks (by
    ext i j
    simp [Matrix.conjTranspose_apply]) hB).reindex (augmentedFinEquiv N)

private theorem hermitianCFC_blockMatrix_zero {N : ℕ} (a : ℝ) {B : CMatrix N}
    (hB : B.IsHermitian) (f : ℝ → ℝ) :
    hermitianCFC f (blockMatrix N a 0 B) =
      blockMatrix N (f a) 0 (hermitianCFC f B) := by
  let A : CMatrix 1 := Matrix.diagonal fun _ => (a : ℂ)
  have hA : A.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hfrom : (Matrix.fromBlocks A 0 0 B).IsHermitian := hA.fromBlocks (by
    ext i j
    simp [Matrix.conjTranspose_apply]) hB
  have hblock := isHermitian_blockMatrix_zero a hB
  rw [hermitianCFC_eq _ hblock, hermitianCFC_eq _ hB, ← hblock.cfc_eq, ← hB.cfc_eq]
  unfold blockMatrix
  simp only [Pi.zero_apply, star_zero]
  change cfc f (Matrix.reindex (augmentedFinEquiv N) (augmentedFinEquiv N)
    (Matrix.fromBlocks A 0 0 B)) = Matrix.reindex (augmentedFinEquiv N)
      (augmentedFinEquiv N) (Matrix.fromBlocks
        (Matrix.diagonal fun _ : Fin 1 => (f a : ℂ)) 0 0 (cfc f B))
  rw [cfc_reindex _ hfrom, ← hfrom.cfc_eq, cfc_fromBlocks hA hB]
  have htop : hA.cfc f = Matrix.diagonal (fun _ : Fin 1 => (f a : ℂ)) := by
    rw [← hA.cfc_eq]
    exact Tensorization.cfc_diagonal (fun _ : Fin 1 => a) f
  rw [htop, hB.cfc_eq]

private theorem trace_blockMatrix_zero {N : ℕ} (a : ℂ) (B : CMatrix N) :
    Matrix.trace (blockMatrix N a 0 B) = a + Matrix.trace B := by
  rw [trace_eq_top_add_lower]
  simp [Matrix.trace]

private theorem reindex_mul_dephase {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B :=
  (Matrix.reindexRingEquiv ℂ e).map_mul A B

private theorem blockMatrix_zero_mul {N : ℕ} (a c : ℂ) (B D : CMatrix N) :
    blockMatrix N a 0 B * blockMatrix N c 0 D = blockMatrix N (a * c) 0 (B * D) := by
  unfold blockMatrix
  rw [← reindex_mul_dephase]
  ext i j
  obtain ⟨i, rfl⟩ := (augmentedFinEquiv N).surjective i
  obtain ⟨j, rfl⟩ := (augmentedFinEquiv N).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.reindex_apply, Matrix.fromBlocks_multiply, Matrix.mul_apply]

private theorem trace_hermitianCFC_smul {N : ℕ} (x : ℝ) {ρ : CMatrix N}
    (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    (Matrix.trace (hermitianCFC f (x • ρ))).re =
      ∑ i, f (x * hρ.eigenvalues i) := by
  have hxρ : (x • ρ).IsHermitian := hρ.smul (by rfl : IsSelfAdjoint x)
  calc
    (Matrix.trace (hermitianCFC f (x • ρ))).re =
        (Matrix.trace (hermitianCFC (fun r => f (x * r)) ρ)).re := by
      rw [hermitianCFC_eq _ hxρ, hermitianCFC_eq _ hρ, ← hxρ.cfc_eq, ← hρ.cfc_eq,
        cfc_comp_const_mul x f ρ
          (hf := by
            rw [hρ.spectrum_real_eq_range_eigenvalues]
            exact ((Set.finite_range _).image _).continuousOn f)
          (ha := hρ.isSelfAdjoint)]
    _ = ∑ i, f (x * hρ.eigenvalues i) := hermitianCFC_trace_re hρ _

private theorem trace_mul_log_smul {N : ℕ} {x : ℝ} (_hx : 0 ≤ x) {ρ : CMatrix N}
    (hρ : IsDensity ρ) :
    (Matrix.trace (hermitianCFC (fun r : ℝ => r * Real.log r) (x • ρ))).re =
      x * (Matrix.trace (hermitianCFC (fun r : ℝ => r * Real.log r) ρ)).re +
        x * Real.log x := by
  rw [trace_hermitianCFC_smul x hρ.1.isHermitian]
  have hpoint (r : ℝ) : x * r * Real.log (x * r) =
      x * (r * Real.log r) + x * Real.log x * r := by
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hr0 : r = 0
    · simp [hr0]
    rw [Real.log_mul hx0 hr0]
    ring
  simp_rw [hpoint]
  have hsum : ∑ i, hρ.1.isHermitian.eigenvalues i = 1 := hρ.sum_eigenvalues
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [hsum, hermitianCFC_trace_re hρ.1.isHermitian]
  ring

/-- The block sign flip as a unitary. -/
private def blockSignFlipUnitary (N : ℕ) : unitary (CMatrix (N + 1)) where
  val := blockSignFlip N
  property := by
    rw [Unitary.mem_iff]
    have hstar : star (blockSignFlip N) = blockSignFlip N := by
      simpa only [Matrix.star_eq_conjTranspose] using (blockSignFlip_isHermitian N).eq
    rw [hstar]
    exact ⟨blockSignFlip_mul_self N, blockSignFlip_mul_self N⟩

private theorem isDensity_signFlip {N : ℕ} {ρ : CMatrix (N + 1)} (hρ : IsDensity ρ) :
    IsDensity (blockSignFlip N * ρ * (blockSignFlip N)ᴴ) := by
  let U := blockSignFlipUnitary N
  have hUU : (blockSignFlip N)ᴴ * blockSignFlip N = 1 := by
    change (U : CMatrix (N + 1))ᴴ * (U : CMatrix (N + 1)) = 1
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  refine ⟨hρ.1.mul_mul_conjTranspose_same (blockSignFlip N), ?_⟩
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hρ.2]

private theorem blockDephase_eq_half_add {N : ℕ} (ρ : CMatrix (N + 1)) :
    blockDephase N ρ = (2 : ℝ)⁻¹ • ρ + (2 : ℝ)⁻¹ •
      (blockSignFlip N * ρ * (blockSignFlip N)ᴴ) := by
  rw [blockDephase, smul_add]

/-- Block dephasing is the two-unitary average and hence preserves density. -/
theorem isDensity_blockDephase {N : ℕ} {ρ : CMatrix (N + 1)} (hρ : IsDensity ρ) :
    IsDensity (blockDephase N ρ) := by
  rw [blockDephase_eq_half_add]
  have hflip := isDensity_signFlip hρ
  have hhalf : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by positivity
  refine ⟨(hρ.1.smul hhalf).add (hflip.1.smul hhalf), ?_⟩
  simp [Matrix.trace_add, Matrix.trace_smul, hρ.2, hflip.2, Complex.real_smul]
  norm_num

/-- Entropy increases under the special block sign-flip average, by finite entropy concavity. -/
theorem entropy_le_blockDephase {N : ℕ} {ρ : CMatrix (N + 1)} (hρ : IsDensity ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (blockDephase N ρ) := by
  let U := blockSignFlipUnitary N
  let τ : Fin 2 → CMatrix (N + 1) := ![ρ, blockSignFlip N * ρ * (blockSignFlip N)ᴴ]
  let p : Fin 2 → ℝ := ![(2 : ℝ)⁻¹, (2 : ℝ)⁻¹]
  have hτ : ∀ i, IsDensity (τ i) := by
    intro i
    fin_cases i
    · exact hρ
    · exact isDensity_signFlip hρ
  have hp0 : ∀ i, 0 ≤ p i := by intro i; fin_cases i <;> norm_num [p]
  have hpsum : ∑ i, p i = 1 := by norm_num [p, Fin.sum_univ_two]
  have hc := entropy_concave p τ hp0 hpsum hτ
  have hU : vonNeumannEntropy (blockSignFlip N * ρ * (blockSignFlip N)ᴴ) =
      vonNeumannEntropy ρ := by
    simpa only [U, blockSignFlipUnitary, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      vonNeumannEntropy_unitary_conjugate hρ.1.isHermitian U
  have hmean : (∑ i, p i • τ i) = blockDephase N ρ := by
    simp [p, τ, Fin.sum_univ_two, blockDephase_eq_half_add]
  rw [hmean] at hc
  simp only [p, τ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rw [hU] at hc
  linarith

private theorem eq_blockMatrix_for_dephase {N : ℕ} {X : CMatrix (N + 1)}
    (hX : X.IsHermitian) :
    X = blockMatrix N (X (blockTop N) (blockTop N))
      (fun j => X (blockTop N) (blockLower j))
      (restriction N * X * (restriction N)ᴴ) := by
  apply eq_blockMatrix_of_apply
  · rfl
  · intro j
    rfl
  · intro i
    have h := congr_fun (congr_fun hX.eq (blockLower i)) (blockTop N)
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using h.symm
  · intro i j
    exact (restriction_apply_lower X i j).symm

private theorem blockDephase_diag {N : ℕ} {X : CMatrix (N + 1)} (hX : X.IsHermitian)
    (i : Fin (N + 1)) : blockDephase N X i i = X i i := by
  have hdeph : blockDephase N X = blockMatrix N (X (blockTop N) (blockTop N)) 0
      (restriction N * X * (restriction N)ᴴ) := by
    calc
      blockDephase N X = blockDephase N (blockMatrix N (X (blockTop N) (blockTop N))
          (fun j => X (blockTop N) (blockLower j))
          (restriction N * X * (restriction N)ᴴ)) := congrArg (blockDephase N)
        (eq_blockMatrix_for_dephase hX)
      _ = _ := blockDephase_blockMatrix _ _ _
  rw [hdeph]
  obtain ⟨i, rfl⟩ := (augmentedFinEquiv N).surjective i
  rcases i with i | i
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact blockMatrix_top_top _ _ _
  · exact (blockMatrix_lower_lower _ _ _ _ _).trans (restriction_apply_lower X i i)

/-- The exact cross-term cancellation for the block-diagonal logarithm of `sigmaHat`. -/
theorem quantumRelativeEntropy_sub_blockDephase_sigmaHat {N : ℕ} (ε : ℝ)
    {ρ : CMatrix (N + 1)} (hρ : IsDensity ρ) :
    quantumRelativeEntropy ρ (sigmaHat N ε) -
        quantumRelativeEntropy (blockDephase N ρ) (sigmaHat N ε) =
      vonNeumannEntropy (blockDephase N ρ) - vonNeumannEntropy ρ := by
  rw [sigmaHat, quantumRelativeEntropy_diagonal_right hρ,
    quantumRelativeEntropy_diagonal_right (isDensity_blockDephase hρ)]
  have hsum : (∑ i, (blockDephase N ρ i i).re * Real.log (sigmaHatValue N ε i)) =
      ∑ i, (ρ i i).re * Real.log (sigmaHatValue N ε i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [blockDephase_diag hρ.1.isHermitian]
  rw [hsum]
  ring

/-- Special dephasing contracts relative entropy to `sigmaHat`; no general quantum DPI is used. -/
theorem quantumRelativeEntropy_blockDephase_sigmaHat_le {N : ℕ} (ε : ℝ)
    {ρ : CMatrix (N + 1)} (hρ : IsDensity ρ) :
    quantumRelativeEntropy (blockDephase N ρ) (sigmaHat N ε) ≤
      quantumRelativeEntropy ρ (sigmaHat N ε) := by
  have h := quantumRelativeEntropy_sub_blockDephase_sigmaHat ε hρ
  linarith [entropy_le_blockDephase hρ]

private theorem binaryKL_expansion {x ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    binaryKL x ε = x * Real.log x - x * Real.log ε +
      (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - ε) := by
  rw [binaryKL, mul_klFun_div hε0, mul_klFun_div (sub_pos.mpr hε1)]
  ring

/-- Exact block denominator formula from the proof of `lem::eta_kl` in arXiv:2608.13204,
including both endpoint conventions. -/
theorem quantumRelativeEntropy_blockDephase_sigmaHat_block {N : ℕ} (hN : 0 < N)
    {x ε : ℝ} (hx : 0 ≤ x) (_hx1 : x ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {ρ : CMatrix N} (hρ : IsDensity ρ) (v : Fin N → ℂ) :
    quantumRelativeEntropy
        (blockDephase N (blockMatrix N (1 - x) v (x • ρ))) (sigmaHat N ε) =
      binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed N) := by
  have hxρ : (x • ρ).IsHermitian := hρ.1.isHermitian.smul (by rfl : IsSelfAdjoint x)
  rw [blockDephase_blockMatrix, quantumRelativeEntropy]
  have htop : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by simp
  rw [htop]
  rw [hermitianCFC_blockMatrix_zero (1 - x) hxρ]
  rw [matrixLog_sigmaHat, blockMatrix_zero_mul]
  rw [trace_blockMatrix_zero, trace_blockMatrix_zero]
  have hfirst := trace_mul_log_smul hx hρ
  have hlog : (Matrix.trace (x • ρ * (Real.log (ε / N) • (1 : CMatrix N)))).re =
      x * Real.log (ε / N) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, hρ.2]
    simp
    ring
  simp only [Complex.add_re, Complex.ofReal_re]
  rw [hlog, hfirst]
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hD : quantumRelativeEntropy ρ (maximallyMixed N) = Real.log N +
      ∑ i, hρ.1.isHermitian.eigenvalues i * Real.log (hρ.1.isHermitian.eigenvalues i) := by
    rw [quantumRelativeEntropy_maximallyMixed hN hρ,
      vonNeumannEntropy_eq_sum_negMulLog_eigenvalues ρ hρ.1.isHermitian]
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [hermitianCFC_trace_re hρ.1.isHermitian]
  rw [binaryKL_expansion hε0 hε1, Real.log_div hε0.ne' (Nat.cast_ne_zero.mpr hN.ne')]
  rw [hD]
  ring

end

end Tensorization
