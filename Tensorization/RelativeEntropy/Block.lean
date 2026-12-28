module

public import Tensorization.RelativeEntropy.Spectral

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder _root_.Matrix

/-- The fixed reindexing of one auxiliary index and `N` lower indices as `Fin (N + 1)`. -/
def augmentedFinEquiv (N : ℕ) : Fin 1 ⊕ Fin N ≃ Fin (N + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 N))

/-- The auxiliary basis index. -/
def blockTop (N : ℕ) : Fin (N + 1) := augmentedFinEquiv N (Sum.inl 0)

/-- A lower-block basis index. -/
def blockLower {N : ℕ} (j : Fin N) : Fin (N + 1) := augmentedFinEquiv N (Sum.inr j)

@[simp] theorem augmentedFinEquiv_symm_top (N : ℕ) :
    (augmentedFinEquiv N).symm (blockTop N) = Sum.inl 0 :=
  (augmentedFinEquiv N).symm_apply_apply (Sum.inl 0)

@[simp] theorem augmentedFinEquiv_symm_lower {N : ℕ} (j : Fin N) :
    (augmentedFinEquiv N).symm (blockLower j) = Sum.inr j :=
  (augmentedFinEquiv N).symm_apply_apply (Sum.inr j)

@[simp] theorem blockLower_inj {N : ℕ} {i j : Fin N} :
    blockLower i = blockLower j ↔ i = j := by
  constructor
  · intro h
    have h' := (augmentedFinEquiv N).injective h
    injection h'
  · rintro rfl
    rfl

@[simp] theorem blockTop_ne_blockLower {N : ℕ} (j : Fin N) :
    blockTop N ≠ blockLower j := by
  intro h
  have := congrArg (augmentedFinEquiv N).symm h
  simp at this

@[simp] theorem blockLower_ne_blockTop {N : ℕ} (j : Fin N) :
    blockLower j ≠ blockTop N := (blockTop_ne_blockLower j).symm

/-- The block matrix `[a, v; vᴴ, B]`, transported through `augmentedFinEquiv`. -/
def blockMatrix (N : ℕ) (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N) : CMatrix (N + 1) :=
  Matrix.reindex (augmentedFinEquiv N) (augmentedFinEquiv N)
    (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 => a)
      (Matrix.of fun _ j => v j) (Matrix.of fun i _ => star (v i)) B)

@[simp] theorem blockMatrix_top_top {N : ℕ} (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N) :
    blockMatrix N a v B (blockTop N) (blockTop N) = a := by
  simp [blockMatrix, blockTop, Matrix.reindex_apply]

@[simp] theorem blockMatrix_top_lower {N : ℕ} (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N)
    (j : Fin N) : blockMatrix N a v B (blockTop N) (blockLower j) = v j := by
  simp [blockMatrix, blockTop, blockLower, Matrix.reindex_apply]

@[simp] theorem blockMatrix_lower_top {N : ℕ} (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N)
    (i : Fin N) : blockMatrix N a v B (blockLower i) (blockTop N) = star (v i) := by
  simp [blockMatrix, blockTop, blockLower, Matrix.reindex_apply]

@[simp] theorem blockMatrix_lower_lower {N : ℕ} (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N)
    (i j : Fin N) : blockMatrix N a v B (blockLower i) (blockLower j) = B i j := by
  simp [blockMatrix, blockLower, Matrix.reindex_apply]

/-- A matrix with the four prescribed block entries is the corresponding block matrix. -/
theorem eq_blockMatrix_of_apply {N : ℕ} {X : CMatrix (N + 1)}
    (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N)
    (h₁₁ : X (blockTop N) (blockTop N) = a)
    (h₁₂ : ∀ j, X (blockTop N) (blockLower j) = v j)
    (h₂₁ : ∀ i, X (blockLower i) (blockTop N) = star (v i))
    (h₂₂ : ∀ i j, X (blockLower i) (blockLower j) = B i j) :
    X = blockMatrix N a v B := by
  ext i j
  obtain ⟨i, rfl⟩ := (augmentedFinEquiv N).surjective i
  obtain ⟨j, rfl⟩ := (augmentedFinEquiv N).surjective j
  rcases i with i | i <;> rcases j with j | j
  · have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    exact h₁₁
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change X (blockTop N) (blockLower j) = blockMatrix N a v B (blockTop N) (blockLower j)
    rw [blockMatrix_top_lower]
    exact h₁₂ j
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change X (blockLower i) (blockTop N) = blockMatrix N a v B (blockLower i) (blockTop N)
    rw [blockMatrix_lower_top]
    exact h₂₁ i
  · change X (blockLower i) (blockLower j) = blockMatrix N a v B (blockLower i) (blockLower j)
    rw [blockMatrix_lower_lower]
    exact h₂₂ i j

/-- The restriction from the augmented space to its lower block. -/
def restriction (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℂ :=
  fun i j => if blockLower i = j then 1 else 0

@[simp] theorem restriction_apply {N : ℕ} (i : Fin N) (j : Fin (N + 1)) :
    restriction N i j = if blockLower i = j then 1 else 0 := rfl

/-- The lower restriction is a coisometry. -/
@[simp] theorem restriction_mul_conjTranspose (N : ℕ) :
    restriction N * (restriction N)ᴴ = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [restriction, Matrix.mul_apply]
  · have h' : blockLower i ≠ blockLower j := blockLower_inj.not.mpr h
    simp [restriction, Matrix.mul_apply, h, h']

/-- The auxiliary rank-one projection and the lower projection sum to the identity. -/
theorem block_completeness (N : ℕ) :
    Matrix.single (blockTop N) (blockTop N) (1 : ℂ) +
      (restriction N)ᴴ * restriction N = 1 := by
  ext i j
  obtain ⟨i, rfl⟩ := (augmentedFinEquiv N).surjective i
  obtain ⟨j, rfl⟩ := (augmentedFinEquiv N).surjective j
  rcases i with i | i <;> rcases j with j | j
  · have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    change (Matrix.single (blockTop N) (blockTop N) (1 : ℂ) +
      (restriction N)ᴴ * restriction N) (blockTop N) (blockTop N) = 1
    simp [restriction, Matrix.mul_apply, Matrix.single]
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (Matrix.single (blockTop N) (blockTop N) (1 : ℂ) +
      (restriction N)ᴴ * restriction N) (blockTop N) (blockLower j) =
        (1 : CMatrix (N + 1)) (blockTop N) (blockLower j)
    simp [restriction, Matrix.mul_apply, Matrix.single]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (Matrix.single (blockTop N) (blockTop N) (1 : ℂ) +
      (restriction N)ᴴ * restriction N) (blockLower i) (blockTop N) =
        (1 : CMatrix (N + 1)) (blockLower i) (blockTop N)
    simp [restriction, Matrix.mul_apply, Matrix.single]
  · change (Matrix.single (blockTop N) (blockTop N) (1 : ℂ) +
      (restriction N)ᴴ * restriction N) (blockLower i) (blockLower j) =
        (1 : CMatrix (N + 1)) (blockLower i) (blockLower j)
    by_cases h : i = j
    · subst j
      simp [restriction, Matrix.mul_apply, Matrix.single]
    · have h' : blockLower i ≠ blockLower j := blockLower_inj.not.mpr h
      have h'' : j ≠ i := Ne.symm h
      simp [restriction, Matrix.mul_apply, Matrix.single, h', h'']

@[simp] theorem restriction_blockMatrix {N : ℕ} (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N) :
    restriction N * blockMatrix N a v B * (restriction N)ᴴ = B := by
  ext i j
  simp [restriction, Matrix.mul_apply, Matrix.conjTranspose_apply]

@[simp] theorem restriction_apply_lower {N : ℕ} (X : CMatrix (N + 1)) (i j : Fin N) :
    (restriction N * X * (restriction N)ᴴ) i j = X (blockLower i) (blockLower j) := by
  simp [restriction, Matrix.mul_apply, Matrix.conjTranspose_apply]

@[simp] theorem trace_restriction {N : ℕ} (X : CMatrix (N + 1)) :
    Matrix.trace (restriction N * X * (restriction N)ᴴ) =
      ∑ i, X (blockLower i) (blockLower i) := by
  simp [Matrix.trace, restriction, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem trace_eq_top_add_lower {N : ℕ} (X : CMatrix (N + 1)) :
    Matrix.trace X = X (blockTop N) (blockTop N) +
      ∑ i, X (blockLower i) (blockLower i) := by
  calc
    Matrix.trace X = ∑ s : Fin 1 ⊕ Fin N,
        X (augmentedFinEquiv N s) (augmentedFinEquiv N s) :=
      ((augmentedFinEquiv N).sum_comp fun i => X i i).symm
    _ = X (blockTop N) (blockTop N) + ∑ i, X (blockLower i) (blockLower i) := by
      rw [Fintype.sum_sum_type]
      simp [blockTop, blockLower]

/-- The lower-block isometry applied to a matrix. -/
def lowerEmbed {N : ℕ} (X : CMatrix N) : CMatrix (N + 1) :=
  (restriction N)ᴴ * X * restriction N

@[simp] theorem lowerEmbed_eq_blockMatrix {N : ℕ} (X : CMatrix N) :
    lowerEmbed X = blockMatrix N 0 0 X := by
  apply eq_blockMatrix_of_apply
  · simp [lowerEmbed, restriction, Matrix.mul_apply]
  · intro j
    simp [lowerEmbed, restriction, Matrix.mul_apply]
  · intro i
    simp [lowerEmbed, restriction, Matrix.mul_apply]
  · intro i j
    simp [lowerEmbed, restriction, Matrix.mul_apply]

/-- The block sign-flip `diag(1,-1)`. -/
def blockSignFlip (N : ℕ) : CMatrix (N + 1) := blockMatrix N 1 0 (-1)

@[simp] theorem blockSignFlip_isHermitian (N : ℕ) : (blockSignFlip N).IsHermitian := by
  change (blockSignFlip N)ᴴ = blockSignFlip N
  ext i j
  obtain ⟨i, rfl⟩ := (augmentedFinEquiv N).surjective i
  obtain ⟨j, rfl⟩ := (augmentedFinEquiv N).surjective j
  rcases i with i | i <;> rcases j with j | j
  · have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    change (starRingEnd ℂ) (blockSignFlip N (blockTop N) (blockTop N)) =
      blockSignFlip N (blockTop N) (blockTop N)
    simp [blockSignFlip]
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (starRingEnd ℂ) (blockSignFlip N (blockLower j) (blockTop N)) =
      blockSignFlip N (blockTop N) (blockLower j)
    simp [blockSignFlip]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (starRingEnd ℂ) (blockSignFlip N (blockTop N) (blockLower i)) =
      blockSignFlip N (blockLower i) (blockTop N)
    simp [blockSignFlip]
  · change (starRingEnd ℂ) (blockSignFlip N (blockLower j) (blockLower i)) =
      blockSignFlip N (blockLower i) (blockLower j)
    by_cases h : i = j
    · subst j
      simp [blockSignFlip]
    · have h' : j ≠ i := Ne.symm h
      simp [blockSignFlip, h, h']

private theorem reindex_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B :=
  (Matrix.reindexRingEquiv ℂ e).map_mul A B

@[simp] theorem blockSignFlip_mul_self (N : ℕ) : blockSignFlip N * blockSignFlip N = 1 := by
  rw [blockSignFlip, blockMatrix, ← reindex_mul]
  ext i j
  obtain ⟨i, rfl⟩ := (augmentedFinEquiv N).surjective i
  obtain ⟨j, rfl⟩ := (augmentedFinEquiv N).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.reindex_apply, Matrix.fromBlocks_multiply, Matrix.mul_apply, Matrix.one_apply]

/-- Block dephasing represented as the average of conjugation by `1` and `diag(1,-1)`. -/
def blockDephase (N : ℕ) (ρ : CMatrix (N + 1)) : CMatrix (N + 1) :=
  (2 : ℝ)⁻¹ • (ρ + blockSignFlip N * ρ * (blockSignFlip N)ᴴ)

@[simp] theorem blockSignFlip_conj_blockMatrix {N : ℕ}
    (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N) :
    blockSignFlip N * blockMatrix N a v B * (blockSignFlip N)ᴴ =
      blockMatrix N a (-v) B := by
  rw [(blockSignFlip_isHermitian N).eq]
  unfold blockSignFlip blockMatrix
  rw [← reindex_mul, ← reindex_mul]
  ext i j
  obtain ⟨i, rfl⟩ := (augmentedFinEquiv N).surjective i
  obtain ⟨j, rfl⟩ := (augmentedFinEquiv N).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.reindex_apply, Matrix.fromBlocks_multiply, Matrix.mul_apply]

@[simp] theorem blockDephase_blockMatrix {N : ℕ}
    (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N) :
    blockDephase N (blockMatrix N a v B) = blockMatrix N a 0 B := by
  rw [blockDephase, blockSignFlip_conj_blockMatrix]
  apply eq_blockMatrix_of_apply
  · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      blockMatrix_top_top]
    norm_num
    ring
  · intro j
    simp
  · intro i
    simp
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      blockMatrix_lower_lower]
    norm_num
    ring

private theorem eq_blockMatrix_self {N : ℕ} {X : CMatrix (N + 1)} (hX : X.IsHermitian) :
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

/-- Every augmented density has the paper's `[1-x, v; vᴴ, xρ]` decomposition.
The zero-lower-trace branch uses positivity to force the lower and off-diagonal blocks to vanish. -/
theorem exists_block_decomposition {N : ℕ} (hN : 0 < N) {X : CMatrix (N + 1)}
    (hX : IsDensity X) :
    ∃ x : ℝ, ∃ ρ : CMatrix N, ∃ v : Fin N → ℂ,
      0 ≤ x ∧ x ≤ 1 ∧ IsDensity ρ ∧ X = blockMatrix N (1 - x) v (x • ρ) := by
  let B : CMatrix N := restriction N * X * (restriction N)ᴴ
  let x : ℝ := (Matrix.trace B).re
  let v : Fin N → ℂ := fun j => X (blockTop N) (blockLower j)
  have hB : B.PosSemidef := hX.1.mul_mul_conjTranspose_same (restriction N)
  have htop0 : 0 ≤ (X (blockTop N) (blockTop N)).re :=
    (Complex.nonneg_iff.mp hX.1.diag_nonneg).1
  have htopim : (X (blockTop N) (blockTop N)).im = 0 :=
    (Complex.nonneg_iff.mp hX.1.diag_nonneg).2.symm
  have htrace : (X (blockTop N) (blockTop N)).re + x = 1 := by
    have h := congrArg Complex.re hX.2
    rw [trace_eq_top_add_lower] at h
    simpa only [Complex.add_re, Complex.re_sum, Complex.one_re, ← trace_restriction,
      show x = (Matrix.trace (restriction N * X * (restriction N)ᴴ)).re from rfl] using h
  have hx0 : 0 ≤ x := (Complex.nonneg_iff.mp hB.trace_nonneg).1
  have hx1 : x ≤ 1 := by linarith
  have hBtrace_im : (Matrix.trace B).im = 0 :=
    (Complex.nonneg_iff.mp hB.trace_nonneg).2.symm
  have hBtrace : Matrix.trace B = (x : ℂ) := by
    apply Complex.ext <;> simp [x, hBtrace_im]
  have htop : X (blockTop N) (blockTop N) = 1 - (x : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      linarith
    · simp [htopim]
  have hBapply (i j : Fin N) : B i j = X (blockLower i) (blockLower j) :=
    restriction_apply_lower X i j
  by_cases hx : x = 0
  · have hB0 : B = 0 := by
      apply hB.trace_eq_zero_iff.mp
      rw [hBtrace, hx]
      simp
    have hv : v = 0 := by
      funext j
      have hlower : X (blockLower j) (blockLower j) = 0 := by
        rw [← hBapply, hB0]
        rfl
      have hbound := hX.normSq_apply_le_diag_re_mul_diag_re (blockTop N) (blockLower j)
      rw [hlower] at hbound
      simp only [Complex.zero_re, mul_zero] at hbound
      exact Complex.normSq_eq_zero.mp (le_antisymm hbound (Complex.normSq_nonneg _))
    refine ⟨x, maximallyMixed N, v, hx0, hx1, isDensity_maximallyMixed hN, ?_⟩
    have hBρ : B = x • maximallyMixed N := by simp [hB0, hx]
    rw [← htop, ← hBρ, hv]
    have hself := eq_blockMatrix_self hX.1.isHermitian
    change X = blockMatrix N (X (blockTop N) (blockTop N)) v B at hself
    rw [hv] at hself
    exact hself
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hρ : IsDensity (x⁻¹ • B) := by
      refine ⟨hB.smul (inv_nonneg.mpr hx0), ?_⟩
      rw [Matrix.trace_smul, hBtrace]
      simp [Complex.real_smul, hx]
    refine ⟨x, x⁻¹ • B, v, hx0, hx1, hρ, ?_⟩
    have hBρ : B = x • (x⁻¹ • B) := by
      rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
    rw [← htop, ← hBρ]
    exact eq_blockMatrix_self hX.1.isHermitian

end

end Tensorization
