module

public import Tensorization.Core.OperatorMonotone
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace Tensorization

open scoped ComplexOrder MatrixOrder Matrix Topology
open Filter Set

section HansenBlock

open scoped Matrix.Norms.L2Operator

def hansenRotation (n : ℕ) (u v : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (u • 1) (-v • 1) (v • 1) (u • 1)

theorem fromBlocks_sub {m n : ℕ} (A A' : CMatrix m)
    (B B' : Matrix (Fin m) (Fin n) ℂ) (C C' : Matrix (Fin n) (Fin m) ℂ)
    (D D' : CMatrix n) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

/-- The rotated two-block diagonal identity from the proof of Hansen's Theorem 2.1
in *The fast track to Löwner's theorem*, https://arxiv.org/html/1112.0098. -/
theorem hansenRotation_conj (n : ℕ) (u v : ℝ) (A B : CMatrix n) :
    star (hansenRotation n u v) * Matrix.fromBlocks A 0 0 B * hansenRotation n u v =
      Matrix.fromBlocks
        (u ^ 2 • A + v ^ 2 • B) ((u * v) • (B - A))
        ((u * v) • (B - A)) (v ^ 2 • A + u ^ 2 • B) := by
  unfold hansenRotation
  rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add]
  apply Matrix.ext_iff_blocks.mpr
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul] <;> module

theorem hansenRotation_mem_unitary (n : ℕ) {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    hansenRotation n u v ∈ unitary (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [← Matrix.fromBlocks_one]
  have hr := hansenRotation_conj n u v 1 1
  simp only [Matrix.fromBlocks_one, mul_one] at hr
  rw [hr]
  congr 1
  · rw [← add_smul, h, one_smul]
  · module
  · module
  · rw [← add_smul, add_comm (v ^ 2) (u ^ 2), h, one_smul]

theorem posDef_fromBlocks {m n : ℕ} {A : CMatrix m} {B : CMatrix n}
    (hA : A.PosDef) (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  have hPSD : (Matrix.fromBlocks A 0 0 B).PosSemidef := by
    let _ := hA.isUnit.invertible
    have hs := (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix (Fin m) (Fin n) ℂ) B hA).mpr
      (by simpa using hB.posSemidef)
    simpa using hs
  apply hPSD.posDef_iff_isUnit.mpr
  exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA.isUnit, hB.isUnit⟩

/-- The Schur-complement block estimate used in Hansen's Theorem 2.1:
`[[ε, E], [E*, l]]` is positive when `ε⁻¹ ‖E‖² ≤ l`. -/
theorem schur_block_posSemidef {n : ℕ} (E : CMatrix n)
    {ε l : ℝ} (hε : 0 < ε) (hl : ε⁻¹ * ‖E‖ ^ 2 ≤ l) :
    (Matrix.fromBlocks (algebraMap ℝ (CMatrix n) ε) E Eᴴ
      (algebraMap ℝ (CMatrix n) l)).PosSemidef := by
  have hεdef : (algebraMap ℝ (CMatrix n) ε).PosDef := posDef_algebraMap_real hε
  let _ := hεdef.isUnit.invertible
  rw [Matrix.PosDef.fromBlocks₁₁ E (algebraMap ℝ (CMatrix n) l) hεdef]
  have hinv : (algebraMap ℝ (CMatrix n) ε)⁻¹ = algebraMap ℝ (CMatrix n) ε⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, mul_inv_cancel₀ hε.ne', map_one]
  rw [hinv]
  have hnorm := CStarAlgebra.star_mul_le_algebraMap_norm_sq E
  have hle : Eᴴ * algebraMap ℝ (CMatrix n) ε⁻¹ * E ≤ algebraMap ℝ (CMatrix n) l := by
    calc
      Eᴴ * algebraMap ℝ (CMatrix n) ε⁻¹ * E = ε⁻¹ • (star E * E) := by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.star_eq_conjTranspose]
      _ ≤ ε⁻¹ • algebraMap ℝ (CMatrix n) (‖E‖ ^ 2) :=
        matrix_smul_le_smul_of_nonneg_left (ι := Fin n) (a := ε⁻¹)
          (A := star E * E) (B := algebraMap ℝ (CMatrix n) (‖E‖ ^ 2))
          hnorm (inv_nonneg.mpr hε.le)
      _ = algebraMap ℝ (CMatrix n) (ε⁻¹ * ‖E‖ ^ 2) := by
        rw [map_mul]
        exact Algebra.smul_def _ _
      _ ≤ algebraMap ℝ (CMatrix n) l := algebraMap_real_le_real hl
  exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)

/-- The perturbative matrix Jensen inequality from Hansen's Theorem 2.1. The proof
uses the rotation identity `hansenRotation_conj` and the Schur estimate
`schur_block_posSemidef`, with lower-right scalar block `2*l`. -/
theorem matrixMonotone_jensen_add {n : ℕ} {f : ℝ → ℝ} (hf : MatrixMonotone (2 * n) f)
    {A B : CMatrix n} (hA : A.PosDef) (hB : B.PosDef) {a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hε : 0 < ε) :
    a • hA.isHermitian.cfc f + b • hB.isHermitian.cfc f ≤
      (show (a • A + b • B + algebraMap ℝ (CMatrix n) ε).PosDef from
        ((convex_posDef n) hA hB ha hb hab).add (posDef_algebraMap_real hε)).isHermitian.cfc f := by
  let u := Real.sqrt a
  let v := Real.sqrt b
  let M : CMatrix n := a • A + b • B
  let N : CMatrix n := b • A + a • B
  let E : CMatrix n := (u * v) • (B - A)
  let l : ℝ := ‖N‖ + ε⁻¹ * ‖E‖ ^ 2 + 1
  let Cε : CMatrix n := M + algebraMap ℝ (CMatrix n) ε
  have hu : u ^ 2 = a := Real.sq_sqrt ha
  have hv : v ^ 2 = b := Real.sq_sqrt hb
  have huv : u ^ 2 + v ^ 2 = 1 := by rw [hu, hv, hab]
  have hN : N.IsHermitian := by
    exact ((hA.isHermitian.smul (IsSelfAdjoint.all b)).add
      (hB.isHermitian.smul (IsSelfAdjoint.all a)))
  have hE : E.IsHermitian := (hB.isHermitian.sub hA.isHermitian).smul (IsSelfAdjoint.all _)
  have hl : 0 < l := by
    dsimp [l]
    positivity
  have hNl : N ≤ algebraMap ℝ (CMatrix n) l := by
    calc
      N ≤ algebraMap ℝ (CMatrix n) ‖N‖ := IsSelfAdjoint.le_algebraMap_norm_self N hN.isSelfAdjoint
      _ ≤ algebraMap ℝ (CMatrix n) l := by
        apply algebraMap_real_le_real
        dsimp [l]
        have hnonneg : 0 ≤ ε⁻¹ * ‖E‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _)
        linarith
  have hεl : ε⁻¹ * ‖E‖ ^ 2 ≤ l := by
    dsimp [l]
    have hnonneg : 0 ≤ ε⁻¹ * ‖E‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _)
    linarith [norm_nonneg N]
  let V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := hansenRotation n u v
  let VU : unitary (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
    ⟨V, hansenRotation_mem_unitary n huv⟩
  let U : unitary (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := star VU
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks A 0 0 B
  let R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := (U : _) * D * star U
  let T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks Cε 0 0 (algebraMap ℝ (CMatrix n) (2 * l))
  have hD : D.PosDef := posDef_fromBlocks hA hB
  have hM : M.PosDef := (convex_posDef n) hA hB ha hb hab
  have hCε : Cε.PosDef := hM.add (posDef_algebraMap_real hε)
  have hR : R.PosDef := by
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := D) (U := (U : _))
      Unitary.isUnit_coe).mpr hD
  have hT : T.PosDef := posDef_fromBlocks hCε (posDef_algebraMap_real (by positivity))
  have hRT : R ≤ T := by
    have hεdef : (algebraMap ℝ (CMatrix n) ε).PosDef := posDef_algebraMap_real hε
    let _ := hεdef.isUnit.invertible
    have hSchur := schur_block_posSemidef (-E) hε (by simpa using hεl)
    have hcorr : (algebraMap ℝ (CMatrix n) l - (-E)ᴴ * (algebraMap ℝ (CMatrix n) ε)⁻¹ *
        (-E)).PosSemidef :=
      (Matrix.PosDef.fromBlocks₁₁ (-E) (algebraMap ℝ (CMatrix n) l) hεdef).mp hSchur
    have hres : (algebraMap ℝ (CMatrix n) l - N).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hNl)
    have hbottom : (algebraMap ℝ (CMatrix n) (2 * l) - N -
        (-E)ᴴ * (algebraMap ℝ (CMatrix n) ε)⁻¹ * (-E)).PosSemidef := by
      rw [show 2 * l = l + l by ring, map_add]
      have hsum := hcorr.add hres
      convert hsum using 1
      abel
    rw [Matrix.le_iff]
    have hdirect : (Matrix.fromBlocks (algebraMap ℝ (CMatrix n) ε) (-E) (-E)ᴴ
        (algebraMap ℝ (CMatrix n) (2 * l) - N)).PosSemidef := by
      exact (Matrix.PosDef.fromBlocks₁₁ (-E)
        (algebraMap ℝ (CMatrix n) (2 * l) - N) hεdef).mpr hbottom
    convert hdirect using 1
    dsimp [T, R, U, D, V, VU]
    simp only [star_star]
    rw [hansenRotation_conj, fromBlocks_sub]
    congr 1
    · dsimp [Cε, M]
      rw [hu, hv]
      abel
    · dsimp [E]
      abel
    · simp [hE.eq]
      rfl
    · dsimp [N]
      rw [hu, hv]
  have hf' : MatrixMonotone (n + n) f := by simpa [two_mul] using hf
  have hmono := matrixMonotone_of_equiv hf' finSumFinEquiv hR hT hRT
  rw [← hR.isHermitian.cfc_eq, ← hT.isHermitian.cfc_eq] at hmono
  have hUcfc := cfc_unitary_conjugate U hD.isHermitian f
  have hDcfc := cfc_fromBlocks hA.isHermitian hB.isHermitian f
  have hL : (algebraMap ℝ (CMatrix n) (2 * l)).PosDef :=
    posDef_algebraMap_real (by positivity)
  have hTcfc := cfc_fromBlocks (m := n) (n := n) (A := Cε)
    (B := algebraMap ℝ (CMatrix n) (2 * l)) hCε.isHermitian hL.isHermitian f
  rw [show R = (U : _) * D * star U from rfl, hUcfc, ← hD.isHermitian.cfc_eq, hDcfc] at hmono
  rw [show T = Matrix.fromBlocks Cε 0 0 (algebraMap ℝ (CMatrix n) (2 * l)) from rfl,
    hTcfc] at hmono
  have htop := toBlocks₁₁_le_of_le_fromBlocks hmono
  change a • hA.isHermitian.cfc f + b • hB.isHermitian.cfc f ≤ hCε.isHermitian.cfc f
  have hrot := hansenRotation_conj n u v (hA.isHermitian.cfc f) (hB.isHermitian.cfc f)
  dsimp [U, VU, V] at htop
  simp only [star_star] at htop
  rw [hrot] at htop
  simpa only [Matrix.toBlocks_fromBlocks₁₁, hu, hv] using htop

end HansenBlock

theorem matrixMonotone_two_monotoneOn {f : ℝ → ℝ} (hf : MatrixMonotone 2 f) :
    MonotoneOn f PH := by
  intro x hx y hy hxy
  let A : CMatrix 2 := algebraMap ℝ (CMatrix 2) x
  let B : CMatrix 2 := algebraMap ℝ (CMatrix 2) y
  have hA : A.PosDef := posDef_algebraMap_real hx
  have hB : B.PosDef := posDef_algebraMap_real hy
  have h := hf A B hA hB (algebraMap_real_le_real hxy)
  have h0 := h.diag_nonneg (i := 0)
  rw [← hA.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq,
    show A = algebraMap ℝ (CMatrix 2) x from rfl,
    show B = algebraMap ℝ (CMatrix 2) y from rfl, cfc_algebraMap, cfc_algebraMap] at h0
  simp [Matrix.algebraMap_matrix_apply] at h0
  exact_mod_cast h0

theorem matrixMonotone_two_jensen_add_scalar {f : ℝ → ℝ} (hf : MatrixMonotone 2 f)
    {x y a b ε : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hε : 0 < ε) :
    a * f x + b * f y ≤ f (a * x + b * y + ε) := by
  let A : CMatrix 1 := algebraMap ℝ (CMatrix 1) x
  let B : CMatrix 1 := algebraMap ℝ (CMatrix 1) y
  let C : CMatrix 1 := a • A + b • B + algebraMap ℝ (CMatrix 1) ε
  have hA : A.PosDef := posDef_algebraMap_real hx
  have hB : B.PosDef := posDef_algebraMap_real hy
  have hC : C.PosDef := ((convex_posDef 1) hA hB ha hb hab).add (posDef_algebraMap_real hε)
  have h := matrixMonotone_jensen_add hf hA hB ha hb hab hε
  change a • hA.isHermitian.cfc f + b • hB.isHermitian.cfc f ≤ hC.isHermitian.cfc f at h
  have h0 := h.diag_nonneg (i := 0)
  rw [← hA.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq, ← hC.isHermitian.cfc_eq,
    show A = algebraMap ℝ (CMatrix 1) x from rfl,
    show B = algebraMap ℝ (CMatrix 1) y from rfl, cfc_algebraMap, cfc_algebraMap] at h0
  have hCe : C = algebraMap ℝ (CMatrix 1) (a * x + b * y + ε) := by
    ext i j
    fin_cases i; fin_cases j; simp [C, A, B, Matrix.algebraMap_matrix_apply]
  rw [hCe, cfc_algebraMap] at h0
  simp [Matrix.algebraMap_matrix_apply] at h0
  exact_mod_cast h0

def rightLimit (f : ℝ → ℝ) (t : ℝ) : ℝ := sInf (f '' Ioi t)

theorem bddBelow_rightLimit_image {f : ℝ → ℝ} (hmono : MonotoneOn f PH) {t : ℝ}
    (ht : 0 < t) : BddBelow (f '' Ioi t) := by
  refine ⟨f (t / 2), ?_⟩
  rintro z ⟨y, hy, rfl⟩
  change t < y at hy
  exact hmono (show t / 2 ∈ PH from by change 0 < t / 2; positivity)
    (ht.trans hy) (by linarith [hy])

theorem tendsto_rightLimit {f : ℝ → ℝ} (hmono : MonotoneOn f PH) {t : ℝ} (ht : 0 < t) :
    Tendsto f (𝓝[>] t) (𝓝 (rightLimit f t)) := by
  exact MonotoneOn.tendsto_nhdsGT (hmono.mono (Ioi_subset_Ioi ht.le))
    (bddBelow_rightLimit_image hmono ht)

theorem rightLimit_le {f : ℝ → ℝ} (hmono : MonotoneOn f PH) {t y : ℝ}
    (ht : 0 < t) (hy : t < y) : rightLimit f t ≤ f y := by
  exact csInf_le (bddBelow_rightLimit_image hmono ht) (mem_image_of_mem f hy)

theorem tendsto_rightLimit_add_mul {f : ℝ → ℝ} (hmono : MonotoneOn f PH) {t k : ℝ}
    (ht : 0 < t) (hk : 0 < k) :
    Tendsto (fun ε => f (t + k * ε)) (𝓝[>] 0) (𝓝 (rightLimit f t)) := by
  apply (tendsto_rightLimit hmono ht).comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : ContinuousAt (fun ε : ℝ => t + k * ε) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lt_add_of_pos_right t (mul_pos hk hε)

theorem concaveOn_rightLimit_of_matrixMonotone_two {f : ℝ → ℝ} (hf : MatrixMonotone 2 f) :
    ConcaveOn ℝ PH (rightLimit f) := by
  let hmono := matrixMonotone_two_monotoneOn hf
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let z := a * x + b * y
  have hz : 0 < z := (convex_Ioi 0) hx hy ha hb hab
  have hlimx := tendsto_rightLimit_add_mul hmono hx (show 0 < (1 : ℝ) by norm_num)
  have hlimy := tendsto_rightLimit_add_mul hmono hy (show 0 < (1 : ℝ) by norm_num)
  have hlimz := tendsto_rightLimit_add_mul hmono hz (show 0 < (2 : ℝ) by norm_num)
  simp only [one_mul] at hlimx hlimy
  apply le_of_tendsto_of_tendsto ((hlimx.const_mul a).add (hlimy.const_mul b)) hlimz
  filter_upwards [self_mem_nhdsWithin] with ε hε
  calc
    a * f (x + ε) + b * f (y + ε) ≤ f (a * (x + ε) + b * (y + ε) + ε) :=
      matrixMonotone_two_jensen_add_scalar hf (add_pos hx hε) (add_pos hy hε) ha hb hab hε
    _ = f (z + 2 * ε) := by
      congr 1
      dsimp [z]
      linear_combination ε * hab

/-- Hansen's scalar part of Theorem 2.1, without a continuity or differentiability
hypothesis: two-matrix monotonicity gives concavity and continuity on `PH`. -/
theorem matrixMonotone_two_scalar {f : ℝ → ℝ} (hf : MatrixMonotone 2 f) :
    ConcaveOn ℝ PH f ∧ ContinuousOn f PH := by
  let hmono := matrixMonotone_two_monotoneOn hf
  let hRL := concaveOn_rightLimit_of_matrixMonotone_two hf
  have hEq : Set.EqOn (rightLimit f) f PH := by
    intro t ht
    apply le_antisymm
    · have hcont : ContinuousAt (fun ε : ℝ => t - ε) 0 := by fun_prop
      have hmap : Tendsto (fun ε : ℝ => t - ε) (𝓝[>] 0) (𝓝 t) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun ε => rightLimit f (t - ε)) (𝓝[>] 0)
          (𝓝 (rightLimit f t)) :=
        ((hRL.continuousOn isOpen_Ioi).continuousAt
          (isOpen_Ioi.mem_nhds ht)).tendsto.comp hmap
      apply le_of_tendsto hlim
      filter_upwards [nhdsGT_basis 0 |>.mem_of_mem ht] with ε hε
      exact rightLimit_le hmono (show 0 < t - ε by linarith [hε.2])
        (show t - ε < t by linarith [hε.1])
    · apply ge_of_tendsto (tendsto_rightLimit hmono ht)
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hmono ht (ht.trans hy) hy.le
  have hconc : ConcaveOn ℝ PH f := hRL.congr hEq
  exact ⟨hconc, hconc.continuousOn isOpen_Ioi⟩

theorem cfc_add_real {n : ℕ} {f : ℝ → ℝ} {C : CMatrix n} (hC : C.PosDef)
    (hcont : ContinuousOn f PH) {ε : ℝ} (hε : 0 < ε) :
    cfc f (C + algebraMap ℝ (CMatrix n) ε) = hC.isHermitian.cfc (fun x => f (x + ε)) := by
  have hspec : spectrum ℝ C ⊆ PH := by
    intro x hx
    rw [hC.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hC.eigenvalues_pos i
  have hshift : cfc (fun x : ℝ => x + ε) C = C + algebraMap ℝ (CMatrix n) ε := by
    rw [cfc_add C (fun x => x) (fun _ => ε) (by fun_prop) (by fun_prop),
      cfc_id' ℝ C hC.isHermitian.isSelfAdjoint, cfc_const ε C hC.isHermitian.isSelfAdjoint]
  have hfcomp : ContinuousOn f ((fun x : ℝ => x + ε) '' spectrum ℝ C) := by
    apply hcont.mono
    rintro x ⟨y, hy, rfl⟩
    exact add_pos (hspec hy) hε
  have hcomp := cfc_comp f (fun x : ℝ => x + ε) C hC.isHermitian.isSelfAdjoint hfcomp
    (by fun_prop)
  rw [← hshift, ← hcomp, hC.isHermitian.cfc_eq]
  rfl

theorem matrixConcave_of_two_mul {n : ℕ} {f : ℝ → ℝ} (hf : MatrixMonotone (2 * n) f)
    (hcont : ContinuousOn f PH) : MatrixConcave n f := by
  refine ⟨convex_posDef n, ?_⟩
  intro A hA B hB a b ha hb hab
  let C : CMatrix n := a • A + b • B
  let Cε : ℝ → CMatrix n := fun ε => C + algebraMap ℝ (CMatrix n) ε
  have hC : C.PosDef := (convex_posDef n) hA hB ha hb hab
  have hCε : ∀ {ε : ℝ}, 0 < ε → (Cε ε).PosDef := fun hε =>
    hC.add (posDef_algebraMap_real hε)
  have hlim : Tendsto (fun ε => hermitianCFC f (Cε ε)) (𝓝[>] 0)
      (𝓝 (hC.isHermitian.cfc f)) := by
    have hlim0 := tendsto_hermitian_cfc_eigenvalues hC.isHermitian
      (F := fun ε x => f (x + ε)) (f := f) (l := 𝓝[>] 0) (by
        intro i
        have hconti := (hcont (hC.isHermitian.eigenvalues i) (hC.eigenvalues_pos i)).continuousAt
          (isOpen_Ioi.mem_nhds (hC.eigenvalues_pos i))
        have hmap : Tendsto (fun ε : ℝ => hC.isHermitian.eigenvalues i + ε) (𝓝[>] 0)
            (𝓝 (hC.isHermitian.eigenvalues i)) := by
          have hcont : ContinuousAt (fun ε : ℝ => hC.isHermitian.eigenvalues i + ε) 0 := by
            fun_prop
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        simpa [Function.comp_def] using hconti.tendsto.comp hmap)
    apply hlim0.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hermitianCFC_eq _ (hCε hε).isHermitian, ← (hCε hε).isHermitian.cfc_eq,
      ← cfc_add_real hC hcont hε]
  have hJensen : ∀ᶠ ε in 𝓝[>] 0,
      a • hA.isHermitian.cfc f + b • hB.isHermitian.cfc f ≤ hermitianCFC f (Cε ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hermitianCFC_eq _ (hCε hε).isHermitian]
    simpa [Cε, C] using matrixMonotone_jensen_add hf hA hB ha hb hab hε
  change a • hermitianCFC f A + b • hermitianCFC f B ≤ hermitianCFC f C
  rw [hermitianCFC_eq _ hA.isHermitian, hermitianCFC_eq _ hB.isHermitian,
    hermitianCFC_eq _ hC.isHermitian]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hJensen

theorem cfc_neg_resolvent {n : ℕ} {A : CMatrix n} (hA : A.PosDef) {s : ℝ}
    (hs : 0 < s) : hA.isHermitian.cfc (fun x => -(s + x)⁻¹) =
      -Ring.inverse (algebraMap ℝ (CMatrix n) s + A) := by
  have hshift : cfc (fun x : ℝ => s + x) A = algebraMap ℝ (CMatrix n) s + A := by
    rw [cfc_add A (fun _ => s) (fun x => x) (by fun_prop) (by fun_prop),
      cfc_const s A hA.isHermitian.isSelfAdjoint, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  have hinv : cfc (fun x : ℝ => (s + x)⁻¹) A =
      Ring.inverse (algebraMap ℝ (CMatrix n) s + A) := by
    rw [cfc_inv (fun x : ℝ => s + x) A (by
      intro x hx
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (add_pos hs (hA.eigenvalues_pos i)).ne') (by fun_prop)
      hA.isHermitian.isSelfAdjoint, hshift]
  rw [← hA.isHermitian.cfc_eq, cfc_neg (fun x : ℝ => (s + x)⁻¹) A, hinv]

open scoped Matrix.Norms.L2Operator in
theorem matrixMonotone_neg_resolvent {n : ℕ} {s : ℝ} (hs : 0 < s) :
    MatrixMonotone n (fun x => -(s + x)⁻¹) := by
  intro A B hA hB hAB
  rw [cfc_neg_resolvent hA hs, cfc_neg_resolvent hB hs]
  have hSA : IsStrictlyPositive (algebraMap ℝ (CMatrix n) s + A) :=
    Matrix.isStrictlyPositive_iff_posDef.mpr ((posDef_algebraMap_real hs).add hA)
  have hSB : IsStrictlyPositive (algebraMap ℝ (CMatrix n) s + B) :=
    Matrix.isStrictlyPositive_iff_posDef.mpr ((posDef_algebraMap_real hs).add hB)
  have hinv : Ring.inverse (algebraMap ℝ (CMatrix n) s + B) ≤
      Ring.inverse (algebraMap ℝ (CMatrix n) s + A) :=
    CStarAlgebra.antitoneOn_ringInverse (A := CMatrix n) hSA hSB
      (add_le_add_right hAB (algebraMap ℝ (CMatrix n) s))
  exact neg_le_neg hinv

/-- Hansen, Theorem 2.1 and Corollary 2.2: operator monotonicity gives matrix
concavity directly from the two-block unitary argument, without regularization. -/
theorem operatorMonotone_concave {f : ℝ → ℝ} (hf : OperatorMonotone f) (n : ℕ) :
    MatrixConcave n f :=
  matrixConcave_of_two_mul (hf (2 * n)) (matrixMonotone_two_scalar (hf 2)).2

end Tensorization
