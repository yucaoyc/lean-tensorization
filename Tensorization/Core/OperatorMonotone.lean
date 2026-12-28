module

public import Tensorization.Core.Matrix
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.FunctionTopology
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Order.Monotone

@[expose] public section

noncomputable section

namespace Tensorization

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix Topology
open Filter Set

abbrev PH := Set.Ioi (0 : ℝ)

def extendPH (f : PH → ℝ) : ℝ → ℝ :=
  fun x => if hx : 0 < x then f ⟨x, hx⟩ else 0

def MatrixMonotone (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (A B : CMatrix n) (hA : A.PosDef) (hB : B.PosDef), A ≤ B →
    hA.isHermitian.cfc f ≤ hB.isHermitian.cfc f

def OperatorMonotone (f : ℝ → ℝ) : Prop := ∀ n, MatrixMonotone n f

/-- The normalized positive operator-antitone weights used for quantum chi-square divergences.
This is `eqn::set_K` in arXiv:1904.06562, including `x * κ(x) = κ(x⁻¹)`. -/
structure WeightFunction where
  toFun : ℝ → ℝ
  positive : ∀ {x : ℝ}, 0 < x → 0 < toFun x
  neg_operatorMonotone : OperatorMonotone (-toFun)
  normalized : toFun 1 = 1
  inversion : ∀ {x : ℝ}, 0 < x → x * toFun x = toFun x⁻¹

noncomputable def hermitianCFC {n : ℕ} (f : ℝ → ℝ) (A : CMatrix n) : CMatrix n :=
  if hA : A.IsHermitian then hA.cfc f else 0

def MatrixConcave (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ {A : CMatrix n | A.PosDef} (hermitianCFC f)

def MatrixConvex (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ {A : CMatrix n | A.PosDef} (hermitianCFC f)

@[simp] theorem extendPH_of_pos (f : PH → ℝ) (x : PH) : extendPH f x = f x := by
  change (if hx : 0 < (x : ℝ) then f ⟨x, hx⟩ else 0) = f x
  have hx : 0 < (x : ℝ) := x.property
  rw [dite_eq_left hx]

theorem hermitianCFC_eq {n : ℕ} (f : ℝ → ℝ) {A : CMatrix n} (hA : A.IsHermitian) :
    hermitianCFC f A = hA.cfc f := by
  simp [hermitianCFC, hA]

theorem convex_posDef (n : ℕ) : Convex ℝ {A : CMatrix n | A.PosDef} := by
  rw [convex_iff_forall_pos]
  intro A hA B hB a b ha hb _
  exact (hA.smul ha).add (hB.smul hb)

lemma continuousOn_matrix_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

theorem cfc_le_cfc_of_eigenvalues {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) (h : ∀ i, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i)) :
    hA.cfc f ≤ hA.cfc g := by
  rw [← hA.cfc_eq, ← hA.cfc_eq,
    cfc_le_iff f g A (continuousOn_matrix_spectrum A f) (continuousOn_matrix_spectrum A g)
      hA.isSelfAdjoint]
  intro x hx
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact h i

theorem tendsto_hermitian_cfc_eigenvalues {ι : Type*} {l : Filter ι} {n : ℕ}
    {A : CMatrix n} (hA : A.IsHermitian) {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ i, Tendsto (fun k => F k (hA.eigenvalues i)) l (𝓝 (f (hA.eigenvalues i)))) :
    Tendsto (fun k => hA.cfc (F k)) l (𝓝 (hA.cfc f)) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply Filter.Tendsto.mul
  · apply Filter.Tendsto.mul tendsto_const_nhds
    have hvec : Tendsto (fun k i => (F k (hA.eigenvalues i) : ℂ)) l
        (𝓝 (fun i => (f (hA.eigenvalues i) : ℂ))) := by
      rw [tendsto_pi_nhds]
      intro i
      exact (Complex.continuous_ofReal.tendsto (f (hA.eigenvalues i))).comp (h i)
    have hcont : Continuous (fun d : Fin n → ℂ => Matrix.diagonal d) :=
      Continuous.matrix_diagonal continuous_id
    simpa [Function.comp_def] using (hcont.tendsto _).comp hvec
  · exact tendsto_const_nhds

theorem tendsto_hermitian_cfc {ι : Type*} {l : Filter ι} {n : ℕ} {A : CMatrix n}
    (hA : A.IsHermitian) {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ x, Tendsto (fun k => F k x) l (𝓝 (f x))) :
    Tendsto (fun k => hA.cfc (F k)) l (𝓝 (hA.cfc f)) := by
  apply tendsto_hermitian_cfc_eigenvalues hA
  intro i
  exact h (hA.eigenvalues i)

theorem matrixMonotone_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {n : ℕ} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ k, MatrixMonotone n (F k)) (h : ∀ x, Tendsto (fun k => F k x) l (𝓝 (f x))) :
    MatrixMonotone n f := by
  intro A B hA hB hAB
  exact le_of_tendsto_of_tendsto (tendsto_hermitian_cfc hA.isHermitian h)
    (tendsto_hermitian_cfc hB.isHermitian h)
    (.of_forall fun k => hF k A B hA hB hAB)

theorem matrixConcave_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {n : ℕ} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ k, MatrixConcave n (F k)) (h : ∀ x, Tendsto (fun k => F k x) l (𝓝 (f x))) :
    MatrixConcave n f := by
  refine ⟨convex_posDef n, ?_⟩
  intro A hA B hB a b ha hb hab
  have hC : (a • A + b • B).PosDef := (convex_posDef n) hA hB ha hb hab
  have hlim : Tendsto (fun k => hermitianCFC (F k) (a • A + b • B)) l
      (𝓝 (hermitianCFC f (a • A + b • B))) := by
    simpa only [hermitianCFC_eq _ hC.isHermitian] using
      tendsto_hermitian_cfc hC.isHermitian h
  have hlimA : Tendsto (fun k => hermitianCFC (F k) A) l (𝓝 (hermitianCFC f A)) := by
    simpa only [hermitianCFC_eq _ hA.isHermitian] using
      tendsto_hermitian_cfc hA.isHermitian h
  have hlimB : Tendsto (fun k => hermitianCFC (F k) B) l (𝓝 (hermitianCFC f B)) := by
    simpa only [hermitianCFC_eq _ hB.isHermitian] using
      tendsto_hermitian_cfc hB.isHermitian h
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.smul hlimA).add
    (tendsto_const_nhds.smul hlimB)) hlim
  filter_upwards [] with k
  simpa only [hermitianCFC_eq _ hC.isHermitian, hermitianCFC_eq _ hA.isHermitian,
    hermitianCFC_eq _ hB.isHermitian] using (hF k).2 hA hB ha hb hab

theorem matrixMonotone_id (n : ℕ) : MatrixMonotone n id := by
  intro A B hA hB hAB
  rw [← hA.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq,
    cfc_id ℝ A hA.isHermitian.isSelfAdjoint, cfc_id ℝ B hB.isHermitian.isSelfAdjoint]
  exact hAB

theorem matrixMonotone_const_one (n : ℕ) : MatrixMonotone n (fun _ => 1) := by
  intro A B hA hB _
  rw [← hA.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq,
    cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint,
    cfc_const_one ℝ B hB.isHermitian.isSelfAdjoint]

theorem posDef_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} (hA : A.PosDef) : (Matrix.reindex e e A).PosDef := by
  simpa only [Matrix.reindex_apply] using hA.submatrix e.symm.injective

theorem posSemidef_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {A B : Matrix ι ι ℂ} :
    Matrix.reindex e e A ≤ Matrix.reindex e e B ↔ A ≤ B := by
  change ((Matrix.reindex e e B - Matrix.reindex e e A).PosSemidef) ↔ (B - A).PosSemidef
  change (((B - A).submatrix e.symm e.symm).PosSemidef) ↔ (B - A).PosSemidef
  exact Matrix.posSemidef_submatrix_equiv e.symm

theorem cfc_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.reindex e e A) = Matrix.reindex e e (hA.cfc f) := by
  let φ := Matrix.reindexStarAlgEquiv ℝ ℂ e
  have hφA : IsSelfAdjoint (φ A) := hA.isSelfAdjoint.map φ
  have hφ : Continuous φ := by
    apply continuous_matrix
    intro i j
    change Continuous (fun X : Matrix ι ι ℂ => X (e.symm i) (e.symm j))
    exact continuous_id.matrix_elem _ _
  have hmap := φ.toStarAlgHom.map_cfc f A (continuousOn_matrix_spectrum A f) hφ
    hA.isSelfAdjoint hφA
  rw [hA.cfc_eq] at hmap
  exact hmap.symm

theorem cfc_unitary_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((U : Matrix ι ι ℂ) * A * star U) =
      (U : Matrix ι ι ℂ) * hA.cfc f * star U := by
  let φ := (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℂ)) U
  have hφA : IsSelfAdjoint (φ A) := hA.isSelfAdjoint.map φ
  have hφ : Continuous φ := by
    change Continuous (fun X : Matrix ι ι ℂ => (U : Matrix ι ι ℂ) * X * star U)
    fun_prop
  have hmap := φ.toStarAlgHom.map_cfc f A (continuousOn_matrix_spectrum A f) hφ
    hA.isSelfAdjoint hφA
  rw [hA.cfc_eq] at hmap
  change cfc f (φ A) = φ (hA.cfc f)
  exact hmap.symm

def fromBlocksStarAlgHom (m n : ℕ) :
    CMatrix m × CMatrix n →⋆ₐ[ℝ] Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ where
  toFun X := Matrix.fromBlocks X.1 0 0 X.2
  map_one' := Matrix.fromBlocks_one
  map_mul' X Y := by simp [Matrix.fromBlocks_multiply]
  map_zero' := Matrix.fromBlocks_zero
  map_add' X Y := by ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  commutes' r := by
    ext (i | i) (j | j) <;>
      simp [Matrix.fromBlocks, Matrix.algebraMap_matrix_apply]
  map_star' X := by
    change Matrix.fromBlocks X.1ᴴ 0 0 X.2ᴴ = (Matrix.fromBlocks X.1 0 0 X.2)ᴴ
    simp [Matrix.fromBlocks_conjTranspose]

theorem cfc_fromBlocks {m n : ℕ} {A : CMatrix m} {B : CMatrix n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (hA.cfc f) 0 0 (hB.cfc f) := by
  let φ := fromBlocksStarAlgHom m n
  have hφ : Continuous φ := by
    change Continuous (fun X : CMatrix m × CMatrix n => Matrix.fromBlocks X.1 0 0 X.2)
    apply continuous_matrix
    intro i j
    cases i <;> cases j
    · exact continuous_fst.matrix_elem _ _
    · exact continuous_const
    · exact continuous_const
    · exact continuous_snd.matrix_elem _ _
  have hAB : IsSelfAdjoint (A, B) := Prod.ext hA.isSelfAdjoint hB.isSelfAdjoint
  have hφAB : IsSelfAdjoint (φ (A, B)) := hAB.map φ
  let _ : ContinuousFunctionalCalculus ℝ (CMatrix m × CMatrix n) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus
  let _ : Finite (spectrum ℝ (A, B)) := by
    rw [Prod.spectrum_eq]
    infer_instance
  have hmap := φ.map_cfc f (A, B) (by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop) hφ hAB hφAB
  have hprod := cfc_map_prod (S := ℝ) f A B (by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop) hAB hA.isSelfAdjoint hB.isSelfAdjoint
  rw [hprod, hA.cfc_eq, hB.cfc_eq] at hmap
  exact hmap.symm

theorem spectrum_real_diagonal {n : ℕ} (d : Fin n → ℝ) :
    spectrum ℝ (Matrix.diagonal fun i => (d i : ℂ)) = Set.range d := by
  rw [← spectrum.preimage_algebraMap ℂ]
  ext x
  simp [spectrum_diagonal, Set.mem_range, Complex.ofReal_inj, eq_comm]

theorem cfc_diagonal {n : ℕ} (d : Fin n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i => (d i : ℂ)) =
      Matrix.diagonal fun i => (f (d i) : ℂ) := by
  let A : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  have hA : A.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hspec : spectrum ℝ A = Set.range d := spectrum_real_diagonal d
  let φ : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] CMatrix n := {
    toFun := fun g => Matrix.diagonal fun i =>
      (g ⟨d i, by rw [hspec]; exact Set.mem_range_self i⟩ : ℂ)
    map_one' := by ext i j; by_cases i = j <;> simp [Matrix.diagonal, Matrix.one_apply, *]
    map_mul' := by
      intro g h
      ext i j
      by_cases i = j <;> simp [Matrix.diagonal, Matrix.mul_apply, *]
    map_zero' := by ext i j; by_cases i = j <;> simp [Matrix.diagonal, *]
    map_add' := by intro g h; ext i j; by_cases i = j <;> simp [Matrix.diagonal, *]
    commutes' := by
      intro r
      ext i j
      by_cases i = j <;> simp [Matrix.diagonal, Matrix.algebraMap_matrix_apply, *]
    map_star' := by
      intro g
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      ext i j
      by_cases i = j <;> simp [Matrix.diagonal, *] }
  have hφ : Continuous φ := by
    change Continuous (fun g : C(spectrum ℝ A, ℝ) => Matrix.diagonal fun i =>
      (g ⟨d i, by rw [hspec]; exact Set.mem_range_self i⟩ : ℂ))
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (continuous_eval_const _)
  have hid : φ (ContinuousMap.restrict (spectrum ℝ A) (ContinuousMap.id ℝ)) = A := by
    change Matrix.diagonal (fun i => (d i : ℂ)) = A
    rfl
  have heq := cfcHom_eq_of_continuous_of_map_id hA.isSelfAdjoint φ hφ hid
  rw [cfc_apply f A hA.isSelfAdjoint (continuousOn_matrix_spectrum A f), heq]
  rfl

theorem cfc_algebraMap {n : ℕ} (x : ℝ) (f : ℝ → ℝ) :
    cfc f (algebraMap ℝ (CMatrix n) x) = algebraMap ℝ (CMatrix n) (f x) := by
  have hx : algebraMap ℝ (CMatrix n) x = Matrix.diagonal (fun _ : Fin n => (x : ℂ)) := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal]
  have hfx : algebraMap ℝ (CMatrix n) (f x) =
      Matrix.diagonal (fun _ : Fin n => (f x : ℂ)) := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal]
  rw [hx, cfc_diagonal, hfx]

theorem matrix_smul_le_smul_of_nonneg_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℝ} {A B : Matrix ι ι ℂ} (h : A ≤ B) (ha : 0 ≤ a) : a • A ≤ a • B := by
  change (a • B - a • A).PosSemidef
  rw [← smul_sub]
  exact h.smul ha

theorem diagonal_real_le_real {n : ℕ} {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) :
    Matrix.diagonal (fun i => (x i : ℂ)) ≤ Matrix.diagonal (fun i => (y i : ℂ)) := by
  rw [Matrix.le_iff, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (y i : ℂ) - (x i : ℂ)
  rw [← Complex.ofReal_sub]
  exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (h i))

theorem algebraMap_real_le_real {n : ℕ} {x y : ℝ} (h : x ≤ y) :
    algebraMap ℝ (CMatrix n) x ≤ algebraMap ℝ (CMatrix n) y := by
  have hx : algebraMap ℝ (CMatrix n) x = Matrix.diagonal (fun _ : Fin n => (x : ℂ)) := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal]
  have hy : algebraMap ℝ (CMatrix n) y = Matrix.diagonal (fun _ : Fin n => (y : ℂ)) := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal]
  rw [hx, hy]
  exact diagonal_real_le_real fun _ => h

theorem posDef_algebraMap_real {n : ℕ} {x : ℝ} (hx : 0 < x) :
    (algebraMap ℝ (CMatrix n) x).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp (isStrictlyPositive_algebraMap (A := CMatrix n) hx)

theorem matrixMonotone_of_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {f : ℝ → ℝ} (hf : MatrixMonotone n f) (e : ι ≃ Fin n)
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    hA.isHermitian.cfc f ≤ hB.isHermitian.cfc f := by
  apply (posSemidef_reindex_iff e).mp
  rw [← cfc_reindex e hA.isHermitian, ← cfc_reindex e hB.isHermitian]
  simpa only [(posDef_reindex e hA).isHermitian.cfc_eq,
    (posDef_reindex e hB).isHermitian.cfc_eq] using
    hf (Matrix.reindex e e A) (Matrix.reindex e e B) (posDef_reindex e hA)
      (posDef_reindex e hB) ((posSemidef_reindex_iff e).mpr hAB)

theorem toBlocks₁₁_le_of_le_fromBlocks {m n : ℕ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ} {C : CMatrix m} {D : CMatrix n}
    (h : M ≤ Matrix.fromBlocks C 0 0 D) : M.toBlocks₁₁ ≤ C := by
  have hs := h.submatrix (Sum.inl : Fin m → Fin m ⊕ Fin n)
  exact hs

end Tensorization
