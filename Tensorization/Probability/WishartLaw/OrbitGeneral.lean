module

public import Tensorization.Probability.WishartLaw.HaarOrbit

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius Polynomial Topology Pointwise
open Tensorization Tensorization.HaarGaussian

noncomputable section

/-- The off-diagonal coordinates of a spectral-ray point. -/
def rayOffdiagPart {D : ℕ} (q : SpectralRayDomain D) : OffDiagonalCoords (D + 1) :=
  WithLp.toLp 2 fun p => q (Sum.inl p)

@[simp] theorem rayOffdiagPart_offdiagRayPoint {D : ℕ}
    (A : OffDiagonalCoords (D + 1)) (y : Fin D → ℝ) (t : ℝ) :
    rayOffdiagPart (offdiagRayPoint A y t) = A := rfl

@[simp] theorem offdiagRayPoint_rayOffdiagPart {D : ℕ} (q : SpectralRayDomain D) :
    offdiagRayPoint (rayOffdiagPart q) (rayY q) (rayT q) = q := by
  apply WithLp.ofLp_injective 2
  funext x
  rcases x with p | j
  · rfl
  · rcases j with _ | j <;> rfl

private theorem continuous_rayOffdiagPart {D : ℕ} :
    Continuous (rayOffdiagPart (D := D)) := by
  unfold rayOffdiagPart
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro p
  exact PiLp.continuous_apply 2 _ (Sum.inl p)

private theorem continuous_rayY_orbit (D : ℕ) : Continuous (rayY (D := D)) := by
  apply continuous_pi
  intro j
  exact PiLp.continuous_apply 2 _ (Sum.inr (some j))

private theorem continuous_rayT_orbit (D : ℕ) : Continuous (rayT (D := D)) :=
  PiLp.continuous_apply 2 _ (Sum.inr none)

private theorem continuous_simplexComplete_orbit (D : ℕ) :
    Continuous (simplexComplete (D := D)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [simplexComplete_last]
    fun_prop
  · simp only [simplexComplete_castSucc]
    fun_prop

/-- The zero off-diagonal section is the zero-ray point used by the spectral charts. -/
theorem offdiagRayPoint_zero_eq_rayPointZero_orbit {D : ℕ}
    (y : Fin D → ℝ) (t : ℝ) :
    offdiagRayPoint (0 : OffDiagonalCoords (D + 1)) y t = rayPointZero y t := by
  apply WithLp.ofLp_injective 2
  funext x
  rcases x with p | j
  · simp [offdiagRayPoint, rayPointZero]
  · rcases j with _ | j <;> rfl

@[simp] theorem rayOffdiagPart_rayPointZero {D : ℕ} (y : Fin D → ℝ) (t : ℝ) :
    rayOffdiagPart (rayPointZero y t) = 0 := by
  rw [← offdiagRayPoint_zero_eq_rayPointZero_orbit]
  exact rayOffdiagPart_offdiagRayPoint _ _ _

/-- Spectral values before the canonical finite-index cast. -/
def orbitRayCanonicalValues {D : ℕ} (q : SpectralRayDomain D) :
    Fin (Fintype.card (Fin (D + 1))) → ℝ :=
  fun j => rayT q * simplexComplete (rayY q) (Fin.cast (Fintype.card_fin (D + 1)) j)

def orbitRayOrderedSet {D : ℕ} (q₀ : SpectralRayDomain D) :
    Set (SpectralRayDomain D) :=
  {q | StrictAnti (orbitRayCanonicalValues q ∘ Tuple.sortDesc (orbitRayCanonicalValues q₀))}

def orbitRayPositiveSet {D : ℕ} : Set (SpectralRayDomain D) :=
  {q | (∀ i, 0 < simplexComplete (rayY q) i) ∧ 0 < rayT q}

/-- The open spectral-ray event on which the section weight and spectral Jacobian
are both nonzero. The ordering is the fixed local ordering at `q₀`. -/
def lebesgueOrbitEvent {D : ℕ} (q₀ : SpectralRayDomain D) : Set (SpectralRayDomain D) :=
  {q | (offdiagDexpT (rayOffdiagPart q)).det ≠ 0} ∩
    orbitRayOrderedSet q₀ ∩ orbitRayPositiveSet

/-- The cone weight left after cancelling the section density against the
reciprocal spectral Jacobian. -/
def spectralRayWeight {D : ℕ} (q : SpectralRayDomain D) : ℝ :=
  rayT q ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete (rayY q))

@[simp] theorem spectralRayWeight_offdiagRayPoint {D : ℕ}
    (A : OffDiagonalCoords (D + 1)) (y : Fin D → ℝ) (t : ℝ) :
    spectralRayWeight (offdiagRayPoint A y t) =
      t ^ (D + (D + 1) * D) * vandermondeSquared (simplexComplete y) := by
  have hy : rayY (offdiagRayPoint A y t) = y := by
    funext j
    exact offdiagRayPoint_y A y t j
  unfold spectralRayWeight
  rw [offdiagRayPoint_t, hy]

private theorem continuous_orbitRayCanonicalValues (D : ℕ) :
    Continuous (orbitRayCanonicalValues (D := D)) := by
  apply continuous_pi
  intro j
  exact (continuous_rayT_orbit D).mul
    ((continuous_apply (Fin.cast (Fintype.card_fin (D + 1)) j)).comp
      ((continuous_simplexComplete_orbit D).comp (continuous_rayY_orbit D)))

private theorem isOpen_orbitRayOrderedSet {D : ℕ} (q₀ : SpectralRayDomain D) :
    IsOpen (orbitRayOrderedSet q₀) := by
  let σ := Tuple.sortDesc (orbitRayCanonicalValues q₀)
  have hset : orbitRayOrderedSet q₀ = ⋂ i : Fin (Fintype.card (Fin (D + 1))),
      ⋂ j : Fin (Fintype.card (Fin (D + 1))),
        {q | i < j → orbitRayCanonicalValues q (σ j) < orbitRayCanonicalValues q (σ i)} := by
    ext q
    simp only [orbitRayOrderedSet, Set.mem_iInter, Set.mem_ofPred_eq, σ]
    exact Iff.rfl
  rw [hset]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i < j
  · have hopen : IsOpen {q : SpectralRayDomain D |
        orbitRayCanonicalValues q (σ j) < orbitRayCanonicalValues q (σ i)} := isOpen_lt
      ((continuous_apply (σ j)).comp (continuous_orbitRayCanonicalValues D))
      ((continuous_apply (σ i)).comp (continuous_orbitRayCanonicalValues D))
    simpa [hij] using hopen
  · simp [hij]

private theorem isOpen_orbitRayPositiveSet (D : ℕ) :
    IsOpen (orbitRayPositiveSet (D := D)) := by
  change IsOpen ({q : SpectralRayDomain D | ∀ i, 0 < simplexComplete (rayY q) i} ∩
    {q : SpectralRayDomain D | 0 < rayT q})
  apply IsOpen.inter
  · rw [show {q : SpectralRayDomain D | ∀ i, 0 < simplexComplete (rayY q) i} =
        ⋂ i : Fin (D + 1), {q : SpectralRayDomain D | 0 < simplexComplete (rayY q) i} from by
      ext q
      simp]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const
      ((continuous_apply i).comp
        ((continuous_simplexComplete_orbit D).comp (continuous_rayY_orbit D)))
  · exact isOpen_lt continuous_const (continuous_rayT_orbit D)

private theorem continuous_offdiagDexpT_det {D : ℕ} :
    Continuous (fun q : SpectralRayDomain D => (offdiagDexpT (rayOffdiagPart q)).det) :=
  ContinuousLinearMap.continuous_det.comp
    (continuous_offdiagDexpT.comp continuous_rayOffdiagPart)

theorem isOpen_lebesgueOrbitEvent {D : ℕ} (q₀ : SpectralRayDomain D) :
    IsOpen (lebesgueOrbitEvent q₀) := by
  exact ((isOpen_ne.preimage continuous_offdiagDexpT_det).inter
    (isOpen_orbitRayOrderedSet q₀)).inter (isOpen_orbitRayPositiveSet D)

theorem measurableSet_lebesgueOrbitEvent {D : ℕ} (q₀ : SpectralRayDomain D) :
    MeasurableSet (lebesgueOrbitEvent q₀) :=
  (isOpen_lebesgueOrbitEvent q₀).measurableSet

private theorem orbitRayOrderedSet_self {D : ℕ} {q₀ : SpectralRayDomain D}
    (hq₀ : SpectralChartPoint q₀) : q₀ ∈ orbitRayOrderedSet q₀ := by
  change StrictAnti (orbitRayCanonicalValues q₀ ∘ Tuple.sortDesc (orbitRayCanonicalValues q₀))
  apply Antitone.strictAnti_of_injective (Tuple.antitone_sortDesc _)
  have hraw : Function.Injective (orbitRayCanonicalValues q₀) := by
    intro i j hij
    apply (Fin.castOrderIso (Fintype.card_fin (D + 1))).injective
    apply hq₀.2.1
    exact mul_left_cancel₀ hq₀.2.2.ne' hij
  exact hraw.comp (Tuple.sortDesc (orbitRayCanonicalValues q₀)).injective

private theorem orbitRayPositiveSet_self {D : ℕ} {q₀ : SpectralRayDomain D}
    (hq₀ : SpectralChartPoint q₀) : q₀ ∈ orbitRayPositiveSet := by
  refine ⟨?_, hq₀.2.2⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [simplexComplete_last]
    exact sub_pos.mpr hq₀.1.2
  · simp only [simplexComplete_castSucc]
    exact hq₀.1.1 j

/-- The zero-ray center belongs to its own local event. -/
theorem rayPointZero_mem_lebesgueOrbitEvent {D : ℕ}
    {y : Fin D → ℝ} (hy : y ∈ simplexOpenChart D)
    (hinj : Function.Injective (simplexComplete y)) {t : ℝ} (ht : 0 < t) :
    rayPointZero y t ∈ lebesgueOrbitEvent (rayPointZero y t) := by
  let q₀ := rayPointZero y t
  have hq₀ : SpectralChartPoint q₀ := ⟨hy, hinj, ht⟩
  refine ⟨⟨?_, orbitRayOrderedSet_self hq₀⟩, orbitRayPositiveSet_self hq₀⟩
  change (offdiagDexpT (rayOffdiagPart (rayPointZero y t))).det ≠ 0
  rw [rayOffdiagPart_rayPointZero, offdiagDexpT_zero]
  have hdet : (1 : OffDiagonalCoords (D + 1) →L[ℝ]
      OffDiagonalCoords (D + 1)).det = 1 := LinearMap.det_id
  rw [hdet]
  exact one_ne_zero

/-- The chart source intersected with the local event is nonempty. -/
theorem lebesgueOrbit_nonempty {D : ℕ} (V : MatrixUnitary (D + 1))
    (q₀ : SpectralRayDomain D) (hq₀ : SpectralChartPoint q₀) :
    let q := rayPointZero (rayY q₀) (rayT q₀)
    ((spectralRaySelfChartAt V hq₀).source ∩ lebesgueOrbitEvent q).Nonempty := by
  let q := rayPointZero (rayY q₀) (rayT q₀)
  have hyq : rayY q = rayY q₀ := by
    funext j
    exact rayPointZero_y _ _ j
  have htq : rayT q = rayT q₀ := rayPointZero_t _ _
  have hq : SpectralChartPoint q := by
    change rayY q ∈ simplexOpenChart D ∧ Function.Injective (simplexComplete (rayY q)) ∧ 0 < rayT q
    rw [hyq, htq]
    exact hq₀
  refine ⟨q, ?_, rayPointZero_mem_lebesgueOrbitEvent hq.1 hq.2.1 hq.2.2⟩
  exact (hasStrictFDerivAt_spectralSelfMap_zero V (rayY q₀) hq₀.2.1
    hq₀.2.2).mem_toOpenPartialHomeomorph_source

private theorem simplexComplete_injective_of_mem_lebesgueOrbitEvent {D : ℕ}
    {q₀ q : SpectralRayDomain D} (hq : q ∈ lebesgueOrbitEvent q₀) :
    Function.Injective (simplexComplete (rayY q)) := by
  have hord := hq.1.2
  let σ := Tuple.sortDesc (orbitRayCanonicalValues q₀)
  have hraw : Function.Injective (orbitRayCanonicalValues q) := by
    intro i j hij
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    exact congrArg σ (hord.injective hij)
  intro i j hij
  let e := (Fin.castOrderIso (Fintype.card_fin (D + 1)).symm).toEquiv
  have he (k : Fin (D + 1)) :
      Fin.cast (Fintype.card_fin (D + 1)) (e k) = k := by
    apply Fin.ext
    rfl
  apply e.injective
  apply hraw
  simp only [orbitRayCanonicalValues, he, hij]

theorem spectralRayWeight_pos_of_mem {D : ℕ} {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) : 0 < spectralRayWeight q := by
  exact mul_pos (pow_pos hq.2.2 _)
    ((vandermondeSquared_pos_iff _).mpr (simplexComplete_injective_of_mem_lebesgueOrbitEvent hq))

theorem abs_det_offdiagDexpT_pos_of_mem {D : ℕ} {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    0 < |(offdiagDexpT (rayOffdiagPart q)).det| :=
  abs_pos.mpr hq.1.1

/-- The variable spectral Jacobian is nonzero throughout the local event. -/
theorem abs_det_spectralRaySelfDeriv_pos_of_mem {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    0 < |(spectralRaySelfDeriv V q).det| := by
  have hdet := det_spectralRaySelfDeriv V (rayOffdiagPart q) (rayY q) hq.2.2
  rw [offdiagRayPoint_rayOffdiagPart] at hdet
  rw [hdet]
  exact mul_pos
    (mul_pos (abs_det_offdiagDexpT_pos_of_mem hq) (pow_pos hq.2.2 _))
    ((vandermondeSquared_pos_iff _).mpr (simplexComplete_injective_of_mem_lebesgueOrbitEvent hq))

/-- Positive-definiteness on the local event, including nonzero off-diagonal
coordinates (the event imposes no zero-off-diagonal restriction). -/
theorem lebesgueOrbit_event_posDef {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ q : SpectralRayDomain D} (hq : q ∈ lebesgueOrbitEvent q₀) :
    (spectralRayMatrix V q).PosDef :=
  spectralRayMap_posDef V q hq.2.1 hq.2.2

private def orbitUpperPairEquiv (d : ℕ) : UpperPair d ≃ Σ i : Fin d, ↥(Finset.Ioi i) where
  toFun p := ⟨p.1.1, p.1.2, Finset.mem_Ioi.mpr p.2⟩
  invFun p := ⟨(p.1, p.2.1), Finset.mem_Ioi.mp p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_orbitUpperPair (d : ℕ) :
    Fintype.card (UpperPair d) = d * (d - 1) / 2 := by
  rw [Fintype.card_congr (orbitUpperPairEquiv d), Fintype.card_sigma]
  simp_rw [Fintype.card_coe, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range]
  simpa using (Finset.sum_range_reflect (fun i => i) d).trans (Finset.sum_range_id d)

private theorem vandermondeSquared_eq_orbitUpperPair_prod {d : ℕ} (w : Fin d → ℝ) :
    vandermondeSquared w = ∏ p : UpperPair d, (w p.1.2 - w p.1.1) ^ 2 := by
  classical
  calc
    vandermondeSquared w = ∏ i, ∏ j : ↥(Finset.Ioi i), (w j.1 - w i) ^ 2 := by
      rw [vandermondeSquared]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_coe_sort]
    _ = ∏ p : (Σ i : Fin d, ↥(Finset.Ioi i)), (w p.2.1 - w p.1) ^ 2 := by
      rw [Fintype.prod_sigma]
    _ = ∏ p : UpperPair d, (w p.1.2 - w p.1.1) ^ 2 := by
      apply Fintype.prod_equiv (orbitUpperPairEquiv d).symm
      intro p
      rfl

/-- Vandermonde squared is invariant under a permutation of the spectrum. -/
theorem vandermondeSquared_comp_perm_orbit {d : ℕ} (π : Equiv.Perm (Fin d))
    (w : Fin d → ℝ) : vandermondeSquared (w ∘ π) = vandermondeSquared w := by
  rw [vandermondeSquared_eq_det_sq, vandermondeSquared_eq_det_sq]
  have hmat : Matrix.vandermonde (w ∘ π) = (Matrix.vandermonde w).submatrix π id := rfl
  rw [hmat, Matrix.det_permute, mul_pow]
  have hs : ((Equiv.Perm.sign π : ℤ) ^ 2) = 1 := congrArg Units.val (Int.units_sq _)
  have hsR : (((Equiv.Perm.sign π : ℤ) : ℝ) ^ 2) = 1 := by exact_mod_cast hs
  rw [hsR, one_mul]

/-- Exact scaling of Vandermonde squared for `d` spectral values. -/
theorem vandermondeSquared_mul_left_orbit {d : ℕ} (t : ℝ) (w : Fin d → ℝ) :
    vandermondeSquared (fun i => t * w i) = t ^ (d * (d - 1)) * vandermondeSquared w := by
  classical
  calc
    vandermondeSquared (fun i => t * w i) =
        ∏ p : UpperPair d, (t * w p.1.2 - t * w p.1.1) ^ 2 := by
      rw [vandermondeSquared_eq_orbitUpperPair_prod]
    _ = ∏ p : UpperPair d, t ^ 2 * (w p.1.2 - w p.1.1) ^ 2 := by
      apply Finset.prod_congr rfl
      intro p _
      ring
    _ = (∏ _p : UpperPair d, t ^ 2) * vandermondeSquared w := by
      rw [Finset.prod_mul_distrib, vandermondeSquared_eq_orbitUpperPair_prod]
    _ = t ^ (d * (d - 1)) * vandermondeSquared w := by
      rw [Finset.prod_const, ← pow_mul, Finset.card_univ, card_orbitUpperPair,
        Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self d)]

private theorem orbit_charpoly_unitary_conj {d : ℕ} (U : MatrixUnitary d) (A : CMatrix d) :
    ((U : CMatrix d) * A * star (U : CMatrix d)).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem orbit_spectralRayMatrix_charpoly {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    (spectralRayMatrix V q).charpoly = ∏ i,
      (Polynomial.X - Polynomial.C ((rayT q * simplexComplete (rayY q) i : ℝ) : ℂ)) := by
  have heq : spectralRayMatrix V q = (rayT q : ℂ) •
      ((V : CMatrix (D + 1)) * ((spectralRayUnitary q : CMatrix (D + 1)) *
        Matrix.diagonal (fun i => (simplexComplete (rayY q) i : ℂ)) *
          star (spectralRayUnitary q : CMatrix (D + 1))) * star (V : CMatrix (D + 1))) := by
    rw [spectralRayMatrix, exp_neg_skewOffDiagonal]
    simp only [← spectralRayUnitary_coe, Matrix.mul_assoc]
  rw [heq, ← Matrix.smul_mul, ← Matrix.mul_smul, orbit_charpoly_unitary_conj]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, orbit_charpoly_unitary_conj]
  rw [← Matrix.diagonal_smul, Matrix.charpoly_diagonal]
  simp

private theorem orbit_spectralRayMatrix_roots {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    (spectralRayMatrix V q).charpoly.roots = Multiset.map
      (fun i => ((rayT q * simplexComplete (rayY q) i : ℝ) : ℂ)) Finset.univ.val := by
  rw [orbit_spectralRayMatrix_charpoly, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  · simp only [Finset.prod_ne_zero_iff]
    intro a _
    simpa only [← map_mul] using Polynomial.X_sub_C_ne_zero
      (((rayT q * simplexComplete (rayY q) a : ℝ) : ℂ))

private theorem orbitRayCanonicalValues_roots {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) :
    (spectralRayMatrix V q).charpoly.roots =
      Multiset.map (fun j => (orbitRayCanonicalValues q j : ℂ)) Finset.univ.val := by
  rw [orbit_spectralRayMatrix_roots]
  let e := (Fin.castOrderIso (Fintype.card_fin (D + 1))).symm.toEquiv
  have he : Multiset.map e (Finset.univ : Finset (Fin (D + 1))).val =
      (Finset.univ : Finset (Fin (Fintype.card (Fin (D + 1))))).val :=
    Multiset.map_univ_val_equiv e
  have hce : (fun i => orbitRayCanonicalValues q (e i)) =
      (fun i => rayT q * simplexComplete (rayY q) i) := by
    funext i
    exact congrArg (fun j => rayT q * simplexComplete (rayY q) j)
      (e.symm_apply_apply i)
  have hceC : (fun i => ((rayT q * simplexComplete (rayY q) i : ℝ) : ℂ)) =
      (fun i => (orbitRayCanonicalValues q (e i) : ℂ)) := by
    exact congrArg (fun f : Fin (D + 1) → ℝ => fun i => (f i : ℂ)) hce.symm
  calc
    _ = Multiset.map (fun j => (orbitRayCanonicalValues q j : ℂ))
        (Multiset.map e (Finset.univ : Finset (Fin (D + 1))).val) := by
      rw [hceC]
      exact (Multiset.map_map (fun j => (orbitRayCanonicalValues q j : ℂ)) e
        (Finset.univ : Finset (Fin (D + 1))).val).symm
    _ = _ := congrArg (fun s : Multiset (Fin (Fintype.card (Fin (D + 1)))) =>
      Multiset.map (fun j => (orbitRayCanonicalValues q j : ℂ)) s) he

private theorem orbit_spectrumOfHermitian_eq_comp_cast_of_antitone {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) {w : Fin (Fintype.card (Fin d)) → ℝ}
    (hroots : A.charpoly.roots = Multiset.map (fun i => (w i : ℂ)) Finset.univ.val)
    (hanti : Antitone w) :
    spectrumOfHermitian hA = fun i => w (Fin.cast (Fintype.card_fin d).symm i) := by
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  have heig : hA.eigenvalues₀ = w := by
    apply List.ofFn_injective
    rw [← hsort, hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  funext i
  exact congrFun heig (Fin.cast (Fintype.card_fin d).symm i)

private theorem orbit_spectrumOfHermitian_eq_comp_cast_of_perm_antitone {d : ℕ}
    {A : CMatrix d} (hA : A.IsHermitian) {w : Fin (Fintype.card (Fin d)) → ℝ}
    (hroots : A.charpoly.roots = Multiset.map (fun i => (w i : ℂ)) Finset.univ.val)
    (σ : Equiv.Perm (Fin (Fintype.card (Fin d)))) (hanti : Antitone (w ∘ σ)) :
    spectrumOfHermitian hA = fun i => w (σ (Fin.cast (Fintype.card_fin d).symm i)) := by
  apply orbit_spectrumOfHermitian_eq_comp_cast_of_antitone hA (w := w ∘ σ) _ hanti
  rw [hroots]
  let e := σ.symm
  have he : Multiset.map e (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).val =
      (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).val :=
    Multiset.map_univ_val_equiv e
  calc
    _ = Multiset.map (fun i => (w (σ i) : ℂ))
        (Multiset.map e (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).val) := by
      rw [Multiset.map_map]
      simp only [Function.comp_def, e, Equiv.apply_symm_apply]
    _ = _ := by
      rw [he]
      simp only [Function.comp_def]

private theorem orbit_spectrumOfHermitian_congr {d : ℕ} {A B : CMatrix d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    spectrumOfHermitian hA = spectrumOfHermitian hB := by
  cases h
  rfl

/-- On the ordered local event, the canonical Hermitian spectrum has the exact
ray Vandermonde factor. -/
theorem vandermondeSquared_spectrumOfCoords_spectralRayMap {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    vandermondeSquared (spectrumOfCoords (spectralRayMap V q)) =
      rayT q ^ ((D + 1) * D) * vandermondeSquared (simplexComplete (rayY q)) := by
  let σ := Tuple.sortDesc (orbitRayCanonicalValues q₀)
  let e := (Fin.castOrderIso (Fintype.card_fin (D + 1)).symm).toEquiv
  let τ : Equiv.Perm (Fin (D + 1)) := e.trans (σ.trans e.symm)
  have hspec₀ := orbit_spectrumOfHermitian_eq_comp_cast_of_perm_antitone
    (spectralRayMatrix_isHermitian V q) (orbitRayCanonicalValues_roots V q) σ hq.1.2.antitone
  have hmatrix : matrixOfHermitianCoords (spectralRayMap V q) = spectralRayMatrix V q := by
    rw [spectralRayMap, matrixOfHermitianCoords_hermitianCoordsOfMatrix _
      (spectralRayMatrix_isHermitian V q)]
  have hcongr : spectrumOfCoords (spectralRayMap V q) =
      spectrumOfHermitian (spectralRayMatrix_isHermitian V q) :=
    orbit_spectrumOfHermitian_congr _ _ hmatrix
  have hspec : spectrumOfCoords (spectralRayMap V q) =
      (fun i => rayT q * simplexComplete (rayY q) i) ∘ τ := by
    calc
      spectrumOfCoords (spectralRayMap V q) =
          spectrumOfHermitian (spectralRayMatrix_isHermitian V q) := hcongr
      _ = fun i => orbitRayCanonicalValues q (σ (e i)) := hspec₀
      _ = (fun i => rayT q * simplexComplete (rayY q) i) ∘ τ := by
        funext i
        rfl
  rw [hspec, vandermondeSquared_comp_perm_orbit, vandermondeSquared_mul_left_orbit]
  simp only [Nat.add_sub_cancel]

/-- A total positive-Hermitian version of the spectral-ray map. On the local
event it agrees with `spectralRayMap`; outside it defaults to the identity. -/
noncomputable def lebesgueOrbitPoint {D : ℕ} (V : MatrixUnitary (D + 1))
    (q : SpectralRayDomain D) : PositiveHermitian (D + 1) := by
  classical
  exact if h : (matrixOfHermitianCoords (spectralRayMap V q)).PosDef then
    ⟨spectralRayMap V q, h⟩
  else
    ⟨hermitianCoordsOfMatrix (1 : CMatrix (D + 1)), by
      rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ Matrix.PosDef.one.1]
      exact Matrix.PosDef.one⟩

/-- The Lebesgue section-source density before spectral transport. -/
noncomputable def lebesgueOrbitSourceWeight {D : ℕ} (q : SpectralRayDomain D) : ℝ≥0∞ :=
  ENNReal.ofReal |(offdiagDexpT (rayOffdiagPart q)).det|

/-- The local Lebesgue source on one spectral chart. -/
noncomputable def lebesgueOrbitSource {D : ℕ}
    (e : OpenPartialHomeomorph (SpectralRayDomain D) (SpectralRayDomain D))
    (q₀ : SpectralRayDomain D) : Measure (SpectralRayDomain D) :=
  (volume.restrict (e.source ∩ lebesgueOrbitEvent q₀)).withDensity lebesgueOrbitSourceWeight

/-- The raw-coordinate Frobenius scalar retained by the local orbit law. -/
noncomputable def lebesgueOrbitScalar (D : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (hermitianFrobeniusFactor (D + 1)))⁻¹

/-- The forward positive-Hermitian target density, with cone exponent `D`. -/
noncomputable def lebesgueOrbitTargetDensity {D : ℕ}
    (H : PositiveHermitian (D + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((matrixOfHermitianCoords H.1).trace.re ^ D *
    vandermondeSquared (spectrumOfCoords H.1))

theorem lebesgueOrbitScalar_pos (D : ℕ) : 0 < lebesgueOrbitScalar D := by
  simp [lebesgueOrbitScalar]

theorem lebesgueOrbitScalar_lt_top (D : ℕ) : lebesgueOrbitScalar D < ∞ := by
  have hfac : 0 < hermitianFrobeniusFactor (D + 1) := hermitianFrobeniusFactor_pos _
  simp [lebesgueOrbitScalar, hfac]

theorem lebesgueOrbit_event_posDef_coords {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ q : SpectralRayDomain D} (hq : q ∈ lebesgueOrbitEvent q₀) :
    (matrixOfHermitianCoords (spectralRayMap V q)).PosDef := by
  rw [spectralRayMap, matrixOfHermitianCoords_hermitianCoordsOfMatrix _
    (spectralRayMatrix_isHermitian V q)]
  exact lebesgueOrbit_event_posDef V hq

theorem lebesgueOrbitPoint_of_mem_event {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ q : SpectralRayDomain D} (hq : q ∈ lebesgueOrbitEvent q₀) :
    lebesgueOrbitPoint V q = ⟨spectralRayMap V q, lebesgueOrbit_event_posDef_coords V hq⟩ := by
  simp [lebesgueOrbitPoint, lebesgueOrbit_event_posDef_coords V hq]

@[simp] theorem lebesgueOrbitPoint_coords_of_mem_event {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    (lebesgueOrbitPoint V q).1 = spectralRayMap V q := by
  rw [lebesgueOrbitPoint_of_mem_event V hq]

theorem matrixOfHermitianCoords_lebesgueOrbitPoint_of_mem_event {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    matrixOfHermitianCoords (lebesgueOrbitPoint V q).1 = spectralRayMatrix V q := by
  rw [lebesgueOrbitPoint_coords_of_mem_event V hq, spectralRayMap,
    matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (spectralRayMatrix_isHermitian V q)]

theorem lebesgueOrbitPoint_trace_of_mem_event {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ q : SpectralRayDomain D} (hq : q ∈ lebesgueOrbitEvent q₀) :
    (matrixOfHermitianCoords (lebesgueOrbitPoint V q).1).trace.re = rayT q := by
  rw [matrixOfHermitianCoords_lebesgueOrbitPoint_of_mem_event V hq, spectralRayMatrix_trace]
  rfl

theorem lebesgueOrbitPoint_vandermonde_of_mem_event {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    vandermondeSquared (spectrumOfCoords (lebesgueOrbitPoint V q).1) =
      rayT q ^ ((D + 1) * D) * vandermondeSquared (simplexComplete (rayY q)) := by
  rw [lebesgueOrbitPoint_coords_of_mem_event V hq,
    vandermondeSquared_spectrumOfCoords_spectralRayMap V hq]

/-- The target density pulls back to exactly `spectralRayWeight`. -/
theorem lebesgueOrbitPoint_targetDensity {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ q : SpectralRayDomain D} (hq : q ∈ lebesgueOrbitEvent q₀) :
    lebesgueOrbitTargetDensity (lebesgueOrbitPoint V q) =
      ENNReal.ofReal (spectralRayWeight q) := by
  rw [lebesgueOrbitTargetDensity, lebesgueOrbitPoint_trace_of_mem_event V hq,
    lebesgueOrbitPoint_vandermonde_of_mem_event V hq, spectralRayWeight,
    ← mul_assoc, ← pow_add]

private theorem continuous_lebesgueOrbitSourceWeight {D : ℕ} :
    Continuous (lebesgueOrbitSourceWeight (D := D)) :=
  ENNReal.continuous_ofReal.comp continuous_offdiagDexpT_det.abs

private theorem measurable_lebesgueOrbitSourceWeight {D : ℕ} :
    Measurable (lebesgueOrbitSourceWeight (D := D)) :=
  continuous_lebesgueOrbitSourceWeight.measurable

private theorem measurable_lebesgueOrbitTargetDensity {D : ℕ} :
    Measurable (lebesgueOrbitTargetDensity (D := D)) := by
  have hmat : Measurable (fun H : PositiveHermitian (D + 1) => matrixOfHermitianCoords H.1) :=
    measurable_matrixOfHermitianCoords.comp measurable_subtype_coe
  have htrace : Measurable (fun H : PositiveHermitian (D + 1) =>
      (matrixOfHermitianCoords H.1).trace.re) := by
    apply Complex.measurable_re.comp
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat)
  have heq : (fun H : PositiveHermitian (D + 1) => ENNReal.ofReal
      ((matrixOfHermitianCoords H.1).trace.re ^ D *
        vandermondeSquared (spectrumOfCoords H.1))) =
      (fun H => ENNReal.ofReal ((matrixOfHermitianCoords H.1).trace.re ^ D) *
        hermitianDiscriminantAbsFactor H) := by
    funext H
    rw [hermitianDiscriminantAbsFactor_eq]
    have htr : 0 < (matrixOfHermitianCoords H.1).trace.re := positiveTraceReal_pos H
    exact ENNReal.ofReal_mul (pow_nonneg htr.le D)
  change Measurable (fun H : PositiveHermitian (D + 1) => ENNReal.ofReal
    ((matrixOfHermitianCoords H.1).trace.re ^ D * vandermondeSquared (spectrumOfCoords H.1)))
  rw [heq]
  exact (htrace.pow_const D).ennreal_ofReal.mul measurable_hermitianDiscriminantAbsFactor

theorem measurable_lebesgueOrbitPoint {D : ℕ} (V : MatrixUnitary (D + 1)) :
    Measurable (lebesgueOrbitPoint V) := by
  classical
  apply Measurable.subtype_mk
  have hpos : MeasurableSet {q : SpectralRayDomain D |
      (matrixOfHermitianCoords (spectralRayMap V q)).PosDef} :=
    (isOpen_positiveHermitian (D + 1)).measurableSet.preimage (measurable_spectralRayMap V)
  have hmeas : Measurable (fun q : SpectralRayDomain D =>
      if q ∈ {q | (matrixOfHermitianCoords (spectralRayMap V q)).PosDef} then
        spectralRayMap V q else hermitianCoordsOfMatrix (1 : CMatrix (D + 1))) :=
    (measurable_spectralRayMap V).ite hpos measurable_const
  have hfun : (fun q : SpectralRayDomain D => (lebesgueOrbitPoint V q).1) =
      (fun q => if q ∈ {q | (matrixOfHermitianCoords (spectralRayMap V q)).PosDef} then
        spectralRayMap V q else hermitianCoordsOfMatrix (1 : CMatrix (D + 1))) := by
    funext q
    by_cases hq : (matrixOfHermitianCoords (spectralRayMap V q)).PosDef
    · have hpoint : lebesgueOrbitPoint V q = ⟨spectralRayMap V q, hq⟩ := by
        simp [lebesgueOrbitPoint, hq]
      rw [hpoint]
      simp [hq]
    · have hval : (lebesgueOrbitPoint V q).1 = hermitianCoordsOfMatrix (1 : CMatrix (D + 1)) := by
        simp [lebesgueOrbitPoint, hq]
      rw [hval]
      simp [hq]
  exact hfun.symm ▸ hmeas

/-- The general determinant formula, with the cone weight collected as one factor. -/
theorem abs_det_spectralRaySelfDeriv_eq_sourceWeight_mul_weight {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q : SpectralRayDomain D} (ht : 0 < rayT q) :
    |(spectralRaySelfDeriv V q).det| =
      |(offdiagDexpT (rayOffdiagPart q)).det| * spectralRayWeight q := by
  have hdet := det_spectralRaySelfDeriv V (rayOffdiagPart q) (rayY q) ht
  rw [offdiagRayPoint_rayOffdiagPart] at hdet
  rw [hdet, spectralRayWeight, mul_assoc]

/-- Real reciprocal cancellation: the section determinant cancels only against
the reciprocal spectral Jacobian, leaving the reciprocal cone weight. -/
theorem lebesgueOrbit_sourceDet_div_spectralJacobian {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    |(offdiagDexpT (rayOffdiagPart q)).det| / |(spectralRaySelfDeriv V q).det| =
      (spectralRayWeight q)⁻¹ := by
  rw [abs_det_spectralRaySelfDeriv_eq_sourceWeight_mul_weight V hq.2.2]
  have hT := abs_det_offdiagDexpT_pos_of_mem hq
  have hW := spectralRayWeight_pos_of_mem hq
  field_simp [hT.ne', hW.ne']

/-- `ℝ≥0∞` reciprocal cancellation for the actual source density and the
reciprocal spectral Jacobian. -/
theorem lebesgueOrbitSourceWeight_mul_inv_spectralJacobian {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    lebesgueOrbitSourceWeight q * (ENNReal.ofReal |(spectralRaySelfDeriv V q).det|)⁻¹ =
      (ENNReal.ofReal (spectralRayWeight q))⁻¹ := by
  have hJ := abs_det_spectralRaySelfDeriv_pos_of_mem V hq
  rw [lebesgueOrbitSourceWeight, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hJ,
    lebesgueOrbit_sourceDet_div_spectralJacobian V hq,
    ENNReal.ofReal_inv_of_pos (spectralRayWeight_pos_of_mem hq)]

/-- The equivalent product form is proved from reciprocal cancellation, not by
cancelling a raw product of the section and spectral Jacobians. -/
theorem lebesgueOrbitSourceWeight_mul_rayWeight {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent q₀) :
    lebesgueOrbitSourceWeight q * ENNReal.ofReal (spectralRayWeight q) =
      ENNReal.ofReal |(spectralRaySelfDeriv V q).det| := by
  let s := lebesgueOrbitSourceWeight q
  let j := ENNReal.ofReal |(spectralRaySelfDeriv V q).det|
  let w := ENNReal.ofReal (spectralRayWeight q)
  have hrecip : s * j⁻¹ = w⁻¹ := lebesgueOrbitSourceWeight_mul_inv_spectralJacobian V hq
  have hJreal := abs_det_spectralRaySelfDeriv_pos_of_mem V hq
  have hWreal := spectralRayWeight_pos_of_mem hq
  have hj0 : j ≠ 0 := (ENNReal.ofReal_pos.mpr hJreal).ne'
  have hjtop : j ≠ ∞ := by simp [j]
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr hWreal).ne'
  have hwtop : w ≠ ∞ := by simp [w]
  change s * w = j
  calc
    s * w = (s * j⁻¹) * j * w := by
      rw [mul_assoc s j⁻¹ j, ENNReal.inv_mul_cancel hj0 hjtop, mul_one]
    _ = w⁻¹ * j * w := by rw [hrecip]
    _ = j := by
      rw [mul_comm w⁻¹ j, mul_assoc j w⁻¹ w, ENNReal.inv_mul_cancel hw0 hwtop, mul_one]

/-- Applied form at arbitrary off-diagonal `A`; the event supplies nonzero
`offdiagDexpT A` and the positive radial/simplex hypotheses. -/
theorem lebesgueOrbitSourceWeight_mul_inv_spectralJacobian_offdiagRayPoint {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D}
    {A : OffDiagonalCoords (D + 1)} {y : Fin D → ℝ} {t : ℝ}
    (hq : offdiagRayPoint A y t ∈ lebesgueOrbitEvent q₀) :
    ENNReal.ofReal |(offdiagDexpT A).det| *
        (ENNReal.ofReal |(spectralRaySelfDeriv V (offdiagRayPoint A y t)).det|)⁻¹ =
      (ENNReal.ofReal (spectralRayWeight (offdiagRayPoint A y t)))⁻¹ := by
  simpa only [lebesgueOrbitSourceWeight, rayOffdiagPart_offdiagRayPoint] using
    lebesgueOrbitSourceWeight_mul_inv_spectralJacobian V hq

@[simp] theorem lebesgueOrbitSourceWeight_rayPointZero {D : ℕ}
    (y : Fin D → ℝ) (t : ℝ) : lebesgueOrbitSourceWeight (rayPointZero y t) = 1 := by
  rw [lebesgueOrbitSourceWeight, rayOffdiagPart_rayPointZero, offdiagDexpT_zero]
  have hdet : (1 : OffDiagonalCoords (D + 1) →L[ℝ]
      OffDiagonalCoords (D + 1)).det = 1 := LinearMap.det_id
  rw [hdet]
  simp

/-- The `A = 0` regression for reciprocal cancellation. -/
theorem lebesgueOrbitSourceWeight_mul_inv_spectralJacobian_rayPointZero {D : ℕ}
    (V : MatrixUnitary (D + 1)) {y : Fin D → ℝ} (hy : y ∈ simplexOpenChart D)
    (hinj : Function.Injective (simplexComplete y)) {t : ℝ} (ht : 0 < t) :
    lebesgueOrbitSourceWeight (rayPointZero y t) *
        (ENNReal.ofReal |(spectralRaySelfDeriv V (rayPointZero y t)).det|)⁻¹ =
      (ENNReal.ofReal (spectralRayWeight (rayPointZero y t)))⁻¹ :=
  lebesgueOrbitSourceWeight_mul_inv_spectralJacobian V
    (rayPointZero_mem_lebesgueOrbitEvent hy hinj ht)

private theorem lebesgue_spectralRaySelfChartAt_apply {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D}
    (hq₀ : SpectralChartPoint q₀) (q : SpectralRayDomain D) :
    spectralDomainLinearIsometry D ((spectralRaySelfChartAt V hq₀) q) = spectralRayMap V q := by
  change spectralDomainLinearIsometry D (spectralSelfMap V q) = spectralRayMap V q
  rw [spectralSelfMap_apply, (spectralDomainLinearIsometry D).apply_symm_apply]

private theorem isOpen_lebesgue_chart_image {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ : SpectralRayDomain D} (hq₀ : SpectralChartPoint q₀)
    {E : Set (SpectralRayDomain D)} (hEopen : IsOpen E)
    (hEsource : E ⊆ (spectralRaySelfChartAt V hq₀).source) :
    IsOpen ((spectralRaySelfChartAt V hq₀) '' E) := by
  let e := spectralRaySelfChartAt V hq₀
  let T : Set e.source := Subtype.val ⁻¹' E
  have hTopen : IsOpen T := hEopen.preimage continuous_subtype_val
  have himage : e '' E = (e.source.domRestrict e) '' T := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hEsource hq⟩, hq, rfl⟩
    · rintro ⟨⟨q, hqS⟩, hqE, rfl⟩
      exact ⟨q, hqE, rfl⟩
  rw [himage]
  exact e.isOpenEmbedding_restrict.isOpenMap _ hTopen

private theorem lebesgue_spectralRayMap_image_eq_isometry_image {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D}
    (hq₀ : SpectralChartPoint q₀) {E : Set (SpectralRayDomain D)}
    (_hEsource : E ⊆ (spectralRaySelfChartAt V hq₀).source) :
    spectralRayMap V '' E = (spectralDomainLinearIsometry D) ''
      ((spectralRaySelfChartAt V hq₀) '' E) := by
  ext Q
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(spectralRaySelfChartAt V hq₀) q, ⟨q, hq, rfl⟩,
      lebesgue_spectralRaySelfChartAt_apply V hq₀ q⟩
  · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, (lebesgue_spectralRaySelfChartAt_apply V hq₀ q).symm⟩

/-- The restricted positive-Hermitian image is relatively open. -/
theorem isOpen_lebesgueOrbitPoint_image {D : ℕ} (V : MatrixUnitary (D + 1))
    {q₀ : SpectralRayDomain D} (hq₀ : SpectralChartPoint q₀)
    {E : Set (SpectralRayDomain D)} (hEopen : IsOpen E)
    (hEsource : E ⊆ (spectralRaySelfChartAt V hq₀).source)
    {q : SpectralRayDomain D} (hEevent : E ⊆ lebesgueOrbitEvent q) :
    IsOpen (lebesgueOrbitPoint V '' E) := by
  have himageOpen : IsOpen (spectralRayMap V '' E) := by
    rw [lebesgue_spectralRayMap_image_eq_isometry_image V hq₀ hEsource]
    exact (spectralDomainLinearIsometry D).toHomeomorph.isOpenMap _
      (isOpen_lebesgue_chart_image V hq₀ hEopen hEsource)
  have hset : lebesgueOrbitPoint V '' E = Subtype.val ⁻¹' (spectralRayMap V '' E) := by
    ext H
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (lebesgueOrbitPoint_coords_of_mem_event V (hEevent hx)).symm⟩
    · intro hH
      rcases hH with ⟨x, hx, hQ⟩
      refine ⟨x, hx, ?_⟩
      apply Subtype.ext
      rw [lebesgueOrbitPoint_coords_of_mem_event V (hEevent hx)]
      exact hQ
  rw [hset]
  exact himageOpen.preimage continuous_subtype_val

private theorem lebesgue_volume_inter_spectralRayMap_image {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q₀ : SpectralRayDomain D}
    (hq₀ : SpectralChartPoint q₀) {E : Set (SpectralRayDomain D)}
    (hEopen : IsOpen E) (hEsource : E ⊆ (spectralRaySelfChartAt V hq₀).source)
    {T : Set (HermitianCoords (D + 1))} (hT : MeasurableSet T) :
    volume (T ∩ spectralRayMap V '' E) =
      ∫⁻ x in (spectralRayMap V ⁻¹' T) ∩ E,
        ENNReal.ofReal |(spectralRaySelfDeriv V x).det| ∂volume := by
  let e := spectralRaySelfChartAt V hq₀
  let L := spectralDomainLinearIsometry D
  let B := e '' E
  let g : SpectralRayDomain D → ℝ≥0∞ := (L ⁻¹' T).indicator 1
  have hBopen : IsOpen B := isOpen_lebesgue_chart_image V hq₀ hEopen hEsource
  have hBtarget : B ⊆ e.target := (Set.image_mono hEsource).trans e.image_source_subset
  have himage : spectralRayMap V '' E = L '' B :=
    lebesgue_spectralRayMap_image_eq_isometry_image V hq₀ hEsource
  have hLopen : IsOpen (L '' B) := L.toHomeomorph.isOpenMap _ hBopen
  have hpreT : MeasurableSet (L ⁻¹' T) := hT.preimage L.continuous.measurable
  have hpre : L ⁻¹' (T ∩ L '' B) = (L ⁻¹' T) ∩ B := by
    rw [Set.preimage_inter, Set.preimage_image_eq _ L.injective]
  have hmeasure : volume ((L ⁻¹' T) ∩ B) = volume (T ∩ L '' B) := by
    rw [← hpre]
    exact (measurePreserving_spectralDomainLinearIsometry D).measure_preimage
      (hT.inter hLopen.measurableSet).nullMeasurableSet
  have hchart := lintegral_spectralRaySelfChartAt V hq₀ (B.indicator g)
  calc
    volume (T ∩ spectralRayMap V '' E) = volume (T ∩ L '' B) := by rw [himage]
    _ = volume ((L ⁻¹' T) ∩ B) := hmeasure.symm
    _ = volume.restrict B (L ⁻¹' T) := (Measure.restrict_apply hpreT).symm
    _ = ∫⁻ x in L ⁻¹' T, (1 : ℝ≥0∞) ∂volume.restrict B := (setLIntegral_one _).symm
    _ = ∫⁻ x in B, g x ∂volume := by
      change (∫⁻ x in L ⁻¹' T, (1 : ℝ≥0∞) ∂volume.restrict B) =
        ∫⁻ x in B, (L ⁻¹' T).indicator 1 x ∂volume
      rw [lintegral_indicator hpreT]
      simp only [Pi.one_apply]
    _ = ∫⁻ x in e.target, B.indicator g x ∂volume := by
      rw [lintegral_indicator hBopen.measurableSet,
        Measure.restrict_restrict_of_subset hBtarget]
    _ = ∫⁻ x in e.source, ENNReal.ofReal |(spectralRaySelfDeriv V x).det| *
          B.indicator g (spectralSelfMap V x) ∂volume := hchart
    _ = ∫⁻ x in e.source, E.indicator (fun x =>
          ENNReal.ofReal |(spectralRaySelfDeriv V x).det| * g (spectralSelfMap V x)) x
          ∂volume := by
      apply setLIntegral_congr_fun e.open_source.measurableSet
      intro x hx
      by_cases hxE : x ∈ E
      · have hmem : spectralSelfMap V x ∈ B := ⟨x, hxE, rfl⟩
        simp only [Set.indicator_of_mem hxE, Set.indicator_of_mem hmem]
      · have hnot : spectralSelfMap V x ∉ B := by
          intro hmem
          rcases hmem with ⟨x', hx', heq⟩
          have hxx : x' = x := e.injOn (hEsource hx') hx heq
          exact hxE (hxx ▸ hx')
        simp only [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hnot, mul_zero]
    _ = ∫⁻ x in E, ENNReal.ofReal |(spectralRaySelfDeriv V x).det| *
          g (spectralSelfMap V x) ∂volume.restrict e.source := by
      rw [lintegral_indicator hEopen.measurableSet]
    _ = ∫⁻ x in E, ENNReal.ofReal |(spectralRaySelfDeriv V x).det| *
          g (spectralSelfMap V x) ∂volume := by
      rw [Measure.restrict_restrict_of_subset hEsource]
    _ = ∫⁻ x in E, (spectralRayMap V ⁻¹' T).indicator
          (fun x => ENNReal.ofReal |(spectralRaySelfDeriv V x).det|) x ∂volume := by
      apply setLIntegral_congr_fun hEopen.measurableSet
      intro x hx
      have hLq : L (spectralSelfMap V x) = spectralRayMap V x :=
        lebesgue_spectralRaySelfChartAt_apply V hq₀ x
      by_cases hmem : spectralRayMap V x ∈ T
      · have hmem' : spectralSelfMap V x ∈ L ⁻¹' T := by
          change L (spectralSelfMap V x) ∈ T
          rwa [hLq]
        have hmemPhi : x ∈ spectralRayMap V ⁻¹' T := hmem
        simp only [g, Set.indicator_of_mem hmem', Set.indicator_of_mem hmemPhi,
          Pi.one_apply, mul_one]
      · have hnot : spectralSelfMap V x ∉ L ⁻¹' T := by
          intro hmem'
          exact hmem (hLq ▸ hmem')
        have hnotPhi : x ∉ spectralRayMap V ⁻¹' T := by
          intro hxT
          apply hnot
          change L (spectralSelfMap V x) ∈ T
          rwa [hLq]
        simp only [g, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnotPhi, mul_zero]
    _ = ∫⁻ x in (spectralRayMap V ⁻¹' T) ∩ E,
          ENNReal.ofReal |(spectralRaySelfDeriv V x).det| ∂volume := by
      rw [lintegral_indicator (hT.preimage (measurable_spectralRayMap V)),
        Measure.restrict_restrict (hT.preimage (measurable_spectralRayMap V))]

private theorem lebesgueOrbitPoint_preimage_inter_event {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q : SpectralRayDomain D}
    {E : Set (SpectralRayDomain D)} (hEevent : E ⊆ lebesgueOrbitEvent q)
    (S : Set (PositiveHermitian (D + 1))) :
    (lebesgueOrbitPoint V ⁻¹' S) ∩ E = (spectralRayMap V ⁻¹' (Subtype.val '' S)) ∩ E := by
  ext x
  constructor
  · rintro ⟨hxS, hxE⟩
    refine ⟨⟨lebesgueOrbitPoint V x, hxS,
      lebesgueOrbitPoint_coords_of_mem_event V (hEevent hxE)⟩, hxE⟩
  · rintro ⟨hxS, hxE⟩
    rcases hxS with ⟨H, hHS, hQ⟩
    have hpoint : lebesgueOrbitPoint V x = H := by
      apply Subtype.ext
      exact (lebesgueOrbitPoint_coords_of_mem_event V (hEevent hxE)).trans hQ.symm
    refine ⟨?_, hxE⟩
    change lebesgueOrbitPoint V x ∈ S
    rw [hpoint]
    exact hHS

private theorem subtype_val_image_inter_lebesgueOrbitPoint {D : ℕ}
    (V : MatrixUnitary (D + 1)) {q : SpectralRayDomain D}
    {E : Set (SpectralRayDomain D)} (hEevent : E ⊆ lebesgueOrbitEvent q)
    (S : Set (PositiveHermitian (D + 1))) :
    Subtype.val '' (S ∩ lebesgueOrbitPoint V '' E) =
      (Subtype.val '' S) ∩ (spectralRayMap V '' E) := by
  ext Q
  constructor
  · rintro ⟨H, ⟨hHS, x, hxE, hH⟩, hQ⟩
    refine ⟨⟨H, hHS, hQ⟩, x, hxE, ?_⟩
    exact (lebesgueOrbitPoint_coords_of_mem_event V (hEevent hxE)).symm.trans
      ((congrArg Subtype.val hH).trans hQ)
  · rintro ⟨⟨H, hHS, hQ⟩, x, hxE, hxPhi⟩
    refine ⟨H, ⟨hHS, x, hxE, ?_⟩, hQ⟩
    apply Subtype.ext
    exact (lebesgueOrbitPoint_coords_of_mem_event V (hEevent hxE)).trans (hxPhi.trans hQ.symm)

/-- Atlas-independent local orbit law with a Lebesgue section source. The source
weight is `|det offdiagDexpT|`; after transport it cancels against the reciprocal
variable spectral Jacobian, leaving exactly the forward cone/Vandermonde density.
No Haar measure, section marginal, coarea theorem, or atlas assembly is used. -/
theorem restrictedLebesgueOrbit_eq {D : ℕ} (V : MatrixUnitary (D + 1))
    (q₀ : SpectralRayDomain D) (hq₀ : SpectralChartPoint q₀) :
    let q := rayPointZero (rayY q₀) (rayT q₀)
    let e := spectralRaySelfChartAt V hq₀
    let E := e.source ∩ lebesgueOrbitEvent q
    (positiveHermitianVolume (D + 1)).restrict (lebesgueOrbitPoint V '' E) =
      lebesgueOrbitScalar D •
        (Measure.map (lebesgueOrbitPoint V) (lebesgueOrbitSource e q)).withDensity
          lebesgueOrbitTargetDensity := by
  let q := rayPointZero (rayY q₀) (rayT q₀)
  let e := spectralRaySelfChartAt V hq₀
  let E := e.source ∩ lebesgueOrbitEvent q
  let F := lebesgueOrbitPoint V
  let Φ := spectralRayMap V
  let c := lebesgueOrbitScalar D
  let G := lebesgueOrbitTargetDensity (D := D)
  have hEopen : IsOpen E := e.open_source.inter (isOpen_lebesgueOrbitEvent q)
  have hEsource : E ⊆ e.source := Set.inter_subset_left
  have hEevent : E ⊆ lebesgueOrbitEvent q := Set.inter_subset_right
  have _hFopen : IsOpen (F '' E) :=
    isOpen_lebesgueOrbitPoint_image V hq₀ hEopen hEsource hEevent
  have hFmeas : Measurable F := measurable_lebesgueOrbitPoint V
  have hGmeas : Measurable G := measurable_lebesgueOrbitTargetDensity
  have hGFmeas : Measurable (fun x => G (F x)) := hGmeas.comp hFmeas
  have _hbase : (e.source ∩ lebesgueOrbitEvent q).Nonempty := lebesgueOrbit_nonempty V q₀ hq₀
  ext S hS
  have hFpre : MeasurableSet (F ⁻¹' S) := hS.preimage hFmeas
  have hmem : MeasurableEmbedding (Subtype.val : PositiveHermitian (D + 1) →
      HermitianCoords (D + 1)) :=
    MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian (D + 1)).measurableSet
  have hT : MeasurableSet (Subtype.val '' S) := hmem.measurableSet_image' hS
  have hchart : volume ((Subtype.val '' S) ∩ Φ '' E) =
      ∫⁻ x in (Φ ⁻¹' (Subtype.val '' S)) ∩ E,
        ENNReal.ofReal |(spectralRaySelfDeriv V x).det| ∂volume :=
    lebesgue_volume_inter_spectralRayMap_image V hq₀ hEopen hEsource hT
  have hpreimage : (F ⁻¹' S) ∩ E = (Φ ⁻¹' (Subtype.val '' S)) ∩ E :=
    lebesgueOrbitPoint_preimage_inter_event V hEevent S
  have hleft : (positiveHermitianVolume (D + 1)).restrict (F '' E) S =
      c * volume ((Subtype.val '' S) ∩ Φ '' E) := by
    calc
      (positiveHermitianVolume (D + 1)).restrict (F '' E) S =
          (hermitianFrobeniusMeasure (D + 1)) (Subtype.val '' (S ∩ F '' E)) := by
        rw [Measure.restrict_apply hS, positiveHermitianVolume, hmem.comap_apply]
      _ = c * volume (Subtype.val '' (S ∩ F '' E)) := by
        rw [hermitianFrobeniusMeasure, smul_apply]
        rfl
      _ = c * volume ((Subtype.val '' S) ∩ Φ '' E) := by
        rw [subtype_val_image_inter_lebesgueOrbitPoint V hEevent S]
  have hright : (c • (Measure.map F (lebesgueOrbitSource e q)).withDensity G) S =
      c * ∫⁻ x in (Φ ⁻¹' (Subtype.val '' S)) ∩ E,
        ENNReal.ofReal |(spectralRaySelfDeriv V x).det| ∂volume := by
    calc
      (c • (Measure.map F (lebesgueOrbitSource e q)).withDensity G) S =
          c * (Measure.map F (lebesgueOrbitSource e q)).withDensity G S := by
        rw [smul_apply, smul_eq_mul]
      _ = c * ∫⁻ H in S, G H ∂Measure.map F (lebesgueOrbitSource e q) := by
        rw [withDensity_apply _ hS]
      _ = c * ∫⁻ x in F ⁻¹' S, G (F x) ∂lebesgueOrbitSource e q := by
        rw [setLIntegral_map hS hGmeas hFmeas]
      _ = c * ∫⁻ x in F ⁻¹' S, (lebesgueOrbitSourceWeight x * G (F x))
          ∂volume.restrict E := by
        rw [lebesgueOrbitSource]
        change c * (∫⁻ x in F ⁻¹' S, G (F x) ∂(volume.restrict E).withDensity
          lebesgueOrbitSourceWeight) = _
        rw [setLIntegral_withDensity_eq_setLIntegral_mul
          (volume.restrict E) measurable_lebesgueOrbitSourceWeight hGFmeas hFpre]
        simp only [Pi.mul_apply]
      _ = c * ∫⁻ x in (F ⁻¹' S) ∩ E, (lebesgueOrbitSourceWeight x * G (F x))
          ∂volume := by
        rw [Measure.restrict_restrict hFpre]
      _ = c * ∫⁻ x in (F ⁻¹' S) ∩ E,
          ENNReal.ofReal |(spectralRaySelfDeriv V x).det| ∂volume := by
        congr 1
        apply setLIntegral_congr_fun (hFpre.inter hEopen.measurableSet)
        intro x hx
        change lebesgueOrbitSourceWeight x * G (F x) =
          ENNReal.ofReal |(spectralRaySelfDeriv V x).det|
        have hdensity : G (F x) = ENNReal.ofReal (spectralRayWeight x) :=
          lebesgueOrbitPoint_targetDensity V (hEevent hx.2)
        rw [hdensity]
        exact lebesgueOrbitSourceWeight_mul_rayWeight V (hEevent hx.2)
      _ = c * ∫⁻ x in (Φ ⁻¹' (Subtype.val '' S)) ∩ E,
          ENNReal.ofReal |(spectralRaySelfDeriv V x).det| ∂volume := by rw [hpreimage]
  change (positiveHermitianVolume (D + 1)).restrict (F '' E) S =
    (c • (Measure.map F (lebesgueOrbitSource e q)).withDensity G) S
  exact hleft.trans ((congrArg (fun x => c * x) hchart).trans hright.symm)

/-- The local orbit identity restricts to any open subset of its chart event.
Chart injectivity identifies the pushed-forward restriction, so the same
Frobenius scalar and forward target density are preserved. -/
theorem restrictedLebesgueOrbit_eq_on {D : ℕ} (V : MatrixUnitary (D + 1))
    (q₀ : SpectralRayDomain D) (hq₀ : SpectralChartPoint q₀)
    {B : Set (SpectralRayDomain D)} (hBopen : IsOpen B)
    (hBsource : B ⊆ (spectralRaySelfChartAt V hq₀).source)
    (hBevent : B ⊆ lebesgueOrbitEvent (rayPointZero (rayY q₀) (rayT q₀))) :
    (positiveHermitianVolume (D + 1)).restrict (lebesgueOrbitPoint V '' B) =
      lebesgueOrbitScalar D •
        (Measure.map (lebesgueOrbitPoint V)
          ((volume.restrict B).withDensity lebesgueOrbitSourceWeight)).withDensity
            lebesgueOrbitTargetDensity := by
  let q := rayPointZero (rayY q₀) (rayT q₀)
  let e := spectralRaySelfChartAt V hq₀
  let E := e.source ∩ lebesgueOrbitEvent q
  let F := lebesgueOrbitPoint V
  let c := lebesgueOrbitScalar D
  let G := lebesgueOrbitTargetDensity (D := D)
  have hEsource : E ⊆ e.source := Set.inter_subset_left
  have hEevent : E ⊆ lebesgueOrbitEvent q := Set.inter_subset_right
  have hBsub : B ⊆ E := fun x hx => ⟨hBsource hx, hBevent hx⟩
  have hFopen : IsOpen (F '' B) :=
    isOpen_lebesgueOrbitPoint_image V hq₀ hBopen hBsource hBevent
  have himage : F '' B ⊆ F '' E := Set.image_mono hBsub
  have hFmeas : Measurable F := measurable_lebesgueOrbitPoint V
  have hFpre : MeasurableSet (F ⁻¹' (F '' B)) := hFopen.measurableSet.preimage hFmeas
  have hinj : Set.InjOn F E := by
    intro x hx y hy hxy
    apply e.injOn (hEsource hx) (hEsource hy)
    change spectralSelfMap V x = spectralSelfMap V y
    apply (spectralDomainLinearIsometry D).injective
    have hcoords := congrArg Subtype.val hxy
    rw [lebesgueOrbitPoint_coords_of_mem_event V (hEevent hx),
      lebesgueOrbitPoint_coords_of_mem_event V (hEevent hy)] at hcoords
    simpa only [spectralSelfMap_apply, LinearIsometryEquiv.apply_symm_apply] using hcoords
  have hpre : F ⁻¹' (F '' B) ∩ E = B := by
    ext x
    constructor
    · rintro ⟨hximage, hxE⟩
      rcases hximage with ⟨b, hbB, hbF⟩
      have hbx : b = x := hinj (hBsub hbB) hxE hbF
      exact hbx ▸ hbB
    · intro hxB
      exact ⟨⟨x, hxB, rfl⟩, hBsub hxB⟩
  have hmap : (Measure.map F (lebesgueOrbitSource e q)).restrict (F '' B) =
      Measure.map F ((volume.restrict B).withDensity lebesgueOrbitSourceWeight) := by
    rw [Measure.restrict_map hFmeas hFopen.measurableSet, lebesgueOrbitSource,
      restrict_withDensity hFpre, Measure.restrict_restrict hFpre, hpre]
  have hmain := restrictedLebesgueOrbit_eq V q₀ hq₀
  change (positiveHermitianVolume (D + 1)).restrict (F '' E) =
    c • (Measure.map F (lebesgueOrbitSource e q)).withDensity G at hmain
  change (positiveHermitianVolume (D + 1)).restrict (F '' B) =
    c • (Measure.map F ((volume.restrict B).withDensity
      lebesgueOrbitSourceWeight)).withDensity G
  calc
    (positiveHermitianVolume (D + 1)).restrict (F '' B) =
        ((positiveHermitianVolume (D + 1)).restrict (F '' E)).restrict (F '' B) :=
      (Measure.restrict_restrict_of_subset himage).symm
    _ = (c • (Measure.map F (lebesgueOrbitSource e q)).withDensity G).restrict
        (F '' B) := by rw [hmain]
    _ = c • ((Measure.map F (lebesgueOrbitSource e q)).withDensity G).restrict
        (F '' B) := by rw [Measure.restrict_smul]
    _ = c • ((Measure.map F (lebesgueOrbitSource e q)).restrict (F '' B)).withDensity
        G := by rw [restrict_withDensity hFopen.measurableSet]
    _ = c • (Measure.map F ((volume.restrict B).withDensity
        lebesgueOrbitSourceWeight)).withDensity G := by rw [hmap]

/-- The restricted image used by `restrictedLebesgueOrbit_eq` is nonempty and
relatively open in `PositiveHermitian`. -/
theorem restrictedLebesgueOrbit_image_open_nonempty {D : ℕ}
    (V : MatrixUnitary (D + 1)) (q₀ : SpectralRayDomain D)
    (hq₀ : SpectralChartPoint q₀) :
    let q := rayPointZero (rayY q₀) (rayT q₀)
    let e := spectralRaySelfChartAt V hq₀
    let E := e.source ∩ lebesgueOrbitEvent q
    IsOpen (lebesgueOrbitPoint V '' E) ∧ (lebesgueOrbitPoint V '' E).Nonempty := by
  let q := rayPointZero (rayY q₀) (rayT q₀)
  let e := spectralRaySelfChartAt V hq₀
  let E := e.source ∩ lebesgueOrbitEvent q
  have hEopen : IsOpen E := e.open_source.inter (isOpen_lebesgueOrbitEvent q)
  have hEsource : E ⊆ e.source := Set.inter_subset_left
  have hEevent : E ⊆ lebesgueOrbitEvent q := Set.inter_subset_right
  have hbase : E.Nonempty := lebesgueOrbit_nonempty V q₀ hq₀
  exact ⟨isOpen_lebesgueOrbitPoint_image V hq₀ hEopen hEsource hEevent,
    hbase.image (lebesgueOrbitPoint V)⟩

end

end Tensorization.WishartLaw
