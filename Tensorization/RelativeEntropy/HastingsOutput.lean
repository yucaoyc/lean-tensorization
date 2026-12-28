module

public import Tensorization.RelativeEntropy.EntangledOutput
public import Tensorization.RelativeEntropy.MixtureBound

import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace RandomUnitaryData

/-- A normalized finite probability ensemble has at least one outcome. -/
theorem D_pos {N : ℕ} (d : RandomUnitaryData N) : 0 < d.D := by
  by_contra hD
  have hzero : d.D = 0 := Nat.eq_zero_of_not_pos hD
  have hsum : (0 : ℝ) = 1 := by simpa [hzero] using d.p_sum
  norm_num at hsum

/-- Probability mass assigned to equal pairs in the tensor-conjugate ensemble. -/
def pSame {N : ℕ} (d : RandomUnitaryData N) : ℝ := ∑ i, d.p i ^ 2

/-- Unequal ordered pairs of ensemble outcomes. -/
def offPairs {N : ℕ} (d : RandomUnitaryData N) : Finset (Fin d.D × Fin d.D) :=
  (Finset.univ : Finset (Fin d.D)).offDiag

/-- Probability mass assigned to an ordered pair. -/
def offWeight {N : ℕ} (d : RandomUnitaryData N) (ij : Fin d.D × Fin d.D) : ℝ :=
  d.p ij.1 * d.p ij.2

@[simp] theorem offWeight_nonneg {N : ℕ} (d : RandomUnitaryData N)
    (ij : Fin d.D × Fin d.D) : 0 ≤ d.offWeight ij :=
  mul_nonneg (d.p_nonneg ij.1) (d.p_nonneg ij.2)

@[simp] theorem pSame_nonneg {N : ℕ} (d : RandomUnitaryData N) : 0 ≤ d.pSame :=
  Finset.sum_nonneg fun i _ => sq_nonneg (d.p i)

theorem p_le_one {N : ℕ} (d : RandomUnitaryData N) (i : Fin d.D) : d.p i ≤ 1 := by
  rw [← d.p_sum]
  exact Finset.single_le_sum (fun j _ => d.p_nonneg j) (Finset.mem_univ i)

theorem pSame_le_one {N : ℕ} (d : RandomUnitaryData N) : d.pSame ≤ 1 := by
  calc
    d.pSame ≤ ∑ i, d.p i := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [d.p_nonneg i, d.p_le_one i]
    _ = 1 := d.p_sum

/-- Cauchy--Schwarz gives the diagonal-pair lower bound `1 / D ≤ P_same`. -/
theorem inv_D_le_pSame {N : ℕ} (d : RandomUnitaryData N) : (d.D : ℝ)⁻¹ ≤ d.pSame := by
  have hD : (0 : ℝ) < d.D := by exact_mod_cast d.D_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d.D))
    (fun i => d.p i) (fun _ => (1 : ℝ))
  have hmain : (1 : ℝ) ≤ d.pSame * d.D := by
    simpa [pSame, d.p_sum] using hcs
  exact (inv_le_iff_one_le_mul₀ hD).mpr hmain

@[simp] theorem offPairs_card {N : ℕ} (d : RandomUnitaryData N) :
    d.offPairs.card = d.D * d.D - d.D := by
  simp [offPairs]

/-- The unequal-pair masses sum to the complementary diagonal mass. -/
theorem sum_offWeight {N : ℕ} (d : RandomUnitaryData N) :
    (∑ ij ∈ d.offPairs, d.offWeight ij) = 1 - d.pSame := by
  classical
  have hsplit := Finset.sum_union (s₁ := (Finset.univ : Finset (Fin d.D)).diag)
    (s₂ := d.offPairs) (f := d.offWeight)
    (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin d.D)))
  simp only [offPairs] at hsplit
  rw [Finset.diag_union_offDiag] at hsplit
  simp only [Finset.sum_product, Finset.sum_diag, offWeight] at hsplit
  have hfull : (∑ i, ∑ j, d.p i * d.p j) = 1 := by
    simp [← Finset.mul_sum, d.p_sum]
  have hdiag : (∑ i, d.p i * d.p i) = ∑ i, d.p i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfull, hdiag] at hsplit
  change (∑ ij ∈ (Finset.univ : Finset (Fin d.D)).offDiag, d.p ij.1 * d.p ij.2) =
    1 - ∑ i, d.p i ^ 2
  linarith

/-- Exact maximally entangled output, separated into its common diagonal state and
pure unequal-pair outputs. -/
theorem tensor_conjugate_apply_maximallyEntangled {N : ℕ}
    (d : RandomUnitaryData N) :
    (d.channel.tensor d.channel.conjugate).apply (maximallyEntangled N) =
      d.pSame • maximallyEntangled N +
        ∑ ij ∈ d.offPairs, d.offWeight ij • d.pairOutput ij.1 ij.2 := by
  classical
  rw [tensor_conjugate_apply]
  change (∑ i, ∑ j, (d.p i * d.p j) • d.pairOutput i j) =
    d.pSame • maximallyEntangled N +
      ∑ ij ∈ d.offPairs, d.offWeight ij • d.pairOutput ij.1 ij.2
  have hsplit := Finset.sum_union (s₁ := (Finset.univ : Finset (Fin d.D)).diag)
    (s₂ := d.offPairs)
    (f := fun ij => d.offWeight ij • d.pairOutput ij.1 ij.2)
    (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin d.D)))
  simp only [offPairs] at hsplit
  rw [Finset.diag_union_offDiag] at hsplit
  simp only [Finset.sum_product, Finset.sum_diag, pairOutput_same, offWeight] at hsplit
  have hfull :
      (∑ i, ∑ j, (d.p i * d.p j) • d.pairOutput i j) =
        (∑ i, (d.p i * d.p i) • maximallyEntangled N) +
          ∑ ij ∈ d.offPairs, d.offWeight ij • d.pairOutput ij.1 ij.2 := by
    exact hsplit
  rw [hfull]
  congr 1
  rw [← Finset.sum_smul]
  simp [pSame, pow_two]

end RandomUnitaryData

/-- Scalar entropy appearing in the universal entangled-output estimate. -/
noncomputable def hastingsScalar (D : ℕ) (P : ℝ) : ℝ :=
  Real.negMulLog P + Real.negMulLog (1 - P) +
    (1 - P) * Real.log ((D * D - D : ℕ) : ℝ)

/-- The Hastings scalar is q-ary entropy at the unequal-pair mass. -/
theorem hastingsScalar_eq_qaryEntropy (D : ℕ) (P : ℝ) :
    hastingsScalar D P = Real.qaryEntropy (D * D - D + 1) (1 - P) := by
  rw [Real.qaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hcast : (((D * D - D + 1 : ℕ) : ℤ) - 1 : ℤ) = (D * D - D : ℕ) := by
    omega
  rw [hcast]
  simp only [Int.cast_natCast, sub_sub_cancel]
  unfold hastingsScalar
  ring

private theorem hastingsScalar_apply_inv {D : ℕ} (hD : 2 ≤ D) :
    hastingsScalar D (D : ℝ)⁻¹ = 2 * Real.log D - Real.log D / D := by
  have hD1 : 1 ≤ D := by omega
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := by positivity
  have hDm1ne : (D : ℝ) - 1 ≠ 0 := by linarith
  have hnat : D * D - D = D * (D - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hcast : ((D * D - D : ℕ) : ℝ) = (D : ℝ) * ((D : ℝ) - 1) := by
    rw [hnat, Nat.cast_mul, Nat.cast_sub hD1, Nat.cast_one]
  have hlogsub : Real.log (1 - (D : ℝ)⁻¹) =
      Real.log ((D : ℝ) - 1) - Real.log D := by
    rw [show 1 - (D : ℝ)⁻¹ = ((D : ℝ) - 1) / D by field_simp]
    exact Real.log_div hDm1ne hDne
  simp only [hastingsScalar, Real.negMulLog]
  rw [hcast, Real.log_mul hDne hDm1ne, Real.log_inv, hlogsub]
  field_simp [hDne]
  ring

/-- The scalar maximum on the diagonal-pair probability range is attained at
`P = 1 / D`; for `D ≥ 2` this follows from q-ary entropy monotonicity on its
explicit increasing interval. -/
theorem hastingsScalar_le {D : ℕ} (hD : 0 < D) {P : ℝ}
    (hPlo : (D : ℝ)⁻¹ ≤ P) (hPhi : P ≤ 1) :
    hastingsScalar D P ≤ 2 * Real.log D - Real.log D / D := by
  by_cases hD1 : D = 1
  · subst D
    have hP : P = 1 := by norm_num at hPlo ⊢; linarith
    subst P
    norm_num [hastingsScalar]
  · have hD2 : 2 ≤ D := by omega
    let q := D * D - D + 1
    have hmul : 2 * D ≤ D * D := Nat.mul_le_mul_right D hD2
    have hq2 : 2 ≤ q := by dsimp [q]; omega
    have hqD : D ≤ q := by dsimp [q]; omega
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hqDR : (D : ℝ) ≤ q := by exact_mod_cast hqD
    have hinvq : (1 : ℝ) / q ≤ 1 / D := one_div_le_one_div_of_le hDR hqDR
    have hDinv_le : (D : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hDR]
      exact_mod_cast (show 1 ≤ D by omega)
    have hx0 : 1 - (D : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ)) := by
      constructor
      · linarith
      · simp only [one_div] at hinvq ⊢
        exact sub_le_sub_left hinvq 1
    have hx : 1 - P ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ)) := by
      constructor
      · linarith
      · exact (sub_le_sub_left hPlo 1).trans hx0.2
    have hmono : Real.qaryEntropy q (1 - P) ≤
        Real.qaryEntropy q (1 - (D : ℝ)⁻¹) :=
      (Real.qaryEntropy_strictMonoOn hq2).monotoneOn hx hx0
        (sub_le_sub_left hPlo 1)
    rw [hastingsScalar_eq_qaryEntropy]
    change Real.qaryEntropy q (1 - P) ≤ _
    calc
      _ ≤ Real.qaryEntropy q (1 - (D : ℝ)⁻¹) := hmono
      _ = hastingsScalar D (D : ℝ)⁻¹ := (hastingsScalar_eq_qaryEntropy D _).symm
      _ = _ := hastingsScalar_apply_inv hD2

/-- The universal scalar upper bound is nonnegative, including `D = 1`. -/
theorem hastingsBound_nonneg {D : ℕ} (hD : 0 < D) :
    0 ≤ 2 * Real.log D - Real.log D / D := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hdiv : Real.log D / D ≤ Real.log D := by
    rw [div_le_iff₀ hDR]
    nlinarith
  linarith

namespace RandomUnitaryData

/-- Shannon entropy of the unequal-pair weights is bounded by the binary mass term
plus the uniform `D * D - D` outcome term. -/
theorem sum_negMulLog_offWeight_le {N : ℕ} (d : RandomUnitaryData N) :
    (∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij)) ≤
      Real.negMulLog (1 - d.pSame) +
        (1 - d.pSame) * Real.log ((d.D * d.D - d.D : ℕ) : ℝ) := by
  classical
  let Q := 1 - d.pSame
  have hQnonneg : 0 ≤ Q := sub_nonneg.mpr d.pSame_le_one
  have hQsum : (∑ ij ∈ d.offPairs, d.offWeight ij) = Q := d.sum_offWeight
  change (∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij)) ≤
    Real.negMulLog Q + Q * Real.log ((d.D * d.D - d.D : ℕ) : ℝ)
  by_cases hQzero : Q = 0
  · have hs : (∑ ij ∈ d.offPairs, d.offWeight ij) = 0 := hQsum.trans hQzero
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun ij _ => d.offWeight_nonneg ij)).mp hs
    have hsumzero : (∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij)) = 0 := by
      apply Finset.sum_eq_zero
      intro ij hij
      rw [hz ij hij, Real.negMulLog_zero]
    rw [hQzero, hsumzero]
    simp
  · have hQpos : 0 < Q := lt_of_le_of_ne hQnonneg (Ne.symm hQzero)
    let m := d.offPairs.card
    have hm : 0 < m := by
      by_contra hmn
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos hmn
      have hempty : d.offPairs = ∅ := Finset.card_eq_zero.mp hm0
      rw [hempty] at hQsum
      simp at hQsum
      linarith
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnormalized : (∑ ij ∈ d.offPairs, d.offWeight ij / Q) = 1 := by
      rw [← Finset.sum_div, hQsum, div_self hQpos.ne']
    have havg :
        (∑ ij ∈ d.offPairs, (m : ℝ)⁻¹ • (d.offWeight ij / Q)) = (m : ℝ)⁻¹ := by
      simp only [smul_eq_mul, ← Finset.mul_sum, hnormalized, mul_one]
    have hweightsum : (∑ _ij ∈ d.offPairs, (m : ℝ)⁻¹) = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (m : ℝ) * (m : ℝ)⁻¹ = 1
      exact mul_inv_cancel₀ hmR.ne'
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := d.offPairs) (w := fun _ => (m : ℝ)⁻¹)
      (p := fun ij => d.offWeight ij / Q)
      (fun ij _ => inv_nonneg.mpr hmR.le) hweightsum
      (fun ij _ => div_nonneg (d.offWeight_nonneg ij) hQnonneg)
    rw [havg] at hj
    have hscaled := mul_le_mul_of_nonneg_left hj hmR.le
    have hleft :
        (m : ℝ) * (∑ ij ∈ d.offPairs,
          (m : ℝ)⁻¹ • Real.negMulLog (d.offWeight ij / Q)) =
          ∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij / Q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij _
      simp [smul_eq_mul, hmR.ne']
    have hright : (m : ℝ) * Real.negMulLog (m : ℝ)⁻¹ = Real.log m := by
      unfold Real.negMulLog
      rw [Real.log_inv]
      field_simp [hmR.ne']
    have hjensen : (∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij / Q)) ≤
        Real.log m := by
      calc
        _ = (m : ℝ) * (∑ ij ∈ d.offPairs,
            (m : ℝ)⁻¹ • Real.negMulLog (d.offWeight ij / Q)) := hleft.symm
        _ ≤ (m : ℝ) * Real.negMulLog (m : ℝ)⁻¹ := hscaled
        _ = Real.log m := hright
    have hexpand (ij : Fin d.D × Fin d.D) :
        Real.negMulLog (d.offWeight ij) =
          (d.offWeight ij / Q) * Real.negMulLog Q +
            Q * Real.negMulLog (d.offWeight ij / Q) := by
      have hw : d.offWeight ij = Q * (d.offWeight ij / Q) := by
        field_simp
      calc
        _ = Real.negMulLog (Q * (d.offWeight ij / Q)) := congrArg Real.negMulLog hw
        _ = _ := Real.negMulLog_mul _ _
    have hexpand_sum :
        (∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij)) =
          Real.negMulLog Q +
            Q * ∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij / Q) := by
      calc
        _ = ∑ ij ∈ d.offPairs, ((d.offWeight ij / Q) * Real.negMulLog Q +
            Q * Real.negMulLog (d.offWeight ij / Q)) := by
          apply Finset.sum_congr rfl
          intro ij _
          exact hexpand ij
        _ = (∑ ij ∈ d.offPairs, d.offWeight ij / Q) * Real.negMulLog Q +
            Q * ∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij / Q) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by rw [hnormalized, one_mul]
    have hcard : (m : ℝ) = ((d.D * d.D - d.D : ℕ) : ℝ) := by
      simp only [m, offPairs_card]
    rw [hexpand_sum, ← hcard]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hjensen hQnonneg)

/-- Hastings' supplemental Lemma 1 (also FKM Lemma 1): the universal finite-ensemble
upper bound for the entangled random-unitary output. -/
theorem vonNeumannEntropy_entangledOutput_le {N : ℕ} (d : RandomUnitaryData N) :
    vonNeumannEntropy
      ((d.channel.tensor d.channel.conjugate).apply (maximallyEntangled N)) ≤
        2 * Real.log d.D - Real.log d.D / d.D := by
  classical
  by_cases hN : N = 0
  · subst N
    simpa [vonNeumannEntropy] using hastingsBound_nonneg d.D_pos
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let q : Option d.offPairs → ℝ := fun o => match o with
      | none => d.pSame
      | some ij => d.offWeight ij
    let σ : Option d.offPairs → CMatrix (N * N) := fun o => match o with
      | none => maximallyEntangled N
      | some ij => d.pairOutput ij.1.1 ij.1.2
    have hq₀ : ∀ o, 0 ≤ q o := by
      intro o
      cases o with
      | none => exact d.pSame_nonneg
      | some ij => exact d.offWeight_nonneg ij
    have hq : ∑ o, q o = 1 := by
      rw [Fintype.sum_option]
      change d.pSame + (∑ ij : d.offPairs, d.offWeight ij) = 1
      rw [show (∑ ij : d.offPairs, d.offWeight ij) =
        ∑ ij ∈ d.offPairs, d.offWeight ij from d.offPairs.sum_attach _, d.sum_offWeight]
      ring
    have hσ : ∀ o, IsPureState (σ o) := by
      intro o
      cases o with
      | none => exact ⟨isDensity_maximallyEntangled hNpos, maximallyEntangled_mul_self hNpos⟩
      | some ij => exact d.isPureState_pairOutput hNpos ij.1.1 ij.1.2
    have hmix : (∑ o, q o • σ o) =
        (d.channel.tensor d.channel.conjugate).apply (maximallyEntangled N) := by
      rw [Fintype.sum_option]
      change d.pSame • maximallyEntangled N +
        (∑ ij : d.offPairs, d.offWeight ij • d.pairOutput ij.1.1 ij.1.2) = _
      rw [show (∑ ij : d.offPairs, d.offWeight ij • d.pairOutput ij.1.1 ij.1.2) =
        ∑ ij ∈ d.offPairs, d.offWeight ij • d.pairOutput ij.1 ij.2 from
          d.offPairs.sum_attach
            (fun ij => d.offWeight ij • d.pairOutput ij.1 ij.2)]
      exact d.tensor_conjugate_apply_maximallyEntangled.symm
    have hbound := vonNeumannEntropy_pureMixture_le q σ hq₀ hq hσ
    rw [hmix, Fintype.sum_option] at hbound
    change vonNeumannEntropy
      ((d.channel.tensor d.channel.conjugate).apply (maximallyEntangled N)) ≤
        Real.negMulLog d.pSame +
          ∑ ij : d.offPairs, Real.negMulLog (d.offWeight ij) at hbound
    rw [show (∑ ij : d.offPairs, Real.negMulLog (d.offWeight ij)) =
      ∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij) from
        d.offPairs.sum_attach (fun ij => Real.negMulLog (d.offWeight ij))] at hbound
    have hcombined : vonNeumannEntropy
        ((d.channel.tensor d.channel.conjugate).apply (maximallyEntangled N)) ≤
          hastingsScalar d.D d.pSame := by
      calc
        _ ≤ Real.negMulLog d.pSame +
            ∑ ij ∈ d.offPairs, Real.negMulLog (d.offWeight ij) := hbound
        _ ≤ Real.negMulLog d.pSame +
            (Real.negMulLog (1 - d.pSame) +
              (1 - d.pSame) * Real.log ((d.D * d.D - d.D : ℕ) : ℝ)) :=
          add_le_add (le_refl _) d.sum_negMulLog_offWeight_le
        _ = hastingsScalar d.D d.pSame := by
          unfold hastingsScalar
          ring
    exact hcombined.trans (hastingsScalar_le d.D_pos d.inv_D_le_pSame d.pSame_le_one)

end RandomUnitaryData

end

end Tensorization
