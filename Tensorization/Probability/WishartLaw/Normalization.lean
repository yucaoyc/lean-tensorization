module

public import Tensorization.Probability.WishartLaw.SpectralLaw
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix
open Tensorization Tensorization.HaarGaussian

noncomputable section

/-- The scalar inequality used for the coordinate powers in the cell estimate. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hx1 : 0 ≤ 1 - x := by linarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    simpa only [add_comm] using Real.add_one_le_exp (2 * x)
  have hone : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    calc
      1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
      _ ≤ (1 - x) * Real.exp (2 * x) :=
        mul_le_mul_of_nonneg_left hexp hx1
  have hcancel : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add]
    simp
  apply le_of_mul_le_mul_right (a := Real.exp (2 * x))
  · rw [hcancel]
    exact hone
  · exact Real.exp_pos (2 * x)

/-- Arithmetic-progression center of the normalization cell; `D + 1` is `d`. -/
def cellCenter (n D : ℕ) (i : Fin (D + 1)) : ℝ :=
  1 / (D + 1 : ℝ) + ((i : ℝ) - (D : ℝ) / 2) / (n : ℝ)

theorem sum_cellCenter (n D : ℕ) (hn : n ≠ 0) :
    ∑ i, cellCenter n D i = 1 := by
  have hsum : (∑ i : Fin (D + 1), (i : ℝ)) * 2 = (D : ℝ) * (D + 1) := by
    rw [Fin.sum_univ_eq_sum_range]
    have hnat := Finset.sum_range_id_mul_two (D + 1)
    simp only [Nat.add_sub_cancel] at hnat
    have hreal := congrArg (fun k : ℕ => (k : ℝ)) hnat
    push_cast at hreal
    simpa [mul_comm] using hreal
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hdreal : (D + 1 : ℝ) ≠ 0 := by positivity
  calc
    (∑ i, cellCenter n D i) =
        (∑ _i : Fin (D + 1), (1 / (D + 1 : ℝ))) +
          (∑ i : Fin (D + 1), ((i : ℝ) - (D : ℝ) / 2)) / (n : ℝ) := by
      simp only [cellCenter, Finset.sum_add_distrib, Finset.sum_div]
    _ = 1 + ((∑ i : Fin (D + 1), (i : ℝ)) -
          (D + 1 : ℝ) * ((D : ℝ) / 2)) / (n : ℝ) := by
      simp [Finset.sum_sub_distrib, hdreal]
    _ = 1 := by
      have hz : (∑ i : Fin (D + 1), (i : ℝ)) -
          (D + 1 : ℝ) * ((D : ℝ) / 2) = 0 := by
        field_simp at hsum ⊢
        linarith
      rw [hz]
      simp

/-- Common width of each open interval in the cell. -/
def cellStep (n D : ℕ) : ℝ := (16 * (D + 1 : ℝ) * (n : ℝ))⁻¹

/-- Cell in the first `D` coordinates of the `simplexReference` chart. -/
def normalizationCell (n D : ℕ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun j : Fin D =>
    Set.Ioo (cellCenter n D j.castSucc) (cellCenter n D j.castSucc + cellStep n D)

theorem volume_normalizationCell {n D : ℕ} (hn : 0 < n) (hD : 0 < D + 1) :
    volume (normalizationCell n D) = ENNReal.ofReal (cellStep n D ^ D) := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hdreal : (0 : ℝ) < D + 1 := by exact_mod_cast hD
  have hstep : 0 ≤ cellStep n D := by
    unfold cellStep
    positivity
  rw [normalizationCell, Real.volume_pi_Ioo]
  have hwidth : ∀ j : Fin D,
      cellCenter n D j.castSucc + cellStep n D - cellCenter n D j.castSucc =
        cellStep n D := fun _ => by ring
  simp_rw [hwidth]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => hstep]
  simp

/-- The constant absorbed by the final additional factor of `n`. -/
def cellConstant (d : ℕ) : ℝ :=
  (7 / 8 : ℝ) ^ (d * (d - 1)) * (16 * d : ℝ)⁻¹ ^ (d - 1) *
    Real.exp (-2 * (d : ℝ) ^ 4)

/-- Explicit eventual threshold for the Wishart normalization estimate. -/
def wishartNormalizationThreshold (d : ℕ) : ℕ :=
  max (2 * d ^ 2) (Nat.ceil (cellConstant d)⁻¹)

/-- The cell lower bound implies the inverse bound after absorbing `C` with one power of `n`. -/
theorem inv_le_of_cell_bound {C B n Z : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hC : 0 < C) (hB : 0 < B) (hn : 1 ≤ n)
    (hZ : C * B / n ^ (k - 1) ≤ Z) (hCn : 1 ≤ C * n) :
    Z⁻¹ ≤ n ^ k / B := by
  have hnpos : 0 < n := by linarith
  have hpowpos : 0 < n ^ (k - 1) := pow_pos hnpos _
  have hZpos : 0 < Z := by
    have hleft : 0 < C * B / n ^ (k - 1) := by positivity
    exact hleft.trans_le hZ
  have hpow : n ^ (k - 1) * n = n ^ k := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [pow_succ]
  have hfirst : B ≤ C * B * n := by
    calc
      B = 1 * B := by simp
      _ ≤ (C * n) * B := mul_le_mul_of_nonneg_right hCn hB.le
      _ = C * B * n := by ring
  have hsecond : C * B * n ≤ Z * n ^ k := by
    have hz : C * B ≤ Z * n ^ (k - 1) := (div_le_iff₀ hpowpos).mp hZ
    calc
      C * B * n ≤ (Z * n ^ (k - 1)) * n :=
        mul_le_mul_of_nonneg_right hz hnpos.le
      _ = Z * n ^ k := by rw [mul_assoc, hpow]
  have hfinal : B ≤ Z * n ^ k := hfirst.trans hsecond
  rw [le_div_iff₀ hB]
  apply le_of_mul_le_mul_right (a := Z)
  · calc
      Z⁻¹ * B * Z = B := by field_simp [hZpos.ne']
      _ ≤ Z * n ^ k := hfinal
      _ = n ^ k * Z := by ring
  · exact hZpos

private theorem cell_last_lower {n D : ℕ} (hn : n ≠ 0) {y : Fin D → ℝ}
    (hy : y ∈ normalizationCell n D) :
    cellCenter n D (Fin.last D) - (D : ℝ) * cellStep n D ≤
      simplexComplete y (Fin.last D) := by
  have hmem (j : Fin D) := hy j (Set.mem_univ j)
  have hsum : (∑ j : Fin D, y j) ≤
      ∑ j : Fin D, (cellCenter n D j.castSucc + cellStep n D) :=
    Finset.sum_le_sum fun j _ => (hmem j).2.le
  have hsum' : (∑ j : Fin D, y j) ≤
      (∑ j : Fin D, cellCenter n D j.castSucc) + (D : ℝ) * cellStep n D := by
    calc
      (∑ j : Fin D, y j) ≤
          ∑ j : Fin D, (cellCenter n D j.castSucc + cellStep n D) := hsum
      _ = (∑ j : Fin D, cellCenter n D j.castSucc) +
          ∑ _j : Fin D, cellStep n D := Finset.sum_add_distrib
      _ = (∑ j : Fin D, cellCenter n D j.castSucc) +
          (D : ℝ) * cellStep n D := by simp
  have hcenter : (∑ j : Fin D, cellCenter n D j.castSucc) =
      1 - cellCenter n D (Fin.last D) := by
    have htotal := sum_cellCenter n D hn
    rw [Fin.sum_univ_castSucc] at htotal
    linarith
  simp only [simplexComplete_last]
  linarith

private theorem cell_center_error_lower {n D : ℕ}
    (hn : 2 * (D + 1) ^ 2 ≤ n) (i : Fin (D + 1)) :
    1 - (D + 1 : ℝ) ^ 2 / (n : ℝ) ≤
      (D + 1 : ℝ) *
        (cellCenter n D i - (D : ℝ) * cellStep n D) := by
  have hnR : 2 * (D + 1 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by
    have hpos : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn
    exact_mod_cast hpos
  have hdpos : (0 : ℝ) < D + 1 := by positivity
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hiD : (i : ℝ) ≤ (D : ℝ) := by exact_mod_cast i.is_le
  rw [cellCenter, cellStep]
  field_simp [ne_of_gt hnpos, ne_of_gt hdpos]
  nlinarith [sq_nonneg ((D : ℝ) - 1)]

private theorem cell_coordinate_scaled_lower {n D : ℕ}
    (hn : 2 * (D + 1) ^ 2 ≤ n) {y : Fin D → ℝ}
    (hy : y ∈ normalizationCell n D) (i : Fin (D + 1)) :
    1 - (D + 1 : ℝ) ^ 2 / (n : ℝ) ≤
      (D + 1 : ℝ) * simplexComplete y i := by
  have hn0 : n ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn)
  have hdpos : (0 : ℝ) < D + 1 := by positivity
  have hstep : 0 ≤ (D : ℝ) * cellStep n D := by
    unfold cellStep
    positivity
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hlast := cell_last_lower hn0 hy
    have hcenter := cell_center_error_lower hn (Fin.last D)
    calc
      1 - (D + 1 : ℝ) ^ 2 / (n : ℝ) ≤
          (D + 1 : ℝ) *
            (cellCenter n D (Fin.last D) - (D : ℝ) * cellStep n D) := hcenter
      _ ≤ (D + 1 : ℝ) * simplexComplete y (Fin.last D) :=
        mul_le_mul_of_nonneg_left hlast hdpos.le
  · have hmem := hy j (Set.mem_univ j)
    have hcenter := cell_center_error_lower hn j.castSucc
    simp only [simplexComplete_castSucc]
    calc
      1 - (D + 1 : ℝ) ^ 2 / (n : ℝ) ≤
          (D + 1 : ℝ) *
            (cellCenter n D j.castSucc - (D : ℝ) * cellStep n D) := hcenter
      _ ≤ (D + 1 : ℝ) * cellCenter n D j.castSucc := by
        apply mul_le_mul_of_nonneg_left _ hdpos.le
        linarith
      _ ≤ (D + 1 : ℝ) * y j :=
        mul_le_mul_of_nonneg_left hmem.1.le hdpos.le

private theorem cell_last_upper {n D : ℕ} (hn : n ≠ 0) {y : Fin D → ℝ}
    (hy : y ∈ normalizationCell n D) :
    simplexComplete y (Fin.last D) ≤ cellCenter n D (Fin.last D) := by
  have hmem (j : Fin D) := hy j (Set.mem_univ j)
  have hsum : (∑ j : Fin D, cellCenter n D j.castSucc) ≤ ∑ j : Fin D, y j :=
    Finset.sum_le_sum fun j _ => (hmem j).1.le
  have hcenter : (∑ j : Fin D, cellCenter n D j.castSucc) =
      1 - cellCenter n D (Fin.last D) := by
    have htotal := sum_cellCenter n D hn
    rw [Fin.sum_univ_castSucc] at htotal
    linarith
  simp only [simplexComplete_last]
  linarith

private theorem cell_coordinate_deviation {n D : ℕ}
    (hn : 2 * (D + 1) ^ 2 ≤ n) {y : Fin D → ℝ}
    (hy : y ∈ normalizationCell n D) (i : Fin (D + 1)) :
    |simplexComplete y i - cellCenter n D i| ≤ (D + 1 : ℝ) * cellStep n D := by
  have hn0 : n ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn)
  have hnposNat : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hstep : 0 ≤ cellStep n D := by
    unfold cellStep
    positivity
  have hdstep : 0 ≤ (D + 1 : ℝ) * cellStep n D := mul_nonneg (by positivity) hstep
  have hDstep : (D : ℝ) * cellStep n D ≤ (D + 1 : ℝ) * cellStep n D := by
    exact mul_le_mul_of_nonneg_right (by norm_num) hstep
  have hstepD : cellStep n D ≤ (D + 1 : ℝ) * cellStep n D := by
    have hdone : (1 : ℝ) ≤ D + 1 := by norm_num
    nlinarith
  have hlower : cellCenter n D i - (D + 1 : ℝ) * cellStep n D ≤
      simplexComplete y i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hlast := cell_last_lower hn0 hy
      linarith
    · have hmem := hy j (Set.mem_univ j)
      simp only [simplexComplete_castSucc]
      linarith [hmem.1]
  have hupper : simplexComplete y i ≤
      cellCenter n D i + (D + 1 : ℝ) * cellStep n D := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hlast := cell_last_upper hn0 hy
      linarith
    · have hmem := hy j (Set.mem_univ j)
      simp only [simplexComplete_castSucc]
      linarith [hmem.2]
  rw [abs_le]
  constructor <;> linarith

private theorem cell_pair_gap_lower {n D : ℕ}
    (hn : 2 * (D + 1) ^ 2 ≤ n) {y : Fin D → ℝ}
    (hy : y ∈ normalizationCell n D) {i j : Fin (D + 1)} (hij : i < j) :
    7 / (8 * (n : ℝ)) ≤ simplexComplete y j - simplexComplete y i := by
  have hnposNat : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hi := abs_le.mp (cell_coordinate_deviation hn hy i)
  have hj := abs_le.mp (cell_coordinate_deviation hn hy j)
  have hstep : (D + 1 : ℝ) * cellStep n D = 1 / (16 * (n : ℝ)) := by
    rw [cellStep]
    field_simp [ne_of_gt hnpos]
  rw [hstep] at hi hj
  have hijNat : i.val + 1 ≤ j.val := hij
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hijNat
  have hone : 1 / (n : ℝ) ≤ ((j : ℝ) - (i : ℝ)) / (n : ℝ) := by
    apply (div_le_div_iff_of_pos_right hnpos).2
    linarith
  have hcenter : cellCenter n D j - cellCenter n D i =
      ((j : ℝ) - (i : ℝ)) / (n : ℝ) := by
    rw [cellCenter, cellCenter]
    ring
  calc
    7 / (8 * (n : ℝ)) = 1 / (n : ℝ) - 2 * (1 / (16 * (n : ℝ))) := by
      field_simp [ne_of_gt hnpos]
      ring
    _ ≤ (cellCenter n D j - cellCenter n D i) +
        (simplexComplete y j - cellCenter n D j) -
          (simplexComplete y i - cellCenter n D i) := by
      rw [hcenter]
      linarith [hi.1, hi.2, hj.1, hj.2]
    _ = simplexComplete y j - simplexComplete y i := by ring

private noncomputable def normalizationUpperPairEquiv (d : ℕ) :
    (Σ i : Fin d, ↥(Finset.Ioi i)) ≃ UpperPair d where
  toFun p := ⟨(p.1, p.2.1), Finset.mem_Ioi.mp p.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, Finset.mem_Ioi.mpr p.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_normalizationUpperPair (d : ℕ) :
    Fintype.card (UpperPair d) = d * (d - 1) / 2 := by
  classical
  calc
    Fintype.card (UpperPair d) = Fintype.card (Σ i : Fin d, ↥(Finset.Ioi i)) :=
      Fintype.card_congr (normalizationUpperPairEquiv d).symm
    _ = ∑ i : Fin d, Fintype.card ↥(Finset.Ioi i) := Fintype.card_sigma
    _ = ∑ i : Fin d, (d - 1 - i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.card_coe, Fin.card_Ioi]
    _ = d * (d - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range]
      simpa using (Finset.sum_range_reflect (fun i => i) d).trans (Finset.sum_range_id d)

private theorem vandermondeSquared_eq_normalizationUpperPair_prod {d : ℕ}
    (w : Fin d → ℝ) :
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
      exact (Fintype.prod_equiv (normalizationUpperPairEquiv d).symm
        (fun p : UpperPair d => (w p.1.2 - w p.1.1) ^ 2)
        (fun p : (Σ i : Fin d, ↥(Finset.Ioi i)) => (w p.2.1 - w p.1) ^ 2)
        (fun _ => rfl)).symm

/-- Every squared pair gap contributes at least `(7 / (8 * n))²` on the cell. -/
theorem vandermondeSquared_cell_lower {n D : ℕ}
    (hn : 2 * (D + 1) ^ 2 ≤ n) {y : Fin D → ℝ}
    (hy : y ∈ normalizationCell n D) :
    (7 / (8 * (n : ℝ))) ^ ((D + 1) * D) ≤
      vandermondeSquared (simplexComplete y) := by
  classical
  have hnposNat : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  let a : ℝ := 7 / (8 * (n : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hp (p : UpperPair (D + 1)) : a ^ 2 ≤
      (simplexComplete y p.1.2 - simplexComplete y p.1.1) ^ 2 := by
    apply pow_le_pow_left₀ ha _ 2
    exact cell_pair_gap_lower hn hy p.2
  rw [vandermondeSquared_eq_normalizationUpperPair_prod]
  calc
    (7 / (8 * (n : ℝ))) ^ ((D + 1) * D) =
        ∏ _p : UpperPair (D + 1), a ^ 2 := by
      rw [Finset.prod_const, ← pow_mul, Finset.card_univ, card_normalizationUpperPair,
        Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (D + 1))]
      simp [a, Nat.mul_comm]
    _ ≤ ∏ p : UpperPair (D + 1),
        (simplexComplete y p.1.2 - simplexComplete y p.1.1) ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg a) (fun p _ => hp p)

/-- The coordinate powers lose only the explicit exponential-in-`d` factor on the cell. -/
theorem cell_coordinateProduct_lower {n D : ℕ}
    (hn : 2 * (D + 1) ^ 2 ≤ n) {y : Fin D → ℝ}
    (hy : y ∈ normalizationCell n D) :
    Real.exp (-2 * (D + 1 : ℝ) ^ 4) *
        ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹ ≤
      ∏ i, simplexComplete y i ^ (n - (D + 1)) := by
  classical
  have hnposNat : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hdpos : (0 : ℝ) < D + 1 := by positivity
  have hd1 : (1 : ℝ) ≤ D + 1 := by norm_num
  have hnR : 2 * (D + 1 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (D + 1 : ℝ) ^ 2 / (n : ℝ)
  let m : ℕ := n - (D + 1)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1 / 2 := by
    dsimp [x]
    apply (div_le_iff₀ hnpos).2
    nlinarith
  have ha : 0 ≤ 1 - x := by linarith
  have hpow (i : Fin (D + 1)) : (1 - x) ^ m ≤
      ((D + 1 : ℝ) * simplexComplete y i) ^ m := by
    apply pow_le_pow_left₀ ha _ m
    exact cell_coordinate_scaled_lower hn hy i
  have hprod : (∏ _i : Fin (D + 1), (1 - x) ^ m) ≤
      ∏ i : Fin (D + 1), ((D + 1 : ℝ) * simplexComplete y i) ^ m :=
    Finset.prod_le_prod₀ (fun _ _ => pow_nonneg ha _) (fun i _ => hpow i)
  have hprod' : (1 - x) ^ ((D + 1) * m) ≤
      (D + 1 : ℝ) ^ ((D + 1) * m) *
        ∏ i, simplexComplete y i ^ m := by
    calc
      (1 - x) ^ ((D + 1) * m) = ∏ _i : Fin (D + 1), (1 - x) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        congr 1
        exact Nat.mul_comm _ _
      _ ≤ ∏ i : Fin (D + 1), ((D + 1 : ℝ) * simplexComplete y i) ^ m := hprod
      _ = (D + 1 : ℝ) ^ ((D + 1) * m) *
          ∏ i, simplexComplete y i ^ m := by
        simp_rw [mul_pow]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
        congr 2
        exact Nat.mul_comm _ _
  have hexpPow := pow_le_pow_left₀ (Real.exp_nonneg (-2 * x))
    (exp_neg_two_mul_le_one_sub hx0 hx) ((D + 1) * m)
  rw [← Real.exp_nat_mul] at hexpPow
  have hm : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.sub_le n (D + 1))
  have hmul₁ : (D + 1 : ℝ) ^ 3 * m ≤ (D + 1 : ℝ) ^ 3 * n :=
    mul_le_mul_of_nonneg_left hm (pow_nonneg hdpos.le _)
  have hpow₃₄ : (D + 1 : ℝ) ^ 3 ≤ (D + 1 : ℝ) ^ 4 := by
    calc
      (D + 1 : ℝ) ^ 3 = (D + 1 : ℝ) ^ 3 * 1 := by ring
      _ ≤ (D + 1 : ℝ) ^ 3 * (D + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hd1 (pow_nonneg hdpos.le _)
      _ = (D + 1 : ℝ) ^ 4 := by ring
  have hmul₂ : (D + 1 : ℝ) ^ 3 * n ≤ (D + 1 : ℝ) ^ 4 * n :=
    mul_le_mul_of_nonneg_right hpow₃₄ hnpos.le
  have hxmul : x * (D + 1 : ℝ) * (m : ℝ) ≤ (D + 1 : ℝ) ^ 4 := by
    calc
      x * (D + 1 : ℝ) * (m : ℝ) =
          ((D + 1 : ℝ) ^ 3 * m) / (n : ℝ) := by
        dsimp [x]
        ring
      _ ≤ (D + 1 : ℝ) ^ 4 := by
        apply (div_le_iff₀ hnpos).2
        exact hmul₁.trans hmul₂
  have hexponent : -2 * (D + 1 : ℝ) ^ 4 ≤
      (((D + 1) * m : ℕ) : ℝ) * (-2 * x) := by
    push_cast
    nlinarith
  have hexpTotal : Real.exp (-2 * (D + 1 : ℝ) ^ 4) ≤
      (1 - x) ^ ((D + 1) * m) :=
    (Real.exp_le_exp.mpr hexponent).trans hexpPow
  have hden : 0 < (D + 1 : ℝ) ^ ((D + 1) * m) := pow_pos hdpos _
  change Real.exp (-2 * (D + 1 : ℝ) ^ 4) *
      ((D + 1 : ℝ) ^ ((D + 1) * m))⁻¹ ≤
    ∏ i, simplexComplete y i ^ m
  rw [← div_eq_mul_inv, div_le_iff₀ hden]
  calc
    Real.exp (-2 * (D + 1 : ℝ) ^ 4) ≤ (1 - x) ^ ((D + 1) * m) := hexpTotal
    _ ≤ (D + 1 : ℝ) ^ ((D + 1) * m) *
        ∏ i, simplexComplete y i ^ m := hprod'
    _ = (∏ i, simplexComplete y i ^ m) *
        (D + 1 : ℝ) ^ ((D + 1) * m) := mul_comm _ _

/-- The explicit cell lies in the open coordinate simplex in the Wishart range. -/
theorem normalizationCell_subset {n D : ℕ}
    (hn : 2 * (D + 1) ^ 2 ≤ n) :
    normalizationCell n D ⊆ simplexOpenChart D := by
  intro y hy
  have hnposNat : 0 < n :=
    lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hdpos : (0 : ℝ) < D + 1 := by positivity
  have hnR : 2 * (D + 1 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio : (D + 1 : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hnpos).2
    nlinarith
  have hcoord (i : Fin (D + 1)) : 0 < simplexComplete y i := by
    have hlower := cell_coordinate_scaled_lower hn hy i
    have hprod : 0 < (D + 1 : ℝ) * simplexComplete y i := by
      apply lt_of_lt_of_le _ hlower
      linarith
    exact (mul_pos_iff_of_pos_left hdpos).mp hprod
  constructor
  · intro j
    simpa only [simplexComplete_castSucc] using hcoord j.castSucc
  · have hlast := hcoord (Fin.last D)
    simp only [simplexComplete_last] at hlast
    linarith

private def normalizationChartKernel (n D : ℕ) (y : Fin D → ℝ) : ℝ :=
  vandermondeSquared (simplexComplete y) * ∏ i, simplexComplete y i ^ (n - (D + 1))

private theorem normalizationChartKernel_eq {n D : ℕ} (x : SimplexChart D) :
    normalizationChartKernel n D x.1 = wishartKernelReal n D (simplexChartEquiv D x) := rfl

private theorem measurableSet_normalizationCell (n D : ℕ) :
    MeasurableSet (normalizationCell n D) := by
  rw [normalizationCell]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private theorem wishartNormalizer_eq_closedChart (n D : ℕ) :
    wishartNormalizer n D = ∫ y in simplexClosedChart D, normalizationChartKernel n D y := by
  rw [wishartNormalizer, simplexReference, integral_map_equiv]
  calc
    (∫ x : SimplexChart D, wishartKernelReal n D (simplexChartEquiv D x)
        ∂simplexChartMeasure D) =
        ∫ x : SimplexChart D, normalizationChartKernel n D x.1 ∂simplexChartMeasure D := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (normalizationChartKernel_eq x).symm
    _ = ∫ y in simplexClosedChart D, normalizationChartKernel n D y := by
      change (∫ x : ↥(simplexClosedChart D), normalizationChartKernel n D x.1
        ∂Measure.comap Subtype.val volume) = _
      exact integral_subtype_comap (measurableSet_simplexClosedChart D)
        (normalizationChartKernel n D)

private theorem integrableOn_normalizationChartKernel (n D : ℕ) :
    IntegrableOn (normalizationChartKernel n D) (simplexClosedChart D) := by
  have hIntMap : Integrable (wishartKernelReal n D)
      (Measure.map (simplexChartEquiv D) (simplexChartMeasure D)) := by
    change Integrable (wishartKernelReal n D) (simplexReference D)
    exact integrable_wishartKernelReal n D
  have hIntSub : Integrable (fun x : SimplexChart D => normalizationChartKernel n D x.1)
      (simplexChartMeasure D) := by
    have h := (integrable_map_measure (measurable_wishartKernelReal n D).aestronglyMeasurable
      (simplexChartEquiv D).measurable.aemeasurable).mp hIntMap
    simpa only [Function.comp_def, normalizationChartKernel_eq] using h
  rw [IntegrableOn, ← map_comap_subtype_coe (measurableSet_simplexClosedChart D)]
  apply (MeasurableEmbedding.subtype_coe (measurableSet_simplexClosedChart D)).integrable_map_iff.mpr
  change Integrable (fun x : ↥(simplexClosedChart D) => normalizationChartKernel n D x.1)
    (Measure.comap Subtype.val volume)
  exact hIntSub

private theorem normalizationChartKernel_nonneg_on_closedChart (n D : ℕ) :
    0 ≤ᵐ[(volume : Measure (Fin D → ℝ)).restrict (simplexClosedChart D)]
      normalizationChartKernel n D := by
  filter_upwards [ae_restrict_mem (measurableSet_simplexClosedChart D)] with y hy
  change (0 : ℝ) ≤ normalizationChartKernel n D y
  rw [normalizationChartKernel_eq ⟨y, hy⟩]
  exact wishartKernelReal_nonneg n D _

private theorem cell_lower_algebra {n D : ℕ} (hn : 0 < n) :
    cellStep n D ^ D *
        ((7 / (8 * (n : ℝ))) ^ ((D + 1) * D) *
          (Real.exp (-2 * (D + 1 : ℝ) ^ 4) *
            ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹)) =
      cellConstant (D + 1) *
          ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹ /
        (n : ℝ) ^ ((D + 1) ^ 2 - 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hexponent : (D + 1) * D + D = (D + 1) ^ 2 - 1 := by
    have hsquare : (D + 1) ^ 2 = (D + 1) * D + (D + 1) := by ring
    rw [hsquare]
    omega
  have hgap : 7 / (8 * (n : ℝ)) = (7 / 8 : ℝ) * (n : ℝ)⁻¹ := by
    field_simp [ne_of_gt hnR]
  have hstep : cellStep n D = (16 * (D + 1 : ℝ))⁻¹ * (n : ℝ)⁻¹ := by
    rw [cellStep, mul_inv]
  have hnpow : (n : ℝ)⁻¹ ^ D * (n : ℝ)⁻¹ ^ ((D + 1) * D) =
      ((n : ℝ) ^ ((D + 1) ^ 2 - 1))⁻¹ := by
    rw [← pow_add, ← inv_pow]
    rw [show D + (D + 1) * D = (D + 1) ^ 2 - 1 by
      simpa [Nat.add_comm] using hexponent]
  rw [hstep, hgap]
  simp_rw [mul_pow, inv_pow]
  calc
    ((16 * (D + 1 : ℝ)) ^ D)⁻¹ * ((n : ℝ) ^ D)⁻¹ *
        ((7 / 8 : ℝ) ^ ((D + 1) * D) * ((n : ℝ) ^ ((D + 1) * D))⁻¹ *
          (Real.exp (-2 * (D + 1 : ℝ) ^ 4) *
            ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹)) =
        ((7 / 8 : ℝ) ^ ((D + 1) * D) * (16 * (D + 1 : ℝ))⁻¹ ^ D *
          Real.exp (-2 * (D + 1 : ℝ) ^ 4) *
            ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹) *
          ((n : ℝ)⁻¹ ^ D * (n : ℝ)⁻¹ ^ ((D + 1) * D)) := by
      rw [inv_pow]
      ring
    _ = cellConstant (D + 1) *
          ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹ /
        (n : ℝ) ^ ((D + 1) ^ 2 - 1) := by
      rw [hnpow, cellConstant]
      simp only [Nat.succ_sub_one]
      push_cast
      ring

/-- The exact cell lower bound for the full simplex Bochner integral. -/
theorem wishartNormalizer_cell_lower {n D : ℕ}
    (hn : 2 * (D + 1) ^ 2 ≤ n) :
    cellConstant (D + 1) *
        ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹ /
          (n : ℝ) ^ ((D + 1) ^ 2 - 1) ≤
      wishartNormalizer n D := by
  have hnposNat : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 * (D + 1) ^ 2) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hdpos : (0 : ℝ) < D + 1 := by positivity
  let A : ℝ := (7 / (8 * (n : ℝ))) ^ ((D + 1) * D)
  let B : ℝ := Real.exp (-2 * (D + 1 : ℝ) ^ 4) *
    ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hsubset : normalizationCell n D ⊆ simplexClosedChart D := by
    intro y hy
    have hopen := normalizationCell_subset hn hy
    exact ⟨fun j => (hopen.1 j).le, hopen.2.le⟩
  have hpoint (y : Fin D → ℝ) (hy : y ∈ normalizationCell n D) :
      A * B ≤ normalizationChartKernel n D y := by
    have hV := vandermondeSquared_cell_lower hn hy
    have hP := cell_coordinateProduct_lower hn hy
    exact mul_le_mul hV hP hB (vandermondeSquared_nonneg _)
  have hcellFinite : volume (normalizationCell n D) ≠ ∞ := by
    rw [volume_normalizationCell hnposNat (by omega)]
    exact ENNReal.ofReal_ne_top
  have hfirst : (∫ _y in normalizationCell n D, A * B) ≤
      ∫ y in normalizationCell n D, normalizationChartKernel n D y := by
    exact setIntegral_mono_on (integrableOn_const hcellFinite)
      ((integrableOn_normalizationChartKernel n D).mono_set hsubset)
      (measurableSet_normalizationCell n D) hpoint
  have hsecond : (∫ y in normalizationCell n D, normalizationChartKernel n D y) ≤
      ∫ y in simplexClosedChart D, normalizationChartKernel n D y := by
    exact integral_mono_measure (Measure.restrict_mono hsubset le_rfl)
      (normalizationChartKernel_nonneg_on_closedChart n D)
      (integrableOn_normalizationChartKernel n D)
  have hstep : 0 ≤ cellStep n D := by
    unfold cellStep
    positivity
  have hconst : (∫ _y in normalizationCell n D, A * B) =
      cellStep n D ^ D * (A * B) := by
    rw [setIntegral_const, smul_eq_mul]
    congr 1
    change (volume (normalizationCell n D)).toReal = cellStep n D ^ D
    rw [volume_normalizationCell hnposNat (by omega),
      ENNReal.toReal_ofReal (pow_nonneg hstep _)]
  rw [← cell_lower_algebra hnposNat]
  change cellStep n D ^ D * (A * B) ≤ wishartNormalizer n D
  rw [← hconst, wishartNormalizer_eq_closedChart]
  exact hfirst.trans hsecond

private theorem cellConstant_pos (d : ℕ) : 0 < cellConstant d := by
  cases d with
  | zero => norm_num [cellConstant]
  | succ d =>
      unfold cellConstant
      positivity

/-- The explicit eventual inverse-normalizer bound, with `d = D + 1`. -/
theorem wishartNormalizer_inv_le {n D : ℕ}
    (hn : wishartNormalizationThreshold (D + 1) ≤ n) :
    (wishartNormalizer n D)⁻¹ ≤
      (n : ℝ) ^ ((D + 1) ^ 2) *
        (D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))) := by
  have htwo : 2 * (D + 1) ^ 2 ≤ n :=
    (Nat.le_max_left _ _).trans hn
  have hceil : Nat.ceil (cellConstant (D + 1))⁻¹ ≤ n :=
    (Nat.le_max_right _ _).trans hn
  have hnposNat : 0 < n :=
    (by positivity : 0 < 2 * (D + 1) ^ 2).trans_le htwo
  have hn1Nat : 1 ≤ n := hnposNat
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1Nat
  have hdpos : (0 : ℝ) < D + 1 := by positivity
  have hC : 0 < cellConstant (D + 1) := cellConstant_pos _
  have hB : 0 < ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹ := by
    positivity
  have hk : 1 ≤ (D + 1) ^ 2 := by
    have h : 0 < (D + 1) ^ 2 := by positivity
    exact h
  have hinv : (cellConstant (D + 1))⁻¹ ≤ (n : ℝ) := Nat.ceil_le.mp hceil
  have hCn : 1 ≤ cellConstant (D + 1) * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hinv hC.le
    rw [mul_inv_cancel₀ hC.ne'] at h
    exact h
  have hmain := inv_le_of_cell_bound
    (C := cellConstant (D + 1))
    (B := ((D + 1 : ℝ) ^ ((D + 1) * (n - (D + 1))))⁻¹)
    (n := (n : ℝ)) (Z := wishartNormalizer n D) (k := (D + 1) ^ 2)
    hk hC hB hn1 (wishartNormalizer_cell_lower htwo) hCn
  simpa only [div_eq_mul_inv, inv_inv] using hmain

/-- Positive-`d` form of the explicit eventual inverse-normalizer bound. -/
theorem wishartNormalizer_inv_le_of_pos {d n : ℕ} (hd : 0 < d)
    (hn : wishartNormalizationThreshold d ≤ n) :
    (wishartNormalizer n (d - 1))⁻¹ ≤
      (n : ℝ) ^ (d ^ 2) * (d : ℝ) ^ (d * (n - d)) := by
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd).elim
  | succ d =>
      simpa only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one] using
        (wishartNormalizer_inv_le (D := d) hn)

end

end Tensorization.WishartLaw
