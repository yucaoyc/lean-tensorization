module

public import Tensorization.ChiSquare.Mixed

@[expose] public section

namespace Tensorization

noncomputable section

/-- The dimension of a nonempty, left-associated finite tensor product. -/
def dimensionPi : {N : ℕ} → (Fin (N + 1) → ℕ) → ℕ
  | 0, n => n 0
  | N + 1, n =>
      dimensionPi (fun j : Fin (N + 1) => n j.castSucc) * n (Fin.last (N + 1))

/-- The tensor product of a nonempty finite family of states, associated to the left. -/
def statePi : {N : ℕ} → {n : Fin (N + 1) → ℕ} →
    (∀ j, CMatrix (n j)) → CMatrix (dimensionPi n)
  | 0, _, σ => σ 0
  | N + 1, _, σ =>
      tensorMatrix (statePi (fun j : Fin (N + 1) => σ j.castSucc))
        (σ (Fin.last (N + 1)))

/-- The tensor product of a nonempty finite family of channels, associated to the left. -/
def channelPi : {N : ℕ} → {n m : Fin (N + 1) → ℕ} →
    (∀ j, QuantumChannel (n j) (m j)) →
      QuantumChannel (dimensionPi n) (dimensionPi m)
  | 0, _, _, E => E 0
  | N + 1, _, _, E =>
      (channelPi (fun j : Fin (N + 1) => E j.castSucc)).tensor (E (Fin.last (N + 1)))

/-- Full-rank density is closed under the nonempty finite state fold. -/
theorem isFullRankDensity_statePi {N : ℕ} {n : Fin (N + 1) → ℕ}
    (σ : ∀ j, CMatrix (n j)) (hσ : ∀ j, IsFullRankDensity (σ j)) :
    IsFullRankDensity (statePi σ) := by
  induction N with
  | zero => exact hσ 0
  | succ N ih =>
      exact isFullRankDensity_tensor
        (ih (fun j : Fin (N + 1) => σ j.castSucc) (fun j => hσ j.castSucc))
        (hσ (Fin.last (N + 1)))

/-- The finite channel fold acts factorwise on the finite state fold. -/
theorem channelPi_apply_statePi {N : ℕ} {n m : Fin (N + 1) → ℕ}
    (E : ∀ j, QuantumChannel (n j) (m j)) (σ : ∀ j, CMatrix (n j)) :
    (channelPi E).apply (statePi σ) = statePi (fun j => (E j).apply (σ j)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      exact (QuantumChannel.apply_tensor
        (channelPi (fun j : Fin (N + 1) => E j.castSucc)) (E (Fin.last (N + 1)))
        (statePi (fun j : Fin (N + 1) => σ j.castSucc)) (σ (Fin.last (N + 1)))).trans
        (congrArg₂ tensorMatrix
          (ih (fun j : Fin (N + 1) => E j.castSucc)
            (fun j : Fin (N + 1) => σ j.castSucc)) rfl)

/-- The output of the finite channel fold is full-rank density when every local input and
output is full-rank density. -/
theorem isFullRankDensity_channelPi_apply_statePi {N : ℕ} {n m : Fin (N + 1) → ℕ}
    (E : ∀ j, QuantumChannel (n j) (m j)) (σ : ∀ j, CMatrix (n j))
    (_hσ : ∀ j, IsFullRankDensity (σ j))
    (hEσ : ∀ j, IsFullRankDensity ((E j).apply (σ j))) :
    IsFullRankDensity ((channelPi E).apply (statePi σ)) := by
  rw [channelPi_apply_statePi]
  exact isFullRankDensity_statePi _ hEσ

/-- Quantum-classical channels are closed under the nonempty finite channel fold. -/
theorem isQuantumClassical_channelPi {N : ℕ} {n m : Fin (N + 1) → ℕ}
    (E : ∀ j, QuantumChannel (n j) (m j)) (hQC : ∀ j, IsQuantumClassical (E j)) :
    IsQuantumClassical (channelPi E) := by
  induction N with
  | zero => exact hQC 0
  | succ N ih =>
      exact IsQuantumClassical.tensor
        (ih (fun j : Fin (N + 1) => E j.castSucc) (fun j => hQC j.castSucc))
        (hQC (Fin.last (N + 1)))

/-- The maximum over one index is its unique value. -/
theorem finSup'_one (f : Fin 1 → ℝ) :
    Finset.sup' Finset.univ Finset.univ_nonempty f = f 0 := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ ?_
    intro j _
    rw [Fin.fin_one_eq_zero j]
  · exact Finset.le_sup' f (Finset.mem_univ 0)

/-- A nonempty finite maximum splits into the prefix maximum and the last value. -/
theorem finSup'_castSucc_last {N : ℕ} (f : Fin (N + 2) → ℝ) :
    Finset.sup' Finset.univ Finset.univ_nonempty f =
      max (Finset.sup' Finset.univ Finset.univ_nonempty
        (fun j : Fin (N + 1) => f j.castSucc)) (f (Fin.last (N + 1))) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ ?_
    intro j _
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact le_max_right _ _
    · exact (Finset.le_sup' (fun k : Fin (N + 1) => f k.castSucc)
        (Finset.mem_univ k)).trans (le_max_left _ _)
  · apply max_le
    · refine Finset.sup'_le Finset.univ_nonempty _ ?_
      intro j _
      exact Finset.le_sup' f (Finset.mem_univ j.castSucc)
    · exact Finset.le_sup' f (Finset.mem_univ (Fin.last (N + 1)))

/-- Nonempty finite-product case (i) of `thm::chisq_tensorize` in arXiv:1904.06562:
for `κ = κ₁/₂` and arbitrary rectangular quantum channels, the state-based SDPI
coefficient of the actual channel/state tensor folds is the maximum of the local
coefficients. The proof follows the paper's binary case and finite-product induction. -/
theorem chisqHalf_tensorization_finite {N : ℕ}
    {n m : Fin (N + 1) → ℕ}
    (E : ∀ j, QuantumChannel (n j) (m j))
    (σ : ∀ j, CMatrix (n j))
    (hσ : ∀ j, IsFullRankDensity (σ j))
    (hEσ : ∀ j, IsFullRankDensity ((E j).apply (σ j))) :
    chiSqStateSDPI kappaHalfWeight (channelPi E) (statePi σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun j => chiSqStateSDPI kappaHalfWeight (E j) (σ j)) := by
  induction N with
  | zero =>
      exact (finSup'_one
        (fun j => chiSqStateSDPI kappaHalfWeight (E j) (σ j))).symm
  | succ N ih =>
      calc
        chiSqStateSDPI kappaHalfWeight (channelPi E) (statePi σ) =
            max (chiSqStateSDPI kappaHalfWeight
                (channelPi (fun j : Fin (N + 1) => E j.castSucc))
                (statePi (fun j : Fin (N + 1) => σ j.castSucc)))
              (chiSqStateSDPI kappaHalfWeight (E (Fin.last (N + 1)))
                (σ (Fin.last (N + 1)))) :=
          chiSquareHalf_tensorization_two _ _ _ _
            (isFullRankDensity_statePi _ (fun j => hσ j.castSucc)) (hσ (Fin.last (N + 1)))
            (isFullRankDensity_channelPi_apply_statePi _ _
              (fun j => hσ j.castSucc) (fun j => hEσ j.castSucc))
            (hEσ (Fin.last (N + 1)))
        _ = max (Finset.sup' Finset.univ Finset.univ_nonempty
                (fun j : Fin (N + 1) =>
                  chiSqStateSDPI kappaHalfWeight (E j.castSucc) (σ j.castSucc)))
              (chiSqStateSDPI kappaHalfWeight (E (Fin.last (N + 1)))
                (σ (Fin.last (N + 1)))) := by
          rw [ih (fun j : Fin (N + 1) => E j.castSucc)
            (fun j : Fin (N + 1) => σ j.castSucc)
            (fun j => hσ j.castSucc) (fun j => hEσ j.castSucc)]
        _ = Finset.sup' Finset.univ Finset.univ_nonempty
              (fun j => chiSqStateSDPI kappaHalfWeight (E j) (σ j)) :=
          (finSup'_castSucc_last
            (fun j => chiSqStateSDPI kappaHalfWeight (E j) (σ j))).symm

/-- Nonempty finite-product case (ii) of `thm::chisq_tensorize` in arXiv:1904.06562:
for every admissible `κ ≥ κ₁/₂` and arbitrary rectangular quantum-classical channels,
the state-based SDPI coefficient of the actual channel/state tensor folds is the maximum
of the local coefficients. The proof follows the paper's binary case and finite-product
induction. -/
theorem chisqQC_tensorization_finite {N : ℕ}
    (κ : WeightFunction)
    (hκ : ∀ {x : ℝ}, 0 < x → kappaHalf x ≤ κ.toFun x)
    {n m : Fin (N + 1) → ℕ}
    (E : ∀ j, QuantumChannel (n j) (m j))
    (σ : ∀ j, CMatrix (n j))
    (hσ : ∀ j, IsFullRankDensity (σ j))
    (hEσ : ∀ j, IsFullRankDensity ((E j).apply (σ j)))
    (hQC : ∀ j, IsQuantumClassical (E j)) :
    chiSqStateSDPI κ (channelPi E) (statePi σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun j => chiSqStateSDPI κ (E j) (σ j)) := by
  induction N with
  | zero =>
      exact (finSup'_one (fun j => chiSqStateSDPI κ (E j) (σ j))).symm
  | succ N ih =>
      calc
        chiSqStateSDPI κ (channelPi E) (statePi σ) =
            max (chiSqStateSDPI κ
                (channelPi (fun j : Fin (N + 1) => E j.castSucc))
                (statePi (fun j : Fin (N + 1) => σ j.castSucc)))
              (chiSqStateSDPI κ (E (Fin.last (N + 1))) (σ (Fin.last (N + 1)))) :=
          chiSquareQC_tensorization_two κ hκ _ _
            (isQuantumClassical_channelPi _ (fun j => hQC j.castSucc))
            (hQC (Fin.last (N + 1))) _ _
            (isFullRankDensity_statePi _ (fun j => hσ j.castSucc)) (hσ (Fin.last (N + 1)))
            (isFullRankDensity_channelPi_apply_statePi _ _
              (fun j => hσ j.castSucc) (fun j => hEσ j.castSucc))
            (hEσ (Fin.last (N + 1)))
        _ = max (Finset.sup' Finset.univ Finset.univ_nonempty
                (fun j : Fin (N + 1) => chiSqStateSDPI κ (E j.castSucc) (σ j.castSucc)))
              (chiSqStateSDPI κ (E (Fin.last (N + 1))) (σ (Fin.last (N + 1)))) := by
          rw [ih (fun j : Fin (N + 1) => E j.castSucc)
            (fun j : Fin (N + 1) => σ j.castSucc)
            (fun j => hσ j.castSucc) (fun j => hEσ j.castSucc)
            (fun j => hQC j.castSucc)]
        _ = Finset.sup' Finset.univ Finset.univ_nonempty
              (fun j => chiSqStateSDPI κ (E j) (σ j)) :=
          (finSup'_castSucc_last (fun j => chiSqStateSDPI κ (E j) (σ j))).symm

end

end Tensorization
