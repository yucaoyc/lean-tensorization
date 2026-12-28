module

public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Tensorization.Counterexamples

def dampingMap (γ s : ℚ) : ℚ := γ + s - γ * s

def oneCopyEta (γ s : ℚ) : ℚ :=
  (1 - γ) * (1 - s ^ 2) / (1 - (dampingMap γ s) ^ 2)

def twoCopyLower (γ s : ℚ) : ℚ :=
  (1 - γ) ^ 2 * (1 + (dampingMap γ s) ^ 2) * (1 - s ^ 2) ^ 2 /
    ((1 + s ^ 2) * (1 - (dampingMap γ s) ^ 2) ^ 2)

def breakFactor (γ s : ℚ) : ℚ :=
  (1 - γ) * (1 + (dampingMap γ s) ^ 2) * (1 - s ^ 2) /
    ((1 + s ^ 2) * (1 - (dampingMap γ s) ^ 2))

theorem dampingMap_explicit : dampingMap (9 / 10) (1 / 2) = 19 / 20 := by
  norm_num [dampingMap]

theorem oneCopyEta_explicit : oneCopyEta (9 / 10) (1 / 2) = 10 / 13 := by
  norm_num [oneCopyEta, dampingMap]

theorem twoCopyLower_explicit : twoCopyLower (9 / 10) (1 / 2) = 761 / 845 := by
  norm_num [twoCopyLower, dampingMap]

theorem breakFactor_explicit : breakFactor (9 / 10) (1 / 2) = 761 / 650 := by
  norm_num [breakFactor, dampingMap]

theorem twoCopyLower_gt_oneCopyEta :
    twoCopyLower (9 / 10) (1 / 2) > oneCopyEta (9 / 10) (1 / 2) := by
  norm_num [twoCopyLower, oneCopyEta, dampingMap]

theorem corollary_margin :
    (1 - (3 / 40 : ℚ)) ^ 2 * breakFactor (9 / 10) (1 / 2) =
      1041809 / 1040000 := by
  norm_num [breakFactor, dampingMap]

theorem corollary_margin_pos :
    (1 - (3 / 40 : ℚ)) ^ 2 * breakFactor (9 / 10) (1 / 2) > 1 := by
  norm_num [breakFactor, dampingMap]

end Tensorization.Counterexamples
