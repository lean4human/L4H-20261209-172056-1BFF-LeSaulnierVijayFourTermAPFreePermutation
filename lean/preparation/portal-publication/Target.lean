import Mathlib

/-- Four values in order with a common nonzero integer difference. -/
def leSaulnierVijayFourTermAP (a b c e : ℤ) : Prop :=
  ∃ d : ℤ, d ≠ 0 ∧ b = a + d ∧ c = b + d ∧ e = c + d

/-- The existence question on page 2 of arXiv:1004.1740v1. -/
def wishpool_target_prop : Prop :=
  ∃ p : ℕ ≃ {n : ℕ // 0 < n},
    ∀ i j k l : ℕ, i < j → j < k → k < l →
      ¬ leSaulnierVijayFourTermAP
        (Int.ofNat ((p i).val)) (Int.ofNat ((p j).val))
        (Int.ofNat ((p k).val)) (Int.ofNat ((p l).val))
