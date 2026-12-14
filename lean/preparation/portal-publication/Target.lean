import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p a b : ℕ), Nat.Prime p → Odd p → 0 < b → b < a →
    ∃ n : ℕ, 0 < n ∧ ¬ ((p * n - 1) ∣ Nat.choose (a * n) (b * n))
