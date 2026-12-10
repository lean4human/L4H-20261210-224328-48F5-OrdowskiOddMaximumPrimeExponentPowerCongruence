import Mathlib

def wishpool_target_prop : Prop :=
  let a (n : ℕ) : ℕ := n.primeFactors.sup n.factorization
  ∃ n : ℕ, Odd n ∧ 1 < a n ∧ Nat.ModEq n (2 ^ n) (2 ^ (a n))
