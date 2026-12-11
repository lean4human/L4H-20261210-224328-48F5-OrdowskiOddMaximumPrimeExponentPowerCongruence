/-
The prime-factor certificate adapts the Lean proof by Ansh Mishra
and Aryan Senthilkumar, https://zenodo.org/records/23064142.

MIT License

Copyright (c) 2026 Ansh Mishra and Aryan Senthilkumar

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Target

-- Mishra and Senthilkumar, Zenodo 23064142, give this witness to Ordowski’s third question.
private def witness : ℕ := 9687963167864344937

private theorem witnessPrimeList :
    [7, 631, 881, 3511, 3511, 201961].Perm witness.primeFactorsList := by
  apply Nat.primeFactorsList_unique
  · norm_num [witness]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem witnessMaxExponent : witness.primeFactors.sup witness.factorization = 2 := by
  have heq : [7, 631, 881, 3511, 3511, 201961].toFinset =
      witness.primeFactorsList.toFinset := by
    ext p
    simp only [List.mem_toFinset]
    exact witnessPrimeList.mem_iff
  have counts : (fun p => witness.factorization p) =
      fun p => [7, 631, 881, 3511, 3511, 201961].count p := by
    funext p
    exact Nat.primeFactorsList_count_eq.symm.trans (witnessPrimeList.count_eq p).symm
  change witness.primeFactors.sup (fun p => witness.factorization p) = 2
  rw [← Nat.toFinset_factors, ← heq, counts]
  decide

private theorem congruenceFromPowMod (n a : ℕ)
    (h : Nat.powMod 2 n n = Nat.powMod 2 a n) : Nat.ModEq n (2 ^ n) (2 ^ a) := by
  simpa only [Nat.powMod_def, Nat.ModEq] using h

theorem wishpool_solution : wishpool_target_prop := by
  have h : Nat.powMod 2 witness witness = Nat.powMod 2 2 witness := by decide +kernel
  have hh : Nat.ModEq witness (2 ^ witness) (2 ^ (witness.primeFactors.sup witness.factorization)) := by
    apply congruenceFromPowMod
    rw [witnessMaxExponent]
    exact h
  exact ⟨witness, Nat.odd_iff.mpr (by decide), by
    show 1 < witness.primeFactors.sup witness.factorization
    rw [witnessMaxExponent]
    decide, hh⟩
