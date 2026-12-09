/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Math302.Exercise6_1_23a
import Math302.Exercise6_1_23b

/-! **Exercise 6.1 #23c** — `Γ(n + 1) = n!` for `n : ℕ`.

The textbook obtains this by induction on `n` from parts a and b: `Γ(1) = 1 = 0!` and
`Γ(n + 2) = (n + 1) Γ(n + 1) = (n + 1) n! = (n + 1)!`. Mathlib also has the result
directly as `Real.Gamma_nat_eq_factorial`. -/

open scoped Nat

/-- **Exercise 6.1 #23c** — for a positive integer `n`, `Γ(n + 1) = n!`. -/
theorem exercise6_1_23c (n : ℕ) : Real.Gamma ((n : ℝ) + 1) = n ! := by
  induction n with
  | zero =>
      rw [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one]
      exact exercise6_1_23b
  | succ n ih =>
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast, exercise6_1_23a hp, ih, Nat.factorial_succ]
      push_cast
      ring
