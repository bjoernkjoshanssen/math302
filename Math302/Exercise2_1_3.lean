/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Mathlib

/-! **Exercise 2.1.3** — a particular solution of the second-order linear ODE
`y'' + 5y = 10x + 5`.

Source: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*,
Section 2.1 (Second-order linear ODEs), Exercise 2.1.3:
<https://www.jirka.org/diffyqs/html/solinear_section.html>

The exercise asks to find (guess!) a solution of `y'' + 5y = 10x + 5`. Guessing a
linear polynomial `y(x) = 2x + 1` works: its first derivative is `y'(x) = 2` and its
second derivative is `y''(x) = 0`, so by substitution
`y''(x) + 5 y(x) = 0 + 5(2x + 1) = 10x + 5` for every real `x`. -/

/-- The candidate particular solution `y(x) = 2x + 1` of Exercise 2.1.3. -/
def exercise2_1_3_y : ℝ → ℝ := fun x => 2 * x + 1

/-- **First derivative of the candidate solution:** `y'(x) = 2` for all `x`. -/
theorem exercise2_1_3_deriv (x : ℝ) : deriv exercise2_1_3_y x = 2 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    have h := (hasDerivAt_id' x).const_mul 2
    rwa [mul_one] at h
  have h : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := h1.add_const 1
  exact h.deriv

/-- **Second derivative of the candidate solution:** `y''(x) = 0` for all `x`. -/
theorem exercise2_1_3_deriv2 (x : ℝ) : deriv (deriv exercise2_1_3_y) x = 0 := by
  have h : deriv exercise2_1_3_y = fun _ => (2 : ℝ) := funext exercise2_1_3_deriv
  rw [h]
  exact (hasDerivAt_const x 2).deriv

/-- **Exercise 2.1.3** — `y(x) = 2x + 1` is a solution of `y'' + 5y = 10x + 5`
on all of `ℝ`, verified by substituting the first and second derivatives. -/
theorem exercise2_1_3 (x : ℝ) :
    deriv (deriv exercise2_1_3_y) x + 5 * exercise2_1_3_y x = 10 * x + 5 := by
  rw [exercise2_1_3_deriv2 x]
  show (0 : ℝ) + 5 * (2 * x + 1) = 10 * x + 5
  ring
