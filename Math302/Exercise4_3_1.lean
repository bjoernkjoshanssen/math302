/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Mathlib

/-! **Exercise 4.3.1** — the general solution of the third-order linear ODE
`y''' - y'' - y' + y = 2 exp(-t) + 3`.

Source: W. E. Boyce, R. C. DiPrima, D. B. Meade, *Elementary Differential
Equations and Boundary Value Problems*, 12th edition, Wiley, Section 4.3
(The Method of Undetermined Coefficients), Problem 1.

The characteristic polynomial `r³ - r² - r + 1 = (r - 1)² (r + 1)` has roots
`1` (double) and `-1`, so the homogeneous solutions are `e^t`, `t e^t`, and
`e^{-t}`. The constant `3` is a particular solution for the constant forcing
term, and since `(D³ - D² - D + 1)[t e^{-t}] = 4 e^{-t}`, the particular
solution for `2 e^{-t}` is `(t/2) e^{-t}`. Hence the general solution is
`y(t) = (c₁ + c₂ t) e^t + (c₃ + t/2) e^{-t} + 3`,
which this file verifies by computing the first three derivatives and
substituting them into the equation.

(Note: a resonant term `(c₃ - t) e^{-t}` would give
`y''' - y'' - y' + y = 3 - 4 e^{-t}`, so the coefficient of the particular
solution `t e^{-t}` is `+1/2`, not `-1`.) -/

/-- The general solution `y(t) = (c₁ + c₂ t) e^t + (c₃ + t/2) e^{-t} + 3`
of Exercise 4.3.1. -/
private noncomputable def exercise4_3_1_general (c₁ c₂ c₃ : ℝ) : ℝ → ℝ :=
  fun t => (c₁ + c₂ * t) * Real.exp t + (c₃ + t / 2) * Real.exp (-t) + 3

/-- The derivative of `exp(-x)` is `-exp(-x)`. -/
private lemma exercise4_3_1_hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
  have h : HasDerivAt (Real.exp ∘ Neg.neg) (Real.exp (-t) * -1) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  simpa [Function.comp_def, mul_neg, mul_one] using h

/-- Product rule for `(a + b x) e^x`: its derivative is
`(b + (a + b t)) e^t`. -/
private lemma exercise4_3_1_lin_exp (a b t : ℝ) :
    HasDerivAt (fun x : ℝ => (a + b * x) * Real.exp x)
      ((b + (a + b * t)) * Real.exp t) t := by
  have hlin : HasDerivAt (fun x : ℝ => a + b * x) b t :=
    (hasDerivAt_const_mul (x := t) b).const_add a
  have h := hlin.mul (Real.hasDerivAt_exp t)
  have hd : b * Real.exp t + (a + b * t) * Real.exp t
      = (b + (a + b * t)) * Real.exp t := by ring
  rw [hd] at h
  exact h

/-- Product rule for `(a + b x) e^{-x}`: its derivative is
`(b - (a + b t)) e^{-t}`. -/
private lemma exercise4_3_1_lin_exp_neg (a b t : ℝ) :
    HasDerivAt (fun x : ℝ => (a + b * x) * Real.exp (-x))
      ((b - (a + b * t)) * Real.exp (-t)) t := by
  have hlin : HasDerivAt (fun x : ℝ => a + b * x) b t :=
    (hasDerivAt_const_mul (x := t) b).const_add a
  have h := hlin.mul (exercise4_3_1_hasDerivAt_exp_neg t)
  have hd : b * Real.exp (-t) + (a + b * t) * (-Real.exp (-t))
      = (b - (a + b * t)) * Real.exp (-t) := by ring
  rw [hd] at h
  exact h

/-- The general solution rewritten with `1/2 * x` instead of `x / 2`. -/
private lemma exercise4_3_1_eq (c₁ c₂ c₃ : ℝ) :
    exercise4_3_1_general c₁ c₂ c₃ =
      fun x : ℝ =>
        (c₁ + c₂ * x) * Real.exp x + (c₃ + (1 / 2 : ℝ) * x) * Real.exp (-x) + 3 :=
  funext fun x => by
    show (c₁ + c₂ * x) * Real.exp x + (c₃ + x / 2) * Real.exp (-x) + 3
      = (c₁ + c₂ * x) * Real.exp x + (c₃ + (1 / 2 : ℝ) * x) * Real.exp (-x) + 3
    ring

/-- **First derivative** of the general solution. -/
private lemma exercise4_3_1_hasDerivAt1 (c₁ c₂ c₃ t : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        (c₁ + c₂ * x) * Real.exp x + (c₃ + (1 / 2 : ℝ) * x) * Real.exp (-x) + 3)
      ((c₁ + c₂ + c₂ * t) * Real.exp t + (1 / 2 - c₃ - t / 2) * Real.exp (-t)) t := by
  have h1 := exercise4_3_1_lin_exp c₁ c₂ t
  have h2 := exercise4_3_1_lin_exp_neg c₃ (1 / 2) t
  have h := (h1.add h2).add_const 3
  have hd : (c₂ + (c₁ + c₂ * t)) * Real.exp t
        + ((1 / 2 : ℝ) - (c₃ + (1 / 2) * t)) * Real.exp (-t)
      = (c₁ + c₂ + c₂ * t) * Real.exp t + (1 / 2 - c₃ - t / 2) * Real.exp (-t) := by
    ring
  rw [hd] at h
  exact h

/-- **Second derivative** of the general solution. -/
private lemma exercise4_3_1_hasDerivAt2 (c₁ c₂ c₃ t : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        (c₁ + c₂ + c₂ * x) * Real.exp x + (1 / 2 - c₃ - x / 2) * Real.exp (-x))
      ((c₁ + 2 * c₂ + c₂ * t) * Real.exp t + (c₃ - 1 + t / 2) * Real.exp (-t)) t := by
  have h1 := exercise4_3_1_lin_exp (c₁ + c₂) c₂ t
  have h2 := exercise4_3_1_lin_exp_neg (1 / 2 - c₃) (-(1 / 2)) t
  have hf : (fun x : ℝ => ((1 / 2 : ℝ) - c₃ + (-(1 / 2)) * x) * Real.exp (-x))
      = (fun x : ℝ => (1 / 2 - c₃ - x / 2) * Real.exp (-x)) :=
    funext fun x => by ring
  rw [hf] at h2
  have h := h1.add h2
  have hd : (c₂ + (c₁ + c₂ + c₂ * t)) * Real.exp t
        + ((-(1 / 2 : ℝ)) - (1 / 2 - c₃ + (-(1 / 2)) * t)) * Real.exp (-t)
      = (c₁ + 2 * c₂ + c₂ * t) * Real.exp t + (c₃ - 1 + t / 2) * Real.exp (-t) := by
    ring
  rw [hd] at h
  exact h

/-- **Third derivative** of the general solution. -/
private lemma exercise4_3_1_hasDerivAt3 (c₁ c₂ c₃ t : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        (c₁ + 2 * c₂ + c₂ * x) * Real.exp x + (c₃ - 1 + x / 2) * Real.exp (-x))
      ((c₁ + 3 * c₂ + c₂ * t) * Real.exp t + (3 / 2 - c₃ - t / 2) * Real.exp (-t)) t := by
  have h1 := exercise4_3_1_lin_exp (c₁ + 2 * c₂) c₂ t
  have h2 := exercise4_3_1_lin_exp_neg (c₃ - 1) (1 / 2) t
  have hf : (fun x : ℝ => (c₃ - 1 + (1 / 2 : ℝ) * x) * Real.exp (-x))
      = (fun x : ℝ => (c₃ - 1 + x / 2) * Real.exp (-x)) :=
    funext fun x => by ring
  rw [hf] at h2
  have h := h1.add h2
  have hd : (c₂ + (c₁ + 2 * c₂ + c₂ * t)) * Real.exp t
        + ((1 / 2 : ℝ) - (c₃ - 1 + (1 / 2) * t)) * Real.exp (-t)
      = (c₁ + 3 * c₂ + c₂ * t) * Real.exp t + (3 / 2 - c₃ - t / 2) * Real.exp (-t) := by
    ring
  rw [hd] at h
  exact h

/-- **First derivative:** `y'(t) = (c₁ + c₂ + c₂ t) e^t + (1/2 - c₃ - t/2) e^{-t}`. -/
theorem exercise4_3_1_deriv (c₁ c₂ c₃ t : ℝ) :
    deriv (exercise4_3_1_general c₁ c₂ c₃) t =
      (c₁ + c₂ + c₂ * t) * Real.exp t + (1 / 2 - c₃ - t / 2) * Real.exp (-t) := by
  rw [exercise4_3_1_eq,
    show deriv (fun x : ℝ =>
        (c₁ + c₂ * x) * Real.exp x + (c₃ + (1 / 2 : ℝ) * x) * Real.exp (-x) + 3)
      = fun s : ℝ =>
        (c₁ + c₂ + c₂ * s) * Real.exp s + (1 / 2 - c₃ - s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt1 c₁ c₂ c₃ s).deriv]

/-- **Second derivative:** `y''(t) = (c₁ + 2 c₂ + c₂ t) e^t + (c₃ - 1 + t/2) e^{-t}`. -/
theorem exercise4_3_1_deriv2 (c₁ c₂ c₃ t : ℝ) :
    deriv (deriv (exercise4_3_1_general c₁ c₂ c₃)) t =
      (c₁ + 2 * c₂ + c₂ * t) * Real.exp t + (c₃ - 1 + t / 2) * Real.exp (-t) := by
  rw [exercise4_3_1_eq,
    show deriv (fun x : ℝ =>
        (c₁ + c₂ * x) * Real.exp x + (c₃ + (1 / 2 : ℝ) * x) * Real.exp (-x) + 3)
      = fun s : ℝ =>
        (c₁ + c₂ + c₂ * s) * Real.exp s + (1 / 2 - c₃ - s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt1 c₁ c₂ c₃ s).deriv,
    show deriv (fun s : ℝ =>
        (c₁ + c₂ + c₂ * s) * Real.exp s + (1 / 2 - c₃ - s / 2) * Real.exp (-s))
      = fun s : ℝ =>
        (c₁ + 2 * c₂ + c₂ * s) * Real.exp s + (c₃ - 1 + s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt2 c₁ c₂ c₃ s).deriv]

/-- **Third derivative:** `y'''(t) = (c₁ + 3 c₂ + c₂ t) e^t + (3/2 - c₃ - t/2) e^{-t}`. -/
theorem exercise4_3_1_deriv3 (c₁ c₂ c₃ t : ℝ) :
    deriv (deriv (deriv (exercise4_3_1_general c₁ c₂ c₃))) t =
      (c₁ + 3 * c₂ + c₂ * t) * Real.exp t + (3 / 2 - c₃ - t / 2) * Real.exp (-t) := by
  rw [exercise4_3_1_eq,
    show deriv (fun x : ℝ =>
        (c₁ + c₂ * x) * Real.exp x + (c₃ + (1 / 2 : ℝ) * x) * Real.exp (-x) + 3)
      = fun s : ℝ =>
        (c₁ + c₂ + c₂ * s) * Real.exp s + (1 / 2 - c₃ - s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt1 c₁ c₂ c₃ s).deriv,
    show deriv (fun s : ℝ =>
        (c₁ + c₂ + c₂ * s) * Real.exp s + (1 / 2 - c₃ - s / 2) * Real.exp (-s))
      = fun s : ℝ =>
        (c₁ + 2 * c₂ + c₂ * s) * Real.exp s + (c₃ - 1 + s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt2 c₁ c₂ c₃ s).deriv,
    show deriv (fun s : ℝ =>
        (c₁ + 2 * c₂ + c₂ * s) * Real.exp s + (c₃ - 1 + s / 2) * Real.exp (-s))
      = fun s : ℝ =>
        (c₁ + 3 * c₂ + c₂ * s) * Real.exp s + (3 / 2 - c₃ - s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt3 c₁ c₂ c₃ s).deriv]

/-- **Exercise 4.3.1** — the general solution of `y''' - y'' - y' + y = 2 e^{-t} + 3`.
For all real constants `c₁ c₂ c₃` and all real `t`, the function
`y(t) = (c₁ + c₂ t) e^t + (c₃ + t/2) e^{-t} + 3` satisfies
`y'''(t) - y''(t) - y'(t) + y(t) = 2 e^{-t} + 3`,
verified by substituting the first three derivatives computed above. -/
theorem exercise4_3_1 (c₁ c₂ c₃ t : ℝ) :
    deriv (deriv (deriv (exercise4_3_1_general c₁ c₂ c₃))) t
      - deriv (deriv (exercise4_3_1_general c₁ c₂ c₃)) t
      - deriv (exercise4_3_1_general c₁ c₂ c₃) t
      + exercise4_3_1_general c₁ c₂ c₃ t
      = 2 * Real.exp (-t) + 3 := by
  rw [exercise4_3_1_eq,
    show deriv (fun x : ℝ =>
        (c₁ + c₂ * x) * Real.exp x + (c₃ + (1 / 2 : ℝ) * x) * Real.exp (-x) + 3)
      = fun s : ℝ =>
        (c₁ + c₂ + c₂ * s) * Real.exp s + (1 / 2 - c₃ - s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt1 c₁ c₂ c₃ s).deriv,
    show deriv (fun s : ℝ =>
        (c₁ + c₂ + c₂ * s) * Real.exp s + (1 / 2 - c₃ - s / 2) * Real.exp (-s))
      = fun s : ℝ =>
        (c₁ + 2 * c₂ + c₂ * s) * Real.exp s + (c₃ - 1 + s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt2 c₁ c₂ c₃ s).deriv,
    show deriv (fun s : ℝ =>
        (c₁ + 2 * c₂ + c₂ * s) * Real.exp s + (c₃ - 1 + s / 2) * Real.exp (-s))
      = fun s : ℝ =>
        (c₁ + 3 * c₂ + c₂ * s) * Real.exp s + (3 / 2 - c₃ - s / 2) * Real.exp (-s)
      from funext fun s => (exercise4_3_1_hasDerivAt3 c₁ c₂ c₃ s).deriv]
  show (c₁ + 3 * c₂ + c₂ * t) * Real.exp t + (3 / 2 - c₃ - t / 2) * Real.exp (-t)
      - ((c₁ + 2 * c₂ + c₂ * t) * Real.exp t + (c₃ - 1 + t / 2) * Real.exp (-t))
      - ((c₁ + c₂ + c₂ * t) * Real.exp t + (1 / 2 - c₃ - t / 2) * Real.exp (-t))
      + ((c₁ + c₂ * t) * Real.exp t + (c₃ + (1 / 2 : ℝ) * t) * Real.exp (-t) + 3)
      = 2 * Real.exp (-t) + 3
  ring
