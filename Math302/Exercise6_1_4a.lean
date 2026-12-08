/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Mathlib

/-! **Exercise 6.1 #4a** — the Laplace transform of `f t = t`.

We define the one-sided Laplace transform `𝓛{f}(s) = ∫₀^∞ exp (-s t) * f t dt` and show that
`𝓛{f}(s) = 1 / s ^ 2` for `f t = t` and `s > 0`.

This is the Gamma integral `∫₀^∞ t ^ (a - 1) * exp (-(r * t)) dt = (1 / r) ^ a * Γ a`
(`Real.integral_rpow_mul_exp_neg_mul_Ioi`) at `a = 2` and `r = s`, together with `Γ 2 = 1`.
For `s ≤ 0` the integral fails to converge, hence the hypothesis `0 < s`. -/

open MeasureTheory Set

/-- The (one-sided) Laplace transform of `f`, evaluated at `s`:
`𝓛{f}(s) = F(s) = ∫₀^∞ exp (-s t) * f t dt`. -/
noncomputable def laplaceTransform (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-(s * t)) * f t

/-- **Exercise 6.1 #4a** — the Laplace transform of `f t = t` is `1 / s ^ 2` for `s > 0`. -/
theorem exercise6_1_4a {s : ℝ} (hs : 0 < s) :
    laplaceTransform (fun t => t) s = 1 / s ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := s)
    (by norm_num) hs
  -- match the integrand with the one of the Gamma integral
  have hcongr : (∫ t in Ioi 0, Real.exp (-(s * t)) * t)
      = ∫ t in Ioi 0, t ^ ((2 : ℝ) - 1) * Real.exp (-(s * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    rw [show ((2 : ℝ) - 1) = 1 from by norm_num, Real.rpow_one]
    ring
  calc laplaceTransform (fun t => t) s
      = ∫ t in Ioi 0, Real.exp (-(s * t)) * t := by rw [laplaceTransform]
    _ = ∫ t in Ioi 0, t ^ ((2 : ℝ) - 1) * Real.exp (-(s * t)) := hcongr
    _ = (1 / s) ^ 2 * Real.Gamma 2 := h
    _ = 1 / s ^ 2 := by simp
