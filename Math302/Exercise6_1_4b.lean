/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Math302.Exercise6_1_4a

/-! **Exercise 6.1 #4b** — the Laplace transform of `f t = t ^ 2`.

`𝓛{f}(s) = ∫₀^∞ exp (-s t) * t ^ 2 dt = 2 / s ^ 3` for `s > 0`.

This is the Gamma integral `∫₀^∞ t ^ (a - 1) * exp (-(r * t)) dt = (1 / r) ^ a * Γ a`
(`Real.integral_rpow_mul_exp_neg_mul_Ioi`) at `a = 3` and `r = s`, together with `Γ 3 = 2`. -/

open MeasureTheory Set

theorem exercise6_1_4b {s : ℝ} (hs : 0 < s) :
    laplaceTransform (fun t => t ^ 2) s = 2 / s ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (3 : ℝ)) (r := s)
    (by norm_num) hs
  -- match the integrand with the one of the Gamma integral
  have hcongr : (∫ t in Ioi 0, Real.exp (-(s * t)) * t ^ 2)
      = ∫ t in Ioi 0, t ^ ((3 : ℝ) - 1) * Real.exp (-(s * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    rw [show ((3 : ℝ) - 1) = 2 from by norm_num, Real.rpow_two]
    ring
  -- the Gamma integral at `a = 3`, together with `Γ 3 = 2`
  have hval : (1 / s) ^ (3 : ℝ) * Real.Gamma 3 = 2 / s ^ 3 := by
    rw [show Real.Gamma 3 = 2 from by simp]
    norm_num
    rw [div_eq_mul_inv, mul_comm]
  calc laplaceTransform (fun t => t ^ 2) s
      = ∫ t in Ioi 0, Real.exp (-(s * t)) * t ^ 2 := by rw [laplaceTransform]
    _ = ∫ t in Ioi 0, t ^ ((3 : ℝ) - 1) * Real.exp (-(s * t)) := hcongr
    _ = (1 / s) ^ 3 * Real.Gamma 3 := h
    _ = 2 / s ^ 3 := hval
