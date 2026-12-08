/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Math302.Exercise6_1_4a

/-! **Exercise 6.1 #4c** — the Laplace transform of `f t = t ^ n`.

`𝓛{f}(s) = ∫₀^∞ exp (-s t) * t ^ n dt = n ! / s ^ (n + 1)` for `s > 0` and every `n : ℕ`.

This is the Gamma integral `∫₀^∞ t ^ (a - 1) * exp (-(r * t)) dt = (1 / r) ^ a * Γ a`
(`Real.integral_rpow_mul_exp_neg_mul_Ioi`) at `a = n + 1` and `r = s`, together with
`Γ (n + 1) = n !`. The case `n = 0` is `𝓛{1}(s) = 1 / s`. -/

open MeasureTheory Set Nat

theorem exercise6_1_4c (n : ℕ) {s : ℝ} (hs : 0 < s) :
    laplaceTransform (fun t => t ^ n) s = n ! / s ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := s)
    (by positivity) hs
  -- match the integrand with the one of the Gamma integral
  have hcongr : (∫ t in Ioi 0, Real.exp (-(s * t)) * t ^ n)
      = ∫ t in Ioi 0, t ^ (((n : ℝ) + 1) - 1) * Real.exp (-(s * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    rw [show ((n : ℝ) + 1) - 1 = (n : ℝ) from by ring, Real.rpow_natCast]
    ring
  -- the Gamma integral at `a = n + 1`, together with `Γ (n + 1) = n !`
  have hval : (1 / s) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) = n ! / s ^ (n + 1) := by
    rw [Real.Gamma_nat_eq_factorial]
    have hexp : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, one_div_pow]
    field_simp
  calc laplaceTransform (fun t => t ^ n) s
      = ∫ t in Ioi 0, Real.exp (-(s * t)) * t ^ n := by rw [laplaceTransform]
    _ = ∫ t in Ioi 0, t ^ (((n : ℝ) + 1) - 1) * Real.exp (-(s * t)) := hcongr
    _ = (1 / s) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := h
    _ = n ! / s ^ (n + 1) := hval
