/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Math302.Exercise6_1_23a

/-! **Exercise 6.1 #23d** — the rising factorial `p (p+1) ⋯ (p+n−1) = Γ(p+n) / Γ(p)`,
and the half-integer values `Γ(3/2) = √π / 2` and `Γ(11/2) = 945 √π / 32`.

Part d is proved by induction on `n` using part a and `Real.Gamma_pos_of_pos`.
The textbook then observes that since `Γ(1/2) = √π` (`Real.Gamma_one_half_eq`), `Γ(p)` is
determined for all `p > 0` by its values on a single unit interval; the two required values
follow by repeatedly applying part a. -/

open scoped BigOperators Real

/-- **Exercise 6.1 #23d** — `p (p+1) ⋯ (p+n−1) = Γ(p+n) / Γ(p)` for `p > 0`. -/
theorem exercise6_1_23d {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∏ i ∈ Finset.range n, (p + i) = Real.Gamma (p + n) / Real.Gamma p := by
  have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  rw [eq_div_iff hG]
  induction n with
  | zero => simp
  | succ n ih =>
      have hpn : (0 : ℝ) < p + n := by positivity
      rw [Finset.prod_range_succ, mul_assoc, mul_comm (p + n) (Real.Gamma p), ← mul_assoc, ih,
        show p + ((n + 1 : ℕ) : ℝ) = (p + n) + 1 from by push_cast; ring,
        exercise6_1_23a hpn, mul_comm]

/-- **Exercise 6.1 #23 (end)** — `Γ(3/2) = √π / 2`, from part a and `Γ(1/2) = √π`. -/
theorem exercise6_1_23_gamma_three_halves : Real.Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, exercise6_1_23a one_half_pos,
    Real.Gamma_one_half_eq]
  ring

/-- **Exercise 6.1 #23 (end)** — `Γ(11/2) = 945 √π / 32`, from part a and `Γ(1/2) = √π`. -/
theorem exercise6_1_23_gamma_eleven_halves : Real.Gamma (11 / 2) = 945 * √π / 32 := by
  have h9 : (0 : ℝ) < 9 / 2 := by norm_num
  have h7 : (0 : ℝ) < 7 / 2 := by norm_num
  have h5 : (0 : ℝ) < 5 / 2 := by norm_num
  have h3 : (0 : ℝ) < 3 / 2 := by norm_num
  rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, exercise6_1_23a h9,
    show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, exercise6_1_23a h7,
    show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, exercise6_1_23a h5,
    show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, exercise6_1_23a h3,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, exercise6_1_23a one_half_pos,
    Real.Gamma_one_half_eq]
  ring
