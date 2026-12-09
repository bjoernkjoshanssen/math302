/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Mathlib

/-! **Exercise 6.1 #23a** — the functional equation `Γ(p + 1) = p Γ(p)` of the Gamma function.

The Gamma function is defined by the integral `Γ(p + 1) = ∫₀^∞ e⁻ˣ xᵖ dx`
(`Real.Gamma_eq_integral`: for `0 < s`, `Γ s = ∫ x in Ioi 0, exp (-x) * x ^ (s - 1)`).
The textbook derives `Γ(p + 1) = p Γ(p)` by integration by parts; in Mathlib this is
`Real.Gamma_add_one`, which holds for `p ≠ 0`, hence in particular for `0 < p`. -/

/-- **Exercise 6.1 #23a** — `Γ(p + 1) = p Γ(p)` for `p > 0`. -/
theorem exercise6_1_23a {p : ℝ} (hp : 0 < p) :
    Real.Gamma (p + 1) = p * Real.Gamma p :=
  Real.Gamma_add_one (ne_of_gt hp)
