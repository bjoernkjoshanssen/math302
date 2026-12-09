/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Mathlib

/-! **Exercise 6.1 #23b** — `Γ(1) = 1`.

Directly from the defining integral: `Γ 1 = ∫₀^∞ e⁻ˣ dx = 1`
(`Real.Gamma_eq_integral` at `s = 1`); in Mathlib this is the simp lemma `Real.Gamma_one`. -/

/-- **Exercise 6.1 #23b** — `Γ(1) = 1`. -/
theorem exercise6_1_23b : Real.Gamma 1 = 1 :=
  Real.Gamma_one
