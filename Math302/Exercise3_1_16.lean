/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Mathlib

open scoped Topology

/-! **Exercise 3.1.16** — the initial value problem
`y'' - y' - 2y = 0`, `y(0) = α`, `y'(0) = 2`, and the value of `α` for which
the solution approaches `0` as `t → ∞`.

Source: W. E. Boyce, R. C. DiPrima, and D. B. Meade, *Elementary Differential
Equations and Boundary Value Problems*, 11th edition, Wiley, 2017,
Section 3.1 (Homogeneous Differential Equations with Constant Coefficients),
Problem 16, p. 109.

The characteristic equation `r² - r - 2 = (r - 2)(r + 1) = 0` has the roots
`r = 2` and `r = -1`, so the general solution is `y(t) = c₁ e^{2t} + c₂ e^{-t}`.
The initial conditions give `c₁ + c₂ = α` and `2c₁ - c₂ = 2`, hence
`c₁ = (α + 2)/3` and `c₂ = (2α - 2)/3`. Since `e^{2t} → ∞` while `e^{-t} → 0`
as `t → ∞`, the solution approaches `0` exactly when the growing mode is
absent, that is `c₁ = 0`, which means `α = -2`; the resulting solution is
`y(t) = -2 e^{-t}`. -/

/-- The general solution `y(t) = c₁ e^{2t} + c₂ e^{-t}` of `y'' - y' - 2y = 0`. -/
noncomputable def exercise3_1_16_general (c₁ c₂ : ℝ) : ℝ → ℝ :=
  fun t => c₁ * Real.exp (2 * t) + c₂ * Real.exp (-t)

/-- The first constant of the initial value problem: `c₁ = (α + 2)/3`. -/
noncomputable def exercise3_1_16_c1 (α : ℝ) : ℝ := (α + 2) / 3

/-- The second constant of the initial value problem: `c₂ = (2α - 2)/3`. -/
noncomputable def exercise3_1_16_c2 (α : ℝ) : ℝ := (2 * α - 2) / 3

/-- The solution of the initial value problem `y'' - y' - 2y = 0`, `y(0) = α`,
`y'(0) = 2`, namely `y(t) = ((α + 2)/3) e^{2t} + ((2α - 2)/3) e^{-t}`. -/
noncomputable def exercise3_1_16_solution (α : ℝ) : ℝ → ℝ :=
  exercise3_1_16_general (exercise3_1_16_c1 α) (exercise3_1_16_c2 α)

/-- Derivative of `e^{2x}`: `HasDerivAt (fun x => e^{2x}) (2 e^{2t}) t`. -/
private lemma exercise3_1_16_exp2 (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * t)) t := by
  have h := ((hasDerivAt_id' t).const_mul 2).exp
  rw [mul_one, mul_comm (Real.exp (2 * t)) 2] at h
  exact h

/-- Derivative of `e^{-x}`: `HasDerivAt (fun x => e^{-x}) (-e^{-t}) t`. -/
private lemma exercise3_1_16_expneg (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_id' t).neg.exp

/-- **First derivative:** `y'(t) = 2c₁ e^{2t} - c₂ e^{-t}`. -/
theorem exercise3_1_16_deriv (c₁ c₂ t : ℝ) :
    deriv (exercise3_1_16_general c₁ c₂) t
      = 2 * c₁ * Real.exp (2 * t) - c₂ * Real.exp (-t) := by
  have h : HasDerivAt (fun x : ℝ => c₁ * Real.exp (2 * x) + c₂ * Real.exp (-x))
      (2 * c₁ * Real.exp (2 * t) - c₂ * Real.exp (-t)) t := by
    have h1 := (exercise3_1_16_exp2 t).const_mul c₁
    have h2 := (exercise3_1_16_expneg t).const_mul c₂
    have hs := h1.add h2
    have hd : c₁ * (2 * Real.exp (2 * t)) + c₂ * (-Real.exp (-t))
        = 2 * c₁ * Real.exp (2 * t) - c₂ * Real.exp (-t) := by ring
    rw [hd] at hs
    exact hs
  have heq : exercise3_1_16_general c₁ c₂
      = fun x : ℝ => c₁ * Real.exp (2 * x) + c₂ * Real.exp (-x) := rfl
  rw [heq]
  exact h.deriv

/-- **Second derivative:** `y''(t) = 4c₁ e^{2t} + c₂ e^{-t}`. -/
theorem exercise3_1_16_deriv2 (c₁ c₂ t : ℝ) :
    deriv (deriv (exercise3_1_16_general c₁ c₂)) t
      = 4 * c₁ * Real.exp (2 * t) + c₂ * Real.exp (-t) := by
  have h1 : deriv (exercise3_1_16_general c₁ c₂)
      = fun s : ℝ => 2 * c₁ * Real.exp (2 * s) - c₂ * Real.exp (-s) :=
    funext (exercise3_1_16_deriv c₁ c₂)
  rw [h1]
  have h : HasDerivAt (fun s : ℝ => 2 * c₁ * Real.exp (2 * s) - c₂ * Real.exp (-s))
      (4 * c₁ * Real.exp (2 * t) + c₂ * Real.exp (-t)) t := by
    have e1 := (exercise3_1_16_exp2 t).const_mul (2 * c₁)
    have e2 := (exercise3_1_16_expneg t).const_mul c₂
    have hs := e1.sub e2
    have hd : (2 * c₁) * (2 * Real.exp (2 * t)) - c₂ * (-Real.exp (-t))
        = 4 * c₁ * Real.exp (2 * t) + c₂ * Real.exp (-t) := by ring
    rw [hd] at hs
    exact hs
  exact h.deriv

/-- **Exercise 3.1.16, general solution:** for all constants `c₁ c₂` and all
`t ∈ ℝ`, the function `y(t) = c₁ e^{2t} + c₂ e^{-t}` satisfies
`y''(t) - y'(t) - 2y(t) = 0`. -/
theorem exercise3_1_16 (c₁ c₂ t : ℝ) :
    deriv (deriv (exercise3_1_16_general c₁ c₂)) t
      - deriv (exercise3_1_16_general c₁ c₂) t
      - 2 * exercise3_1_16_general c₁ c₂ t = 0 := by
  rw [exercise3_1_16_deriv2, exercise3_1_16_deriv]
  show 4 * c₁ * Real.exp (2 * t) + c₂ * Real.exp (-t)
      - (2 * c₁ * Real.exp (2 * t) - c₂ * Real.exp (-t))
      - 2 * (c₁ * Real.exp (2 * t) + c₂ * Real.exp (-t)) = 0
  ring

/-- **Initial condition `y(0) = α`.** -/
theorem exercise3_1_16_initial_value (α : ℝ) :
    exercise3_1_16_solution α 0 = α := by
  simp only [exercise3_1_16_solution, exercise3_1_16_general, exercise3_1_16_c1,
    exercise3_1_16_c2, mul_zero, neg_zero, Real.exp_zero, mul_one]
  field_simp
  ring

/-- **Initial condition `y'(0) = 2`.** -/
theorem exercise3_1_16_initial_deriv (α : ℝ) :
    deriv (exercise3_1_16_solution α) 0 = 2 := by
  show deriv (exercise3_1_16_general (exercise3_1_16_c1 α) (exercise3_1_16_c2 α)) 0 = 2
  rw [exercise3_1_16_deriv]
  simp only [exercise3_1_16_c1, exercise3_1_16_c2, mul_zero, neg_zero, Real.exp_zero, mul_one]
  field_simp
  ring

/-- **Exercise 3.1.16, initial value problem:** for every `α`, the function
`y(t) = ((α + 2)/3) e^{2t} + ((2α - 2)/3) e^{-t}` satisfies `y'' - y' - 2y = 0`
on all of `ℝ` with `y(0) = α` and `y'(0) = 2`. -/
theorem exercise3_1_16_ivp (α : ℝ) (t : ℝ) :
    deriv (deriv (exercise3_1_16_solution α)) t - deriv (exercise3_1_16_solution α) t
      - 2 * exercise3_1_16_solution α t = 0
      ∧ exercise3_1_16_solution α 0 = α
      ∧ deriv (exercise3_1_16_solution α) 0 = 2 := by
  refine ⟨?_, exercise3_1_16_initial_value α, exercise3_1_16_initial_deriv α⟩
  show deriv (deriv (exercise3_1_16_general (exercise3_1_16_c1 α) (exercise3_1_16_c2 α))) t
      - deriv (exercise3_1_16_general (exercise3_1_16_c1 α) (exercise3_1_16_c2 α)) t
      - 2 * exercise3_1_16_general (exercise3_1_16_c1 α) (exercise3_1_16_c2 α) t = 0
  exact exercise3_1_16 _ _ t

/-- `e^{-2t} → 0` as `t → ∞`. -/
private lemma exercise3_1_16_exp_neg_two_tendsto :
    Filter.Tendsto (fun t : ℝ => Real.exp (-(2 * t))) Filter.atTop (𝓝 0) := by
  have h : Filter.Tendsto (fun t : ℝ => (2 : ℝ) * t) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr Filter.tendsto_id
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h

/-- `e^{-3t} → 0` as `t → ∞`. -/
private lemma exercise3_1_16_exp_neg_three_tendsto :
    Filter.Tendsto (fun t : ℝ => Real.exp (-(3 * t))) Filter.atTop (𝓝 0) := by
  have h : Filter.Tendsto (fun t : ℝ => (3 : ℝ) * t) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr Filter.tendsto_id
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h

/-- Multiplying the general solution by `e^{-2t}` isolates the coefficient of
the growing mode: `(c₁ e^{2t} + c₂ e^{-t}) e^{-2t} = c₁ + c₂ e^{-3t}`. -/
private lemma exercise3_1_16_mul_exp_neg_two (c₁ c₂ t : ℝ) :
    (c₁ * Real.exp (2 * t) + c₂ * Real.exp (-t)) * Real.exp (-(2 * t))
      = c₁ + c₂ * Real.exp (-(3 * t)) := by
  have h1 : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by
    rw [← Real.exp_add, show (2 : ℝ) * t + -(2 * t) = 0 from by ring, Real.exp_zero]
  have h2 : Real.exp (-t) * Real.exp (-(2 * t)) = Real.exp (-(3 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination c₁ * h1 + c₂ * h2

/-- **Decay criterion:** the general solution tends to `0` as `t → ∞`
if and only if the coefficient `c₁` of the growing mode `e^{2t}` is zero. -/
theorem exercise3_1_16_tendsto_zero_iff (c₁ c₂ : ℝ) :
    Filter.Tendsto (exercise3_1_16_general c₁ c₂) Filter.atTop (𝓝 0) ↔ c₁ = 0 := by
  constructor
  · intro h
    have hy : Filter.Tendsto
        (fun t : ℝ => exercise3_1_16_general c₁ c₂ t * Real.exp (-(2 * t)))
        Filter.atTop (𝓝 (0 * 0)) :=
      h.mul exercise3_1_16_exp_neg_two_tendsto
    have hy' : Filter.Tendsto
        (fun t : ℝ => exercise3_1_16_general c₁ c₂ t * Real.exp (-(2 * t)))
        Filter.atTop (𝓝 0) := by
      simpa using hy
    have hfun : (fun t : ℝ => c₁ + c₂ * Real.exp (-(3 * t))) =ᶠ[Filter.atTop]
        (fun t : ℝ => exercise3_1_16_general c₁ c₂ t * Real.exp (-(2 * t))) :=
      Filter.Eventually.of_forall fun t => by
        show c₁ + c₂ * Real.exp (-(3 * t))
            = (c₁ * Real.exp (2 * t) + c₂ * Real.exp (-t)) * Real.exp (-(2 * t))
        exact (exercise3_1_16_mul_exp_neg_two c₁ c₂ t).symm
    have ht : Filter.Tendsto (fun t : ℝ => c₁ + c₂ * Real.exp (-(3 * t)))
        Filter.atTop (𝓝 c₁) := by
      simpa using tendsto_const_nhds.add
        (exercise3_1_16_exp_neg_three_tendsto.const_mul c₂)
    have hR : Filter.Tendsto
        (fun t : ℝ => exercise3_1_16_general c₁ c₂ t * Real.exp (-(2 * t)))
        Filter.atTop (𝓝 c₁) :=
      ht.congr' hfun
    exact (tendsto_nhds_unique hy' hR).symm
  · intro hc
    subst hc
    have h : Filter.Tendsto (fun t : ℝ => c₂ * Real.exp (-t)) Filter.atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c₂
    have heq : exercise3_1_16_general 0 c₂ = fun t : ℝ => c₂ * Real.exp (-t) := by
      funext t
      simp [exercise3_1_16_general]
    rw [heq]
    exact h

/-- **Exercise 3.1.16, decay condition:** the solution of the initial value
problem approaches `0` as `t → ∞` if and only if `α = -2`. -/
theorem exercise3_1_16_alpha_iff (α : ℝ) :
    Filter.Tendsto (exercise3_1_16_solution α) Filter.atTop (𝓝 0) ↔ α = -2 := by
  rw [show exercise3_1_16_solution α
      = exercise3_1_16_general (exercise3_1_16_c1 α) (exercise3_1_16_c2 α) from rfl,
    exercise3_1_16_tendsto_zero_iff,
    show exercise3_1_16_c1 α = (α + 2) / 3 from rfl]
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h' | h'
    · linarith
    · norm_num at h'
  · intro h
    subst h
    norm_num

/-- **Exercise 3.1.16, final answer:** for `α = -2` the solution of the
initial value problem is `y(t) = -2 e^{-t}`, and it approaches `0` as
`t → ∞`. -/
theorem exercise3_1_16_final :
    exercise3_1_16_solution (-2) = (fun t : ℝ => -2 * Real.exp (-t))
      ∧ Filter.Tendsto (exercise3_1_16_solution (-2)) Filter.atTop (𝓝 0) := by
  refine ⟨?_, (exercise3_1_16_alpha_iff (-2)).mpr rfl⟩
  funext t
  have hc1 : exercise3_1_16_c1 (-2) = 0 := by
    show ((-2 : ℝ) + 2) / 3 = 0
    norm_num
  have hc2 : exercise3_1_16_c2 (-2) = -2 := by
    show ((2 : ℝ) * -2 - 2) / 3 = -2
    norm_num
  show exercise3_1_16_c1 (-2) * Real.exp (2 * t) + exercise3_1_16_c2 (-2) * Real.exp (-t)
      = -2 * Real.exp (-t)
  rw [hc1, hc2]
  ring
