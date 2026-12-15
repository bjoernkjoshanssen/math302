/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Mathlib

/-! **Exercise 3.5.6** — general solution of the second-order linear ODE
`y'' + 2y' + y = 2 exp(-t)`.

A function `y : ℝ → ℝ` satisfies the ODE on all of `ℝ` if and only if
`y(t) = (C₁ + C₂ t + t²) exp(-t)` for some constants `C₁ C₂ : ℝ`.

The homogeneous equation has characteristic root `-1` with multiplicity two,
so its solutions are `(C₁ + C₂ t) exp(-t)`. The forcing term `2 exp(-t)` is
resonant, and `t² exp(-t)` is a particular solution: setting `u(t) = y(t) exp(t)`
turns the ODE into `u'' = 2`, so `u(t) = C₁ + C₂ t + t²`. -/

/-- The candidate general solution `y(t) = (C₁ + C₂ t + t²) exp(-t)`. -/
private noncomputable def exercise3_5_6_general (C₁ C₂ : ℝ) : ℝ → ℝ :=
  fun t => (C₁ + C₂ * t + t ^ 2) * Real.exp (-t)

/-- The derivative of `exp(-t)` is `-exp(-t)`. -/
private lemma exercise3_5_6_hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  have h : HasDerivAt (Real.exp ∘ Neg.neg) (Real.exp (-t) * -1) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  simpa [Function.comp_def, mul_neg, mul_one] using h

/-- The derivative of an affine function `b + a t`. -/
private lemma exercise3_5_6_lin (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => b + a * s) a t :=
  (hasDerivAt_const_mul (x := t) a).const_add b

/-- The derivative of `C₁ + C₂ t + t²`. -/
private lemma exercise3_5_6_hasDerivAt_quad (C₁ C₂ t : ℝ) :
    HasDerivAt (fun s : ℝ => C₁ + C₂ * s + s ^ 2) (C₂ + 2 * t) t := by
  have hquad : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  exact (exercise3_5_6_lin C₂ C₁ t).add hquad

/-- The first derivative of `(C₁ + C₂ t + t²) exp(-t)`. -/
private lemma exercise3_5_6_general_hasDerivAt (C₁ C₂ t : ℝ) :
    HasDerivAt (exercise3_5_6_general C₁ C₂)
      ((-t ^ 2 + (2 - C₂) * t + (C₂ - C₁)) * Real.exp (-t)) t := by
  have hp := exercise3_5_6_hasDerivAt_quad C₁ C₂ t
  have h := hp.mul (exercise3_5_6_hasDerivAt_exp_neg t)
  change HasDerivAt (fun s : ℝ => (C₁ + C₂ * s + s ^ 2) * Real.exp (-s))
    ((C₂ + 2 * t) * Real.exp (-t) +
      (C₁ + C₂ * t + t ^ 2) * (-Real.exp (-t))) t at h
  have hd : (C₂ + 2 * t) * Real.exp (-t) +
      (C₁ + C₂ * t + t ^ 2) * (-Real.exp (-t)) =
      (-t ^ 2 + (2 - C₂) * t + (C₂ - C₁)) * Real.exp (-t) := by ring
  rw [hd] at h
  exact h

/-- The second derivative of `(C₁ + C₂ t + t²) exp(-t)`. -/
private lemma exercise3_5_6_general_hasDerivAt2 (C₁ C₂ t : ℝ) :
    HasDerivAt
      (fun s : ℝ => (-s ^ 2 + (2 - C₂) * s + (C₂ - C₁)) * Real.exp (-s))
      ((t ^ 2 + (C₂ - 4) * t + (C₁ - 2 * C₂ + 2)) * Real.exp (-t)) t := by
  have hquad : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hquadneg : HasDerivAt (fun s : ℝ => -s ^ 2) (-(2 * t)) t := hquad.neg
  have hlin0 : HasDerivAt (fun s : ℝ => (2 - C₂) * s) (2 - C₂) t :=
    hasDerivAt_const_mul (x := t) (2 - C₂)
  have hq0 := hquadneg.add hlin0
  have hq := hq0.add_const (C₂ - C₁)
  change HasDerivAt (fun s : ℝ => -s ^ 2 + (2 - C₂) * s + (C₂ - C₁))
    (-(2 * t) + (2 - C₂)) t at hq
  have hd1 : -(2 * t) + (2 - C₂) = -2 * t + (2 - C₂) := by ring
  rw [hd1] at hq
  have h := hq.mul (exercise3_5_6_hasDerivAt_exp_neg t)
  change HasDerivAt
    (fun s : ℝ => (-s ^ 2 + (2 - C₂) * s + (C₂ - C₁)) * Real.exp (-s))
    ((-2 * t + (2 - C₂)) * Real.exp (-t) +
      (-t ^ 2 + (2 - C₂) * t + (C₂ - C₁)) * (-Real.exp (-t))) t at h
  have hd2 : (-2 * t + (2 - C₂)) * Real.exp (-t) +
      (-t ^ 2 + (2 - C₂) * t + (C₂ - C₁)) * (-Real.exp (-t)) =
      (t ^ 2 + (C₂ - 4) * t + (C₁ - 2 * C₂ + 2)) * Real.exp (-t) := by ring
  rw [hd2] at h
  exact h

/-- **Exercise 3.5.6** — the general solution of `y'' + 2y' + y = 2 exp(-t)`.
A twice differentiable function `y : ℝ → ℝ` solves the equation on all of `ℝ`
if and only if `y(t) = (C₁ + C₂ t + t²) exp(-t)` for some `C₁ C₂ : ℝ`. -/
theorem exercise3_5_6 (y : ℝ → ℝ) :
    (Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
      ∀ t : ℝ, deriv (deriv y) t + 2 * deriv y t + y t = 2 * Real.exp (-t)) ↔
      ∃ C₁ C₂ : ℝ, ∀ t : ℝ, y t = (C₁ + C₂ * t + t ^ 2) * Real.exp (-t) := by
  constructor
  · rintro ⟨hy, hy', hODE⟩
    let u : ℝ → ℝ := fun s => y s * Real.exp s
    have hu_hasDeriv : ∀ s : ℝ, HasDerivAt u ((deriv y s + y s) * Real.exp s) s := by
      intro s
      have h := (hy s).hasDerivAt.mul (Real.hasDerivAt_exp s)
      change HasDerivAt (fun r : ℝ => y r * Real.exp r)
        (deriv y s * Real.exp s + y s * Real.exp s) s at h
      have hd : deriv y s * Real.exp s + y s * Real.exp s =
          (deriv y s + y s) * Real.exp s := by ring
      rw [hd] at h
      exact h
    have hu_deriv : ∀ s : ℝ, deriv u s = (deriv y s + y s) * Real.exp s :=
      fun s => (hu_hasDeriv s).deriv
    have hu_deriv_fun : deriv u = fun s => (deriv y s + y s) * Real.exp s :=
      funext hu_deriv
    have hu'_hasDeriv : ∀ s : ℝ, HasDerivAt (deriv u) 2 s := by
      intro s
      rw [hu_deriv_fun]
      have h1 : HasDerivAt (fun r : ℝ => deriv y r * Real.exp r)
          (deriv (deriv y) s * Real.exp s + deriv y s * Real.exp s) s :=
        (hy' s).hasDerivAt.mul (Real.hasDerivAt_exp s)
      have h2 : HasDerivAt (fun r : ℝ => y r * Real.exp r)
          (deriv y s * Real.exp s + y s * Real.exp s) s :=
        (hy s).hasDerivAt.mul (Real.hasDerivAt_exp s)
      have hsum := h1.add h2
      change HasDerivAt (fun r : ℝ => deriv y r * Real.exp r + y r * Real.exp r)
        ((deriv (deriv y) s * Real.exp s + deriv y s * Real.exp s) +
          (deriv y s * Real.exp s + y s * Real.exp s)) s at hsum
      have hfun : (fun r : ℝ => (deriv y r + y r) * Real.exp r) =
          (fun r : ℝ => deriv y r * Real.exp r + y r * Real.exp r) := by
        funext r
        ring
      rw [hfun]
      have hder : (deriv (deriv y) s * Real.exp s + deriv y s * Real.exp s) +
          (deriv y s * Real.exp s + y s * Real.exp s) = 2 := by
        calc
          (deriv (deriv y) s * Real.exp s + deriv y s * Real.exp s) +
              (deriv y s * Real.exp s + y s * Real.exp s)
              = (deriv (deriv y) s + 2 * deriv y s + y s) * Real.exp s := by ring
          _ = (2 * Real.exp (-s)) * Real.exp s := by rw [hODE s]
          _ = 2 := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hder] at hsum
      exact hsum
    have hu'_diff : Differentiable ℝ (deriv u) :=
      fun s => (hu'_hasDeriv s).differentiableAt
    have hu_second : ∀ s : ℝ, deriv (deriv u) s = 2 :=
      fun s => (hu'_hasDeriv s).deriv
    let v : ℝ → ℝ := fun s => u s - s ^ 2
    have hsq : ∀ s : ℝ, HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
      intro s
      simpa using hasDerivAt_pow 2 s
    have hv_hasDeriv : ∀ s : ℝ, HasDerivAt v (deriv u s - 2 * s) s := by
      intro s
      have h := (hu_hasDeriv s).sub (hsq s)
      change HasDerivAt (fun r : ℝ => u r - r ^ 2)
        ((deriv y s + y s) * Real.exp s - 2 * s) s at h
      have hd : (deriv y s + y s) * Real.exp s - 2 * s =
          deriv u s - 2 * s := by rw [hu_deriv s]
      rw [hd] at h
      exact h
    have hv_diff : Differentiable ℝ v := fun s => (hv_hasDeriv s).differentiableAt
    have hv_deriv_fun : deriv v = fun s => deriv u s - 2 * s :=
      funext fun s => (hv_hasDeriv s).deriv
    have hv'_diff : Differentiable ℝ (deriv v) := by
      rw [hv_deriv_fun]
      intro s
      have hlin : HasDerivAt (fun r : ℝ => 2 * r) 2 s :=
        hasDerivAt_const_mul (x := s) 2
      have h := (hu'_hasDeriv s).sub hlin
      change HasDerivAt (fun r : ℝ => deriv u r - 2 * r) (2 - 2) s at h
      exact h.differentiableAt
    have hv_second_zero : ∀ s : ℝ, deriv (deriv v) s = 0 := by
      intro s
      rw [hv_deriv_fun]
      have hlin : HasDerivAt (fun r : ℝ => 2 * r) 2 s :=
        hasDerivAt_const_mul (x := s) 2
      have h := (hu'_hasDeriv s).sub hlin
      change HasDerivAt (fun r : ℝ => deriv u r - 2 * r) (2 - 2) s at h
      rw [h.deriv]
      norm_num
    let w : ℝ → ℝ := fun s => v s - v 0 - deriv v 0 * s
    have hw_hasDeriv : ∀ s : ℝ, HasDerivAt w 0 s := by
      intro s
      have hlin : HasDerivAt (fun r : ℝ => deriv v 0 * r) (deriv v 0) s :=
        hasDerivAt_const_mul (x := s) (deriv v 0)
      have h := ((hv_diff s).hasDerivAt.sub_const (v 0)).sub hlin
      change HasDerivAt (fun r : ℝ => v r - v 0 - deriv v 0 * r)
        (deriv v s - deriv v 0) s at h
      have hconst := is_const_of_deriv_eq_zero hv'_diff hv_second_zero s 0
      have hd : deriv v s - deriv v 0 = 0 := by linarith
      rw [hd] at h
      change HasDerivAt w 0 s at h
      exact h
    have hw_diff : Differentiable ℝ w := fun s => (hw_hasDeriv s).differentiableAt
    have hw_deriv_zero : ∀ s : ℝ, deriv w s = 0 :=
      fun s => (hw_hasDeriv s).deriv
    refine ⟨v 0, deriv v 0, fun t => ?_⟩
    have hw_const : w t = w 0 :=
      is_const_of_deriv_eq_zero hw_diff hw_deriv_zero t 0
    have hv_t : v t = v 0 + deriv v 0 * t := by
      dsimp [w] at hw_const
      linarith
    have hu_t : u t = v 0 + deriv v 0 * t + t ^ 2 := by
      dsimp [v] at hv_t
      linarith
    have h_exp : y t = u t * Real.exp (-t) := by
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp [u]
      calc
        y t = y t * (Real.exp t * Real.exp (-t)) := by rw [hexp, mul_one]
        _ = y t * Real.exp t * Real.exp (-t) := by ring
    rw [h_exp, hu_t]
  · rintro ⟨C₁, C₂, hC⟩
    have hy_eq : y = exercise3_5_6_general C₁ C₂ := funext hC
    have hy_deriv : ∀ t : ℝ, deriv y t =
        (-t ^ 2 + (2 - C₂) * t + (C₂ - C₁)) * Real.exp (-t) := by
      intro t
      rw [hy_eq]
      exact (exercise3_5_6_general_hasDerivAt C₁ C₂ t).deriv
    have hderiv_fun : deriv y =
        fun s : ℝ => (-s ^ 2 + (2 - C₂) * s + (C₂ - C₁)) * Real.exp (-s) :=
      funext hy_deriv
    have hy_deriv2 : ∀ t : ℝ, deriv (deriv y) t =
        (t ^ 2 + (C₂ - 4) * t + (C₁ - 2 * C₂ + 2)) * Real.exp (-t) := by
      intro t
      rw [hderiv_fun]
      exact (exercise3_5_6_general_hasDerivAt2 C₁ C₂ t).deriv
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rw [hy_eq]
      exact (exercise3_5_6_general_hasDerivAt C₁ C₂ t).differentiableAt
    · rw [hderiv_fun]
      intro t
      exact (exercise3_5_6_general_hasDerivAt2 C₁ C₂ t).differentiableAt
    · intro t
      rw [hy_deriv2 t, hy_deriv t, hC t]
      ring
