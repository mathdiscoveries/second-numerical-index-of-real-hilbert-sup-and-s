/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.ContactFactor
public import SecondNumericalIndexOfRealHilbertSupAndS.ContactSplit

@[expose] public section

namespace SecondNumericalIndexOfRealHilbertSupAndS.ContactSplit

/-- A quadratic on the unit circle uses five coefficients after eliminating y². -/
def quad (a b c d e x y : ℝ) : ℝ := a + b*x + c*y + d*x^2 + e*x*y

/-- Rotate any zero of a nonnegative circle quadratic to the positive x-axis.
The quotient by the contact factor is affine and nonnegative on the circle. -/
theorem rotated_contact_factor_raw (a b c d e u v : ℝ) (hu : u^2+v^2=1)
    (hpos : ∀ x y : ℝ, x^2+y^2=1 → 0 ≤ quad a b c d e x y)
    (hzero : quad a b c d e u v = 0) :
    ∃ A B C : ℝ, (∀ x y : ℝ, x^2+y^2=1 → 0 ≤ A+B*x+C*y) ∧
      ∀ x y : ℝ, x^2+y^2=1 →
        quad a b c d e x y = (1-(u*x+v*y))*(A+B*x+C*y) := by
  let m := d*v^2-e*u*v
  let A := a+m
  let B := b*u+c*v
  let C := -b*v+c*u
  let D := d*u^2+e*u*v-m
  let E := -2*d*u*v+e*(u^2-v^2)
  have hrot (X Y : ℝ) (h : X^2+Y^2=1) :
      quad a b c d e (u*X-v*Y) (v*X+u*Y) = quad A B C D E X Y := by
    dsimp [quad, A, B, C, D, E, m]
    linear_combination (d*v^2-e*u*v) * h
  have hpos' (X Y : ℝ) (h : X^2+Y^2=1) :
      0 ≤ A+B*X+C*Y+D*X^2+E*X*Y := by
    change 0 ≤ quad A B C D E X Y
    rw [← hrot X Y h]
    apply hpos
    linear_combination (X^2+Y^2)*hu + h
  have hzero' : A+B+D=0 := by
    dsimp [A, B, D, m]
    unfold quad at hzero
    linear_combination hzero
  obtain ⟨_, hf, hp⟩ := contact_factor A B C D E hpos' hzero'
  have hunit (x y : ℝ) (h : x^2+y^2=1) : (u*x+v*y)^2 + (u*y-v*x)^2 = 1 := by
    linear_combination (x^2+y^2)*hu+h
  have haff (x y : ℝ) :
      A + (-D*u-C*v)*x + (-D*v+C*u)*y = A-D*(u*x+v*y)+C*(u*y-v*x) := by ring
  refine ⟨A, -D*u-C*v, -D*v+C*u, ?_, ?_⟩
  · intro x y h
    rw [haff]
    exact hp _ _ (hunit x y h)
  · intro x y h
    have hx : u*(u*x+v*y)-v*(u*y-v*x)=x := by linear_combination x*hu
    have hy : v*(u*x+v*y)+u*(u*y-v*x)=y := by linear_combination y*hu
    have hback := hrot _ _ (hunit x y h)
    rw [hx, hy] at hback
    rw [hback, haff]
    exact hf _ _

theorem rotated_contact_factor (a b c d e : ℝ) (u : Point)
    (hpos : ∀ z : Point, 0 ≤ quad a b c d e z.x z.y)
    (hzero : quad a b c d e u.x u.y = 0) :
    ∃ A B C : ℝ, (∀ z : Point, 0 ≤ A+B*z.x+C*z.y) ∧
      ∀ z : Point, quad a b c d e z.x z.y = edge u z*(A+B*z.x+C*z.y) := by
  obtain ⟨A,B,C,hp,hf⟩ := rotated_contact_factor_raw a b c d e u.x u.y u.unit_sq
    (fun x y h => hpos ⟨x,y,h⟩) hzero
  exact ⟨A,B,C, fun z => hp _ _ z.unit_sq, fun z => hf _ _ z.unit_sq⟩

end SecondNumericalIndexOfRealHilbertSupAndS.ContactSplit
