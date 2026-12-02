/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.ContactSplit

@[expose] public section
noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open ContactSplit

/-- A real symmetric two-by-two matrix together with one linear functional. -/
@[ext] structure Row where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  bx : ℝ
  byCoeff : ℝ

namespace Row

def support (R : Row) (z v : Point) : ℝ :=
  (R.xx*z.x + R.xy*z.y)*v.x + (R.xy*z.x + R.yy*z.y)*v.y +
    R.bx*z.x + R.byCoeff*z.y

def eval (R : Row) (z : Point) : ℝ := R.support z z

def constant (c : ℝ) : Row := ⟨c, 0, c, 0, 0⟩

def combine (a b : ℝ) (R S : Row) : Row :=
  ⟨a*R.xx + b*S.xx, a*R.xy + b*S.xy, a*R.yy + b*S.yy,
   a*R.bx + b*S.bx, a*R.byCoeff + b*S.byCoeff⟩

def axial (e : Point) (c : ℝ) : Row :=
  let k := 2/(1+c)^2
  ⟨1-k*c^2-k*e.x^2, -k*e.x*e.y, 1-k*c^2-k*e.y^2,
    2*k*c*e.x, 2*k*c*e.y⟩

@[simp] theorem support_constant (c : ℝ) (z v : Point) :
    (constant c).support z v = c * dot z v := by
  unfold constant support dot
  dsimp
  ring

@[simp] theorem eval_constant (c : ℝ) (z : Point) : (constant c).eval z = c := by
  rw [eval, support_constant]
  unfold dot
  linear_combination c * z.unit_sq

@[simp] theorem support_combine (a b : ℝ) (R S : Row) (z v : Point) :
    (combine a b R S).support z v = a*R.support z v+b*S.support z v := by
  unfold combine support
  dsimp
  ring

@[simp] theorem eval_combine (a b : ℝ) (R S : Row) (z : Point) :
    (combine a b R S).eval z = a*R.eval z+b*S.eval z := support_combine ..

@[simp] theorem eval_axial (e : Point) (c : ℝ) (z : Point) :
    (axial e c).eval z = ContactSplit.axial e c z := by
  unfold eval support axial ContactSplit.axial dot
  dsimp
  linear_combination (1-2/(1+c)^2*c^2) * z.unit_sq

/-- Four coordinate axes recover both diagonal and both linear coefficients.
A fifth rational point with nonzero coordinate product recovers the off-diagonal. -/
theorem eq_of_eval {R S : Row} (h : ∀ z : Point, R.eval z = S.eval z) : R = S := by
  have hxp := h ⟨1, 0, by norm_num⟩
  have hxm := h ⟨-1, 0, by norm_num⟩
  have hyp := h ⟨0, 1, by norm_num⟩
  have hym := h ⟨0, -1, by norm_num⟩
  have hxy := h ⟨3/5, 4/5, by norm_num⟩
  norm_num [eval, support] at hxp hxm hyp hym hxy
  apply Row.ext <;> linarith only [hxp, hxm, hyp, hym, hxy]

theorem support_const_bound (c : ℝ) (z v : Point) : |(constant c).support z v| ≤ |c| := by
  rw [support_constant, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (abs_le.mpr (dot_bounds z v)) (abs_nonneg c)

/-- A signed coefficient combination of two rows transfers a common absolute
bound whenever its coefficient absolute values sum to at most one. -/
theorem support_le_of_eval_combine {R S T : Row} {a b C : ℝ}
    (hC : 0 ≤ C) (hw : |a|+|b| ≤ 1)
    (h : ∀ z, R.eval z = a*S.eval z + b*T.eval z)
    (hS : ∀ z v, |S.support z v| ≤ C) (hT : ∀ z v, |T.support z v| ≤ C)
    (z v : Point) : |R.support z v| ≤ C := by
  have he : R = combine a b S T := eq_of_eval (fun z => (h z).trans (eval_combine ..).symm)
  rw [he, support_combine]
  calc
    _ ≤ |a*S.support z v| + |b*T.support z v| := abs_add_le ..
    _ = |a| * |S.support z v| + |b| * |T.support z v| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * C + |b| * C := add_le_add
      (mul_le_mul_of_nonneg_left (hS z v) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hT z v) (abs_nonneg _))
    _ = (|a|+|b|)*C := by ring
    _ ≤ 1*C := mul_le_mul_of_nonneg_right hw hC
    _ = C := one_mul C

end Row
end SecondNumericalIndexOfRealHilbertSupAndS
