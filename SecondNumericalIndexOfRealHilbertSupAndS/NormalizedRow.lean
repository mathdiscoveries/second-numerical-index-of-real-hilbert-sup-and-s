/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.AxialRow
public import SecondNumericalIndexOfRealHilbertSupAndS.RotateContact

@[expose] public section

namespace SecondNumericalIndexOfRealHilbertSupAndS.Row

open ContactSplit

/-- A nonnegative affine translate of the circle polynomial that vanishes at
a contact has a nonnegative affine quotient by the contact factor. -/
private theorem factor_row_defect (R : Row) (s : ℝ) (u : Point)
    (hpos : ∀ z, 0 ≤ 1 + s * R.eval z) (hz : 1 + s * R.eval u = 0) :
    ∃ A B D : ℝ, (∀ z : Point, 0 ≤ A + B*z.x + D*z.y) ∧
      ∀ z : Point, 1 + s * R.eval z = edge u z * (A + B*z.x + D*z.y) := by
  have hq (z : Point) :
      quad (1+s*R.yy) (s*R.bx) (s*R.byCoeff) (s*(R.xx-R.yy)) (2*s*R.xy)
        z.x z.y = 1+s*R.eval z := by
    unfold quad eval support
    linear_combination -(s * R.yy) * z.unit_sq
  obtain ⟨A,B,D,hL,hfac⟩ := rotated_contact_factor
    (1+s*R.yy) (s*R.bx) (s*R.byCoeff) (s*(R.xx-R.yy)) (2*s*R.xy) u
    (fun z => by rw [hq z]; exact hpos z) ((hq u).trans hz)
  exact ⟨A, B, D, hL, fun z => (hq z).symm.trans (hfac z)⟩

/-- A normalized circle polynomial attaining both endpoints gives the sharp
uniform absolute bound on every support evaluation of its row. -/
theorem support_le_of_contacts (R : Row) (u v : Point)
    (hb : ∀ z, -1 ≤ R.eval z ∧ R.eval z ≤ 1)
    (hu : R.eval u = 1) (hv : R.eval v = -1) (z w : Point) :
    |R.support z w| ≤ Real.sqrt (343/243) := by
  obtain ⟨a,b,d,hn₁,h₁⟩ := factor_row_defect R (-1) u
    (fun x => by linarith only [(hb x).2]) (by rw [hu]; norm_num)
  obtain ⟨A,B,D,hn₂,h₂⟩ := factor_row_defect R 1 v
    (fun x => by linarith only [(hb x).1]) (by rw [hv]; norm_num)
  obtain ⟨α,e₁,e₂,c₁,c₂,hα,hα',hc₁,hc₁',hc₂,hc₂',h⟩ :=
    split_of_affine_defects R.eval u v a b d A B D hb hu hv
      (fun x => by simpa only [neg_one_mul, sub_eq_add_neg] using h₁ x)
      (fun x => by simpa only [one_mul] using h₂ x) hn₁ hn₂
  apply support_le_of_eval_combine
    (S := Row.axial e₁ c₁) (T := Row.axial e₂ c₂)
    (a := α) (b := -(1-α)) (Real.sqrt_nonneg _)
  · rw [abs_of_nonneg hα, abs_neg, abs_of_nonneg (sub_nonneg.mpr hα')]
    linarith
  · intro x
    simpa only [eval_axial, neg_mul, sub_eq_add_neg] using h x
  · exact fun x y => abs_support_axial_le e₁ x y hc₁ hc₁'
  · exact fun x y => abs_support_axial_le e₂ x y hc₂ hc₂'

end SecondNumericalIndexOfRealHilbertSupAndS.Row
