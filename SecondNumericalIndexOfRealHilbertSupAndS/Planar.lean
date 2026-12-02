/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.NormalizedRow

public section

namespace SecondNumericalIndexOfRealHilbertSupAndS.Row

open ContactSplit

/-- Every planar quadratic row attains both boundary values on the unit circle. -/
theorem exists_extrema (R : Row) : ∃ u v : Point,
    ∀ z : Point, R.eval v ≤ R.eval z ∧ R.eval z ≤ R.eval u := by
  let circle : Set (ℝ × ℝ) := {p | p.1^2 + p.2^2 = 1}
  have closed : IsClosed circle :=
    isClosed_eq (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1^2 + p.2^2)) continuous_const
  have within : circle ⊆ Set.Icc (-1 : ℝ × ℝ) 1 := by
    intro p hp
    change p.1^2 + p.2^2 = 1 at hp
    change (-1 ≤ p.1 ∧ -1 ≤ p.2) ∧ p.1 ≤ 1 ∧ p.2 ≤ 1
    constructor <;> constructor <;>
      nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1-1),
        sq_nonneg (p.2-1), sq_nonneg (p.1+1), sq_nonneg (p.2+1)]
  have compact : IsCompact circle := isCompact_Icc.of_isClosed_subset closed within
  have inhabited : circle.Nonempty := ⟨(1, 0), by norm_num [circle]⟩
  let f := fun p : ℝ × ℝ =>
    R.xx * p.1^2 + 2 * R.xy * p.1 * p.2 + R.yy * p.2^2 + R.bx * p.1 + R.byCoeff * p.2
  have cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨a, ha, hmax⟩ := compact.exists_isMaxOn inhabited cont.continuousOn
  obtain ⟨b, hb, hmin⟩ := compact.exists_isMinOn inhabited cont.continuousOn
  refine ⟨⟨a.1, a.2, ha⟩, ⟨b.1, b.2, hb⟩, ?_⟩
  intro z
  have h₁ := isMinOn_iff.mp hmin (z.x, z.y) z.unit_sq
  have h₂ := isMaxOn_iff.mp hmax (z.x, z.y) z.unit_sq
  dsimp [f] at h₁ h₂
  constructor <;> dsimp [eval, support] <;> linarith only [h₁, h₂]

/-- Sharp bound on every linear support of the row, with arbitrary radius V. -/
theorem abs_support_le (R : Row) (V : ℝ) (hb : ∀ z : Point, |R.eval z| ≤ V)
    (z w : Point) : |R.support z w| ≤ Real.sqrt (343/243) * V := by
  obtain ⟨u, v, ext⟩ := R.exists_extrema
  let hi := R.eval u
  let lo := R.eval v
  let width := (hi-lo)/2
  let mid := (hi+lo)/2
  have bounds (a : Point) : lo ≤ R.eval a ∧ R.eval a ≤ hi := ext a
  have hscale : 1 ≤ Real.sqrt (343/243) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hwidth : 0 ≤ width := by dsimp [width]; linarith [(bounds v).2]
  have mass : width + |mid| ≤ V := by
    have hu := (abs_le.mp (hb u)).2
    have hv := (abs_le.mp (hb v)).1
    dsimp [width, mid, hi, lo]
    rcases le_total 0 ((R.eval u + R.eval v)/2) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  by_cases hw : width = 0
  · have heq : hi = lo := by dsimp [width] at hw; linarith
    have hR : R = constant lo := by
      apply eq_of_eval
      intro a
      rw [eval_constant]
      exact le_antisymm ((bounds a).2.trans heq.le) (bounds a).1
    calc
      |R.support z w| = |(constant lo).support z w| := congrArg (fun S : Row => |S.support z w|) hR
      _ ≤ |lo| := support_const_bound ..
      _ ≤ V := hb v
      _ ≤ Real.sqrt (343/243) * V := by
        simpa using mul_le_mul_of_nonneg_right hscale ((abs_nonneg _).trans (hb v))
  have hwpos := lt_of_le_of_ne hwidth (Ne.symm hw)
  let N := combine (1/width) (-mid/width) R (constant 1)
  have hn (a : Point) : N.eval a = (R.eval a - mid)/width := by
    simp only [N, eval_combine, eval_constant]
    ring
  have hm : mid + width = hi := by dsimp [mid, width]; ring
  have hl : mid - width = lo := by dsimp [mid, width]; ring
  have nhb (a : Point) : -1 ≤ N.eval a ∧ N.eval a ≤ 1 := by
    rw [hn]
    exact ⟨(le_div_iff₀ hwpos).mpr (by linarith [(bounds a).1]),
      (div_le_iff₀ hwpos).mpr (by linarith [(bounds a).2])⟩
  have nhu : N.eval u = 1 := by
    rw [hn, div_eq_iff hw]
    change hi - mid = _
    linarith
  have nhv : N.eval v = -1 := by
    rw [hn, div_eq_iff hw]
    change lo - mid = _
    linarith
  have hN := support_le_of_contacts N u v nhb nhu nhv z w
  have hs : R.support z w = width * N.support z w + mid * dot z w := by
    simp only [N, support_combine, support_constant, one_mul]
    field_simp [hw]
    ring
  calc
    |R.support z w| ≤ |width * N.support z w| + |mid * dot z w| := by
      rw [hs]; exact abs_add_le ..
    _ ≤ width * Real.sqrt (343/243) + |mid| * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hwidth]
      exact add_le_add (mul_le_mul_of_nonneg_left hN hwidth)
        (mul_le_mul_of_nonneg_left (abs_le.mpr (dot_bounds z w)) (abs_nonneg mid))
    _ ≤ (width + |mid|) * Real.sqrt (343/243) := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale (abs_nonneg mid))
    _ ≤ Real.sqrt (343/243) * V := by
      rw [mul_comm (Real.sqrt _) V]
      exact mul_le_mul_of_nonneg_right mass (Real.sqrt_nonneg _)

end SecondNumericalIndexOfRealHilbertSupAndS.Row
