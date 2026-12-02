/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.Row
public import SecondNumericalIndexOfRealHilbertSupAndS.Scalar

@[expose] public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open ContactSplit

/-- Cauchy's inequality in the orthonormal frame of the axis. -/
private theorem frame_projection_le (a b x y : ℝ) (hu : x^2 + y^2 = 1) :
    |a*x + b*y| ≤ Real.sqrt (a^2+b^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have he : a^2+b^2 - (a*x+b*y)^2 = (a*y-b*x)^2 := by
    linear_combination -(a^2+b^2) * hu
  linarith only [he, sq_nonneg (a*y-b*x)]

/-- The support of every rotated axial row satisfies the sharp planar bound.
The absolute value includes the signed copies in the two-contact decomposition. -/
theorem Row.abs_support_axial_le (e z v : Point) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    |(Row.axial e c).support z v| ≤ Real.sqrt (343/243) := by
  let r := (1-c)/(1+c)
  let k := 2/(1+c)^2
  obtain ⟨hr₀, hr₁, hperp, hax, hlin⟩ := axial_parameters h0 h1
  change 1-k*c^2 = axialEigenvalue r at hperp
  change 1-k*c^2-k = -r^2 at hax
  change 2*k*c = 1-r^2 at hlin
  have hs : (Row.axial e c).support z v =
      (1-k*c^2) * dot v z - k * dot e z * dot e v + (2*k*c) * dot e z := by
    dsimp [Row.axial, Row.support, dot, k]
    ring
  have hr : (Row.axial e c).support z v =
      ((-r^2 * dot e z)*dot e v + (axialEigenvalue r * det e z)*det e v) +
        (1-r^2)*dot e z := by
    rw [hs, dot_in_frame v e z, ← hperp, ← hax, ← hlin]
    ring
  rw [hr]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add
    (frame_projection_le _ _ _ _ (dot_det_sq e v)) (le_refl _)).trans
      (axial_row_le hr₀ hr₁ (dot_det_sq e z))

/-- A planar vector has a unit direction that realizes its Euclidean norm,
also when both coordinates vanish. -/
private theorem exists_norm_direction (a b : ℝ) :
    ∃ v : Point, a*v.x + b*v.y = Real.sqrt (a^2+b^2) := by
  let n := Real.sqrt (a^2+b^2)
  have hn : n^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases hz : n = 0
  · have ha : a = 0 := by rw [hz] at hn; nlinarith [sq_nonneg b]
    refine ⟨⟨1,0,by norm_num⟩, ?_⟩
    change a*1+b*0 = n
    simp [ha, hz]
  · refine ⟨⟨a/n, b/n, ?_⟩, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hn, div_self (pow_ne_zero 2 hz)]
    · change a*(a/n)+b*(b/n)=n
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hz]
      nlinarith only [hn]

/-- Testing both signs of a maximizing unit direction recovers the row
objective used in the Hilbert-space compression. -/
theorem Row.norm_bound_of_support (R : Row) (z : Point) {C : ℝ}
    (h : ∀ v : Point, |R.support z v| ≤ C) :
    Real.sqrt ((R.xx*z.x+R.xy*z.y)^2 + (R.xy*z.x+R.yy*z.y)^2) +
      |R.bx*z.x+R.byCoeff*z.y| ≤ C := by
  let a := R.xx*z.x+R.xy*z.y
  let b := R.xy*z.x+R.yy*z.y
  let l := R.bx*z.x+R.byCoeff*z.y
  let n := Real.sqrt (a^2+b^2)
  obtain ⟨v, hv⟩ := exists_norm_direction a b
  change a*v.x+b*v.y=n at hv
  have hp : R.support z v = n+l := by
    change a*v.x + b*v.y + R.bx*z.x + R.byCoeff*z.y = n+l
    unfold l
    linarith only [hv]
  have hm : R.support z (opposite v) = -n+l := by
    change a*(-v.x)+b*(-v.y)+R.bx*z.x+R.byCoeff*z.y = -n+l
    unfold l
    linarith only [hv]
  change n+|l| ≤ C
  by_cases hl : 0 ≤ l
  · rw [abs_of_nonneg hl]
    have hh := (abs_le.mp (h v)).2
    rwa [hp] at hh
  · rw [abs_of_neg (lt_of_not_ge hl)]
    have hh := (abs_le.mp (h (opposite v))).1
    rw [hm] at hh
    linarith only [hh]

end SecondNumericalIndexOfRealHilbertSupAndS
