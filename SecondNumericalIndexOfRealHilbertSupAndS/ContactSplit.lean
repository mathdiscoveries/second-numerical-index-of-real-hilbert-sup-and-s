/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

import Mathlib
public import SecondNumericalIndexOfRealHilbertSupAndS.ConeBoundary

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS.ContactSplit

/-- Cartesian coordinates on the real Euclidean unit circle. -/
structure Point where
  x : ℝ
  y : ℝ
  unit_sq : x ^ 2 + y ^ 2 = 1

def dot (u z : Point) : ℝ := u.x * z.x + u.y * z.y

def det (u z : Point) : ℝ := u.x * z.y - u.y * z.x

def edge (u z : Point) : ℝ := 1 - dot u z

def opposite (u : Point) : Point :=
  ⟨-u.x, -u.y, by simpa using u.unit_sq⟩

theorem dot_det_sq (e z : Point) : dot e z ^ 2 + det e z ^ 2 = 1 := by
  unfold dot det
  linear_combination (z.x ^ 2 + z.y ^ 2) * e.unit_sq + z.unit_sq

theorem dot_bounds (u z : Point) : -1 ≤ dot u z ∧ dot u z ≤ 1 := by
  have h := dot_det_sq u z
  constructor <;> nlinarith [sq_nonneg (det u z)]

theorem edge_nonneg (u z : Point) : 0 ≤ edge u z := sub_nonneg.mpr (dot_bounds u z).2

@[simp] theorem edge_self (u : Point) : edge u u = 0 := by
  unfold edge dot
  nlinarith [u.unit_sq]

@[simp] theorem dot_opposite (u : Point) : dot u (opposite u) = -1 := by
  unfold dot opposite
  dsimp
  nlinarith [u.unit_sq]

theorem dot_in_frame (u e z : Point) :
    dot u z = dot e u * dot e z + det e u * det e z := by
  unfold dot det
  linear_combination -(u.x * z.x + u.y * z.y) * e.unit_sq

/-- A bisector exists also when the two contacts are antipodal. -/
theorem exists_axis (u w : Point) : ∃ e : Point,
    0 ≤ dot e u ∧ dot e w = dot e u ∧ det e w = -det e u := by
  let a := u.x + w.x
  let b := u.y + w.y
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hz : r = 0
  · rw [hz] at hr
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    dsimp [a] at ha
    dsimp [b] at hb
    refine ⟨⟨-u.y, u.x, by nlinarith [u.unit_sq]⟩, ?_, ?_, ?_⟩
    · unfold dot
      dsimp
      nlinarith
    · unfold dot
      dsimp
      linear_combination -u.y * ha + u.x * hb
    · unfold det
      dsimp
      linear_combination -u.x * ha - u.y * hb
  · have hp : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    let e : Point := ⟨a/r, b/r, by
      field_simp [hz]
      nlinarith [hr]⟩
    have hd : (a * u.x + b * u.y) = r ^ 2 / 2 := by
      dsimp [a, b] at *
      linear_combination (u.unit_sq - w.unit_sq - hr) / 2
    refine ⟨e, ?_, ?_, ?_⟩
    · change 0 ≤ a/r * u.x + b/r * u.y
      rw [show a/r * u.x + b/r * u.y = (a * u.x + b * u.y)/r by ring]
      exact div_nonneg (by rw [hd]; positivity) hp.le
    · change a/r * w.x + b/r * w.y = a/r * u.x + b/r * u.y
      field_simp [hz]
      dsimp [a, b]
      linear_combination w.unit_sq - u.unit_sq
    · change a/r * w.y - b/r * w.x = -(a/r * u.y - b/r * u.x)
      field_simp [hz]
      dsimp [a, b]
      ring

/-- Axis coordinates turn the two contact factors into a single square. -/
theorem exists_edge_square (u w : Point) :
    ∃ (e : Point) (c : ℝ), 0 ≤ c ∧ c ≤ 1 ∧
      ∀ z : Point, edge u z * edge w z = (dot e z - c)^2 := by
  obtain ⟨e, hc, hd, ht⟩ := exists_axis u w
  refine ⟨e, dot e u, hc, (dot_bounds e u).2, ?_⟩
  intro z
  unfold edge
  rw [dot_in_frame u e z, dot_in_frame w e z, hd, ht]
  linear_combination -(det e z)^2 * dot_det_sq e u +
    ((dot e u)^2 - 1) * dot_det_sq e z

def axial (e : Point) (c : ℝ) (z : Point) : ℝ :=
  1 - 2 * (dot e z - c)^2 / (1+c)^2

/-- A lower contact fixes the coefficient in the axial square exactly. -/
theorem axial_coefficient (e : Point) (c k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hl : ∀ z : Point, -1 ≤ 1 - k * (dot e z - c)^2)
    (v : Point) (hv : 1 - k * (dot e v - c)^2 = -1) :
    k * (1+c)^2 = 2 := by
  have he := hl (opposite e)
  rw [dot_opposite] at he
  obtain ⟨hlv, huv⟩ := dot_bounds e v
  have h : (dot e v - c)^2 ≤ (1+c)^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1+dot e v)
      (by linarith : 0 ≤ 1 + 2*c - dot e v)]
  nlinarith [mul_le_mul_of_nonneg_left h hk]

/-- The two explicitly shifted endpoint functions give an axial convex decomposition. -/
theorem split_of_shifted_defects (P : Point → ℝ) (u v w₁ w₂ : Point)
    (s t k₁ k₂ : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hb : ∀ z, -1 ≤ P z ∧ P z ≤ 1) (hu : P u = 1) (hv : P v = -1)
    (h₁ : ∀ z, 1 - P z - s * (edge u z * edge v z) = k₁ * (edge u z * edge w₁ z))
    (h₂ : ∀ z, 1 + P z - t * (edge u z * edge v z) = k₂ * (edge v z * edge w₂ z)) :
    ∃ (α : ℝ) (e₁ e₂ : Point) (c₁ c₂ : ℝ),
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ c₁ ∧ c₁ ≤ 1 ∧ 0 ≤ c₂ ∧ c₂ ≤ 1 ∧
      ∀ z, P z = α * axial e₁ c₁ z - (1-α) * axial e₂ c₂ z := by
  obtain ⟨e₁, c₁, hc₁, hc₁', hf₁⟩ := exists_edge_square u w₁
  obtain ⟨e₂, c₂, hc₂, hc₂', hf₂⟩ := exists_edge_square v w₂
  let Q (z : Point) := edge u z * edge v z
  have hQ (z : Point) : 0 ≤ Q z := mul_nonneg (edge_nonneg _ _) (edge_nonneg _ _)
  have hp (z : Point) : P z + s * Q z = 1 - k₁ * (dot e₁ z - c₁)^2 := by
    have h := h₁ z
    rw [hf₁ z] at h
    dsimp [Q]
    linarith
  have hm (z : Point) : -P z + t * Q z = 1 - k₂ * (dot e₂ z - c₂)^2 := by
    have h := h₂ z
    rw [hf₂ z] at h
    dsimp [Q]
    linarith
  have hkv := axial_coefficient e₁ c₁ k₁ hc₁ hk₁
    (fun z => by rw [← hp]; linarith [(hb z).1, mul_nonneg hs (hQ z)])
    v (by rw [← hp]; simp [Q, hv])
  have hku := axial_coefficient e₂ c₂ k₂ hc₂ hk₂
    (fun z => by rw [← hm]; linarith [(hb z).2, mul_nonneg ht (hQ z)])
    u (by rw [← hm]; simp [Q, hu])
  have ha₁ (z : Point) : axial e₁ c₁ z = P z + s * Q z := by
    rw [hp]
    unfold axial
    field_simp [show 1+c₁ ≠ 0 by linarith]
    linear_combination (dot e₁ z-c₁)^2 * hkv
  have ha₂ (z : Point) : axial e₂ c₂ z = -P z + t * Q z := by
    rw [hm]
    unfold axial
    field_simp [show 1+c₂ ≠ 0 by linarith]
    linear_combination (dot e₂ z-c₂)^2 * hku
  by_cases hst : s+t=0
  · have hz : s=0 := by linarith
    exact ⟨1,e₁,e₂,c₁,c₂,by norm_num,by norm_num,hc₁,hc₁',hc₂,hc₂',
      fun z => by simp [ha₁, hz]⟩
  · have hpst : 0 < s+t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hst)
    refine ⟨t/(s+t),e₁,e₂,c₁,c₂,div_nonneg ht hpst.le, ?_,hc₁,hc₁',hc₂,hc₂', ?_⟩
    · exact (div_le_one hpst).mpr (by linarith)
    · intro z
      rw [ha₁, ha₂]
      field_simp [hst]
      ring

/-- The minimum of an affine function of a Euclidean unit coordinate is its
constant term minus the Euclidean norm of its linear part. -/
theorem affine_minimum (a b d : ℝ) (h : ∀ z : Point, 0 ≤ a + b*z.x + d*z.y) :
    Real.sqrt (b^2 + d^2) ≤ a := by
  let r := Real.sqrt (b^2 + d^2)
  have hr : r^2 = b^2 + d^2 := Real.sq_sqrt (by positivity)
  by_cases hz : r = 0
  · have hb : b = 0 := by rw [hz] at hr; nlinarith [sq_nonneg d, sq_nonneg b]
    have h0 := h ⟨1, 0, by norm_num⟩
    change r ≤ a
    simpa [hz, hb] using h0
  · let z : Point := ⟨-b/r, -d/r, by field_simp [hz]; nlinarith [hr]⟩
    have hh := h z
    have hlin : b*z.x + d*z.y = -r := by
      change b*(-b/r) + d*(-d/r) = -r
      field_simp [hz]
      nlinarith [hr]
    change r ≤ a
    linarith

/-- A saturated affine cone shift produces a genuine unit contact. -/
theorem shift_of_cone_boundary (a b d s : ℝ) (v : Point) (hk : 0 < a-s)
    (hb : (a-s)^2 = (b+s*v.x)^2 + (d+s*v.y)^2) :
    ∃ w : Point, ∀ z : Point,
      a + b*z.x + d*z.y - s*edge v z = (a-s)*edge w z := by
  let w : Point := ⟨-(b+s*v.x)/(a-s), -(d+s*v.y)/(a-s), by
    field_simp [hk.ne']
    nlinarith [hb]⟩
  refine ⟨w, fun z => ?_⟩
  unfold edge dot
  dsimp [w]
  field_simp [hk.ne']
  ring

/-- Glue the one-sided affine shifts into the upper and lower factorizations. -/
theorem split_of_affine_shifts (P : Point → ℝ) (u v : Point)
    (a b d A B D s t : ℝ)
    (hb : ∀ z, -1 ≤ P z ∧ P z ≤ 1) (hu : P u=1) (hv : P v= -1)
    (h₁ : ∀ z, 1-P z = edge u z*(a+b*z.x+d*z.y))
    (h₂ : ∀ z, 1+P z = edge v z*(A+B*z.x+D*z.y))
    (hs : 0 ≤ s ∧ 0 < a-s ∧ (a-s)^2=(b+s*v.x)^2+(d+s*v.y)^2)
    (ht : 0 ≤ t ∧ 0 < A-t ∧ (A-t)^2=(B+t*u.x)^2+(D+t*u.y)^2) :
    ∃ (α : ℝ) (e₁ e₂ : Point) (c₁ c₂ : ℝ),
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ c₁ ∧ c₁ ≤ 1 ∧ 0 ≤ c₂ ∧ c₂ ≤ 1 ∧
      ∀ z, P z = α * axial e₁ c₁ z - (1-α) * axial e₂ c₂ z := by
  obtain ⟨w₁, hw₁⟩ := shift_of_cone_boundary a b d s v hs.2.1 hs.2.2
  obtain ⟨w₂, hw₂⟩ := shift_of_cone_boundary A B D t u ht.2.1 ht.2.2
  apply split_of_shifted_defects P u v w₁ w₂ s t (a-s) (A-t) hs.1 ht.1
    hs.2.1.le ht.2.1.le hb hu hv
  · intro z
    rw [h₁]
    linear_combination edge u z * hw₁ z
  · intro z
    rw [h₂]
    linear_combination edge v z * hw₂ z

/-- A circle quadratic with opposite contacts and nonnegative affine defect
factors is a convex combination of two signed, rotated axial quadratics. -/
theorem split_of_affine_defects (P : Point → ℝ) (u v : Point) (a b d A B D : ℝ)
    (hb : ∀ z, -1 ≤ P z ∧ P z ≤ 1) (hu : P u=1) (hv : P v= -1)
    (h₁ : ∀ z, 1-P z = edge u z*(a+b*z.x+d*z.y))
    (h₂ : ∀ z, 1+P z = edge v z*(A+B*z.x+D*z.y))
    (hn₁ : ∀ z : Point, 0 ≤ a+b*z.x+d*z.y)
    (hn₂ : ∀ z : Point, 0 ≤ A+B*z.x+D*z.y) :
    ∃ (α : ℝ) (e₁ e₂ : Point) (c₁ c₂ : ℝ),
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ c₁ ∧ c₁ ≤ 1 ∧ 0 ≤ c₂ ∧ c₂ ≤ 1 ∧
      ∀ z, P z = α * axial e₁ c₁ z - (1-α) * axial e₂ c₂ z := by
  have hpos₁ : 0 < a+b*v.x+d*v.y := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (edge_nonneg u v) hn
    linarith [h₁ v, hv]
  have hpos₂ : 0 < A+B*u.x+D*u.y := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (edge_nonneg v u) hn
    linarith [h₂ u, hu]
  exact split_of_affine_shifts P u v a b d A B D _ _ hb hu hv h₁ h₂
    (cone_boundary a b d v.x v.y _ v.unit_sq (affine_minimum a b d hn₁) hpos₁ rfl)
    (cone_boundary A B D u.x u.y _ u.unit_sq (affine_minimum A B D hn₂) hpos₂ rfl)


end SecondNumericalIndexOfRealHilbertSupAndS.ContactSplit
