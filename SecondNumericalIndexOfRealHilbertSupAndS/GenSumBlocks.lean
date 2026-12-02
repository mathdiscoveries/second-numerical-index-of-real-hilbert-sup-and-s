/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.GenSupBlocks

/-!
# Columns of an operator on a sum `Y ⊕₁ W`

For real normed spaces `Y` and `W`, an operator on `WithLp 1 (Y × W)` has four
blocks. A norming pair `(x, f)` of the sum splits as `f = f₁ ∘ fst + f₂ ∘ snd`
with `‖fᵢ‖ ≤ 1` and `f₁ x.1 = ‖x.1‖`, `f₂ x.2 = ‖x.2‖`. Hence a block-diagonal
operator `diag(S, R)` has numerical radius at most `max (v S) (v R)`, and the
quotient norm of `T` is bounded by bounds on the two columns of
`T − diag(S, R)` when `v S = v R = 0`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

namespace GenSum

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Coordinates on `WithLp 1 (Y × W)` -/

/-- `WithLp.ofLp` as a continuous linear map. -/
def eqv : WithLp 1 (Y × W) →L[ℝ] Y × W :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ Y W).toContinuousLinearMap

/-- `WithLp.toLp 1` as a continuous linear map. -/
def eqvSymm : Y × W →L[ℝ] WithLp 1 (Y × W) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ Y W).symm.toContinuousLinearMap

def inl1 : Y →L[ℝ] WithLp 1 (Y × W) := eqvSymm.comp (ContinuousLinearMap.inl ℝ Y W)

def inr1 : W →L[ℝ] WithLp 1 (Y × W) := eqvSymm.comp (ContinuousLinearMap.inr ℝ Y W)

theorem inl1_apply (x : Y) : (inl1 x : WithLp 1 (Y × W)) = WithLp.toLp 1 (x, 0) := rfl

theorem inr1_apply (y : W) : (inr1 y : WithLp 1 (Y × W)) = WithLp.toLp 1 (0, y) := rfl

omit [NormedSpace ℝ Y] [NormedSpace ℝ W] in
theorem norm1 (z : WithLp 1 (Y × W)) : ‖z‖ = ‖z.fst‖ + ‖z.snd‖ :=
  WithLp.prod_norm_eq_of_L1 z

omit [NormedSpace ℝ Y] [NormedSpace ℝ W] in
theorem norm_toLp1 (x : Y) (y : W) :
    ‖(WithLp.toLp 1 (x, y) : WithLp 1 (Y × W))‖ = ‖x‖ + ‖y‖ :=
  WithLp.prod_norm_eq_of_L1 _

theorem norm_inl1 (x : Y) : ‖(inl1 x : WithLp 1 (Y × W))‖ = ‖x‖ := by
  rw [inl1_apply, norm_toLp1, norm_zero, add_zero]

theorem norm_inr1 (y : W) : ‖(inr1 y : WithLp 1 (Y × W))‖ = ‖y‖ := by
  rw [inr1_apply, norm_toLp1, norm_zero, zero_add]

theorem toLp_pair (x : Y) (y : W) :
    (WithLp.toLp 1 (x, y) : WithLp 1 (Y × W)) = inl1 x + inr1 y := by
  rw [inl1_apply, inr1_apply, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]

theorem eq_inl1_add_inr1 (z : WithLp 1 (Y × W)) : z = inl1 z.fst + inr1 z.snd :=
  calc z = WithLp.toLp 1 (z.fst, z.snd) := rfl
    _ = inl1 z.fst + inr1 z.snd := toLp_pair _ _

/-! ### Blocks -/

def a11 (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) : Y →L[ℝ] Y :=
  (WithLp.fstL 1 ℝ Y W).comp (T.comp inl1)

def a12 (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) : W →L[ℝ] Y :=
  (WithLp.fstL 1 ℝ Y W).comp (T.comp inr1)

def a21 (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) : Y →L[ℝ] W :=
  (WithLp.sndL 1 ℝ Y W).comp (T.comp inl1)

def a22 (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) : W →L[ℝ] W :=
  (WithLp.sndL 1 ℝ Y W).comp (T.comp inr1)

theorem inl1_fst (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (u : Y) :
    (T (inl1 u)).fst = a11 T u := rfl

theorem inl1_snd (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (u : Y) :
    (T (inl1 u)).snd = a21 T u := rfl

theorem inr1_fst (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (w : W) :
    (T (inr1 w)).fst = a12 T w := rfl

theorem inr1_snd (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (w : W) :
    (T (inr1 w)).snd = a22 T w := rfl

/-! ### Test functionals and norming pairs -/

/-- The functional `z ↦ φ z.1 + ψ z.2`. -/
def testCol (φ : Y →L[ℝ] ℝ) (ψ : W →L[ℝ] ℝ) : WithLp 1 (Y × W) →L[ℝ] ℝ :=
  φ.comp (WithLp.fstL 1 ℝ Y W) + ψ.comp (WithLp.sndL 1 ℝ Y W)

theorem testCol_apply (φ : Y →L[ℝ] ℝ) (ψ : W →L[ℝ] ℝ) (z : WithLp 1 (Y × W)) :
    testCol φ ψ z = φ z.fst + ψ z.snd := rfl

theorem abs_testCol_le {φ : Y →L[ℝ] ℝ} {ψ : W →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1)
    (z : WithLp 1 (Y × W)) : |testCol φ ψ z| ≤ ‖z‖ := by
  rw [testCol_apply, norm1]
  have a₁ : |φ z.fst| ≤ ‖z.fst‖ := by
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
  have a₂ : |ψ z.snd| ≤ ‖z.snd‖ := by
    rw [← Real.norm_eq_abs]
    exact (ψ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hψ)
  exact (abs_add_le _ _).trans (add_le_add a₁ a₂)

theorem isNormingPair_col {y : Y} {φ : Y →L[ℝ] ℝ} (h : IsNormingPair y φ) {ψ : W →L[ℝ] ℝ}
    (hψ : ‖ψ‖ ≤ 1) : IsNormingPair (inl1 y : WithLp 1 (Y × W)) (testCol φ ψ) := by
  refine isNormingPair_of (by rw [norm_inl1, h.1]) ?_ (abs_testCol_le h.2.1.le hψ)
  show φ y + ψ 0 = 1
  rw [map_zero, add_zero, h.2.2]

theorem isNormingPair_col2 {w : W} {ψ : W →L[ℝ] ℝ} (h : IsNormingPair w ψ) {φ : Y →L[ℝ] ℝ}
    (hφ : ‖φ‖ ≤ 1) : IsNormingPair (inr1 w : WithLp 1 (Y × W)) (testCol φ ψ) := by
  refine isNormingPair_of (by rw [norm_inr1, h.1]) ?_ (abs_testCol_le hφ h.2.1.le)
  show φ 0 + ψ w = 1
  rw [map_zero, zero_add, h.2.2]

theorem apply_eq_add (f : WithLp 1 (Y × W) →L[ℝ] ℝ) (z : WithLp 1 (Y × W)) :
    f z = f.comp inl1 z.fst + f.comp inr1 z.snd := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
    ← eq_inl1_add_inr1]

theorem norm_comp_inl1_le (f : WithLp 1 (Y × W) →L[ℝ] ℝ) :
    ‖f.comp (inl1 : Y →L[ℝ] WithLp 1 (Y × W))‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u => ?_
  rw [ContinuousLinearMap.comp_apply]
  exact (f.le_opNorm _).trans_eq (by rw [norm_inl1])

theorem norm_comp_inr1_le (f : WithLp 1 (Y × W) →L[ℝ] ℝ) :
    ‖f.comp (inr1 : W →L[ℝ] WithLp 1 (Y × W))‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u => ?_
  rw [ContinuousLinearMap.comp_apply]
  exact (f.le_opNorm _).trans_eq (by rw [norm_inr1])

/-- A norming pair of the sum: `f = f₁ ∘ fst + f₂ ∘ snd` with `‖fᵢ‖ ≤ 1`,
`f₁ x.1 = ‖x.1‖` and `f₂ x.2 = ‖x.2‖`. -/
theorem normingPair_parts {x : WithLp 1 (Y × W)} {f : WithLp 1 (Y × W) →L[ℝ] ℝ}
    (h : IsNormingPair x f) :
    ‖f.comp (inl1 : Y →L[ℝ] WithLp 1 (Y × W))‖ ≤ 1 ∧
      ‖f.comp (inr1 : W →L[ℝ] WithLp 1 (Y × W))‖ ≤ 1 ∧
      f.comp inl1 x.fst = ‖x.fst‖ ∧ f.comp inr1 x.snd = ‖x.snd‖ := by
  have hb₁ := (norm_comp_inl1_le f).trans_eq h.2.1
  have hb₂ := (norm_comp_inr1_le f).trans_eq h.2.1
  have hx := h.1
  rw [norm1] at hx
  have hfx : f.comp inl1 x.fst + f.comp inr1 x.snd = 1 := (apply_eq_add f x).symm.trans h.2.2
  have c₁ : f.comp inl1 x.fst ≤ ‖x.fst‖ :=
    (Gen.apply_le_norm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb₁)
  have c₂ : f.comp inr1 x.snd ≤ ‖x.snd‖ :=
    (Gen.apply_le_norm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb₂)
  exact ⟨hb₁, hb₂, by linarith, by linarith⟩

/-! ### Block-diagonal operators -/

/-- The block-diagonal operator `diag(S, R)` on the sum. -/
def diag1 (S : Y →L[ℝ] Y) (R : W →L[ℝ] W) : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W) :=
  eqvSymm.comp ((S.prodMap R).comp eqv)

theorem diag1_fst (S : Y →L[ℝ] Y) (R : W →L[ℝ] W) (z : WithLp 1 (Y × W)) :
    (diag1 S R z).fst = S z.fst := rfl

theorem diag1_snd (S : Y →L[ℝ] Y) (R : W →L[ℝ] W) (z : WithLp 1 (Y × W)) :
    (diag1 S R z).snd = R z.snd := rfl

/-- `v(diag(S, R)) ≤ max (v S) (v R)` on the sum. -/
theorem numericalRadius_diag1_le (S : Y →L[ℝ] Y) (R : W →L[ℝ] W) :
    numericalRadius (diag1 S R) ≤ max (numericalRadius S) (numericalRadius R) := by
  refine numericalRadius_le_of (le_max_of_le_left (numericalRadius_nonneg S)) fun x f h => ?_
  obtain ⟨hb₁, hb₂, h₁, h₂⟩ := normingPair_parts h
  have he : f (diag1 S R x) = f.comp inl1 (S x.fst) + f.comp inr1 (R x.snd) :=
    apply_eq_add f _
  rw [he]
  have a₁ := Gen.abs_apply_le_of_norm_le_one hb₁ h₁ S
  have a₂ := Gen.abs_apply_le_of_norm_le_one hb₂ h₂ R
  have hx := h.1
  rw [norm1] at hx
  have m₁ := mul_le_mul_of_nonneg_left (le_max_left (numericalRadius S) (numericalRadius R))
    (norm_nonneg x.fst)
  have m₂ := mul_le_mul_of_nonneg_left (le_max_right (numericalRadius S) (numericalRadius R))
    (norm_nonneg x.snd)
  calc _ ≤ |f.comp inl1 (S x.fst)| + |f.comp inr1 (R x.snd)| := abs_add_le _ _
    _ ≤ (‖x.fst‖ + ‖x.snd‖) * max (numericalRadius S) (numericalRadius R) := by nlinarith
    _ = _ := by rw [hx, one_mul]

theorem numericalRadius_diag1_eq_zero {S : Y →L[ℝ] Y} {R : W →L[ℝ] W}
    (hS : numericalRadius S = 0) (hR : numericalRadius R = 0) :
    numericalRadius (diag1 S R) = 0 := by
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  have h := numericalRadius_diag1_le S R
  rwa [hS, hR, max_self] at h

/-! ### The quotient norm from the columns -/

/-- If `v S = v R = 0` and both columns of `T − diag(S, R)` satisfy
`m ‖column‖ ≤ V` at unit vectors, then `m q(T) ≤ V`. -/
theorem mul_quotientNorm_le {T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)} {S : Y →L[ℝ] Y}
    {R : W →L[ℝ] W} (hS : numericalRadius S = 0) (hR : numericalRadius R = 0) {m V : ℝ}
    (hm : 0 < m) (hV : 0 ≤ V)
    (h₁ : ∀ u : Y, ‖u‖ = 1 → m * (‖a11 T u - S u‖ + ‖a21 T u‖) ≤ V)
    (h₂ : ∀ w : W, ‖w‖ = 1 → m * (‖a12 T w‖ + ‖a22 T w - R w‖) ≤ V) :
    m * quotientNorm T ≤ V := by
  have hK := numericalRadius_diag1_eq_zero hS hR
  have hC : 0 ≤ V / m := div_nonneg hV hm.le
  have hM₁ : ‖(T - diag1 S R).comp inl1‖ ≤ V / m := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun u hu => ?_
    have e : ‖((T - diag1 S R).comp inl1) u‖ = ‖a11 T u - S u‖ + ‖a21 T u‖ := by
      rw [ContinuousLinearMap.comp_apply, norm1, sub_apply, WithLp.sub_fst, WithLp.sub_snd,
        diag1_fst, diag1_snd, inl1_fst, inl1_snd]
      show ‖a11 T u - S u‖ + ‖a21 T u - R 0‖ = _
      rw [map_zero, sub_zero]
    rw [e, le_div_iff₀ hm, mul_comm]
    exact h₁ u hu
  have hM₂ : ‖(T - diag1 S R).comp inr1‖ ≤ V / m := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun w hw => ?_
    have e : ‖((T - diag1 S R).comp inr1) w‖ = ‖a12 T w‖ + ‖a22 T w - R w‖ := by
      rw [ContinuousLinearMap.comp_apply, norm1, sub_apply, WithLp.sub_fst, WithLp.sub_snd,
        diag1_fst, diag1_snd, inr1_fst, inr1_snd]
      show ‖a12 T w - S 0‖ + ‖a22 T w - R w‖ = _
      rw [map_zero, sub_zero]
    rw [e, le_div_iff₀ hm, mul_comm]
    exact h₂ w hw
  have hnorm : ‖T - diag1 S R‖ ≤ V / m := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
    have hsplit : (T - diag1 S R) z =
        ((T - diag1 S R).comp inl1) z.fst + ((T - diag1 S R).comp inr1) z.snd := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
        ← eq_inl1_add_inr1]
    rw [hsplit, norm1 z]
    calc _ ≤ ‖((T - diag1 S R).comp inl1) z.fst‖ + ‖((T - diag1 S R).comp inr1) z.snd‖ :=
          norm_add_le _ _
      _ ≤ V / m * ‖z.fst‖ + V / m * ‖z.snd‖ :=
          add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hM₁ (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hM₂ (norm_nonneg _)))
      _ = V / m * (‖z.fst‖ + ‖z.snd‖) := by ring
  calc m * quotientNorm T ≤ m * ‖T - diag1 S R‖ :=
        mul_le_mul_of_nonneg_left (quotientNorm_le hK) hm.le
    _ ≤ m * (V / m) := mul_le_mul_of_nonneg_left hnorm hm.le
    _ = V := by field_simp

end GenSum

end SecondNumericalIndexOfRealHilbertSupAndS
