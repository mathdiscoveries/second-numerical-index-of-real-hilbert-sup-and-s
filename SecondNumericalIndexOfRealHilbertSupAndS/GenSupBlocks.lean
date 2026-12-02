/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.GenBlocks

/-!
# Rows of an operator on a sup sum `Y ⊕∞ W`

For real normed spaces `Y` and `W`, an operator on `Y × W` (max norm) has four
blocks. A norming pair `(x, f)` of the sum splits as `f = f₁ ∘ fst + f₂ ∘ snd`
with `‖f₁‖ + ‖f₂‖ ≤ 1`, each `fᵢ` attaining its norm at the matching coordinate
of `x`. Hence a block-diagonal operator `diag(S, R)` has numerical radius at most
`max (v S) (v R)`, the inclusion of the Lie-algebra lemma that the proofs use,
and the quotient norm of `T` is bounded by bounds on the two rows of
`T − diag(S, R)` when `v S = v R = 0`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

namespace Gen

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem apply_le_norm_mul (g : W →L[ℝ] ℝ) (a : W) : g a ≤ ‖g‖ * ‖a‖ :=
  (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact g.le_opNorm a)

end Gen

namespace GenSup

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Blocks -/

def b11 (T : Y × W →L[ℝ] Y × W) : Y →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ Y W).comp (T.comp (ContinuousLinearMap.inl ℝ Y W))

def b12 (T : Y × W →L[ℝ] Y × W) : W →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ Y W).comp (T.comp (ContinuousLinearMap.inr ℝ Y W))

def b21 (T : Y × W →L[ℝ] Y × W) : Y →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ Y W).comp (T.comp (ContinuousLinearMap.inl ℝ Y W))

def b22 (T : Y × W →L[ℝ] Y × W) : W →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ Y W).comp (T.comp (ContinuousLinearMap.inr ℝ Y W))

theorem apply_fst (T : Y × W →L[ℝ] Y × W) (x : Y) (y : W) :
    (T (x, y)).1 = b11 T x + b12 T y := by
  have h : ((x, y) : Y × W) = (x, 0) + (0, y) := by simp
  rw [h, map_add, Prod.fst_add]
  simp [b11, b12]

theorem apply_snd (T : Y × W →L[ℝ] Y × W) (x : Y) (y : W) :
    (T (x, y)).2 = b21 T x + b22 T y := by
  have h : ((x, y) : Y × W) = (x, 0) + (0, y) := by simp
  rw [h, map_add, Prod.snd_add]
  simp [b21, b22]

omit [NormedSpace ℝ Y] [NormedSpace ℝ W] in
theorem norm_fst_le_one {z : Y × W} (hz : ‖z‖ = 1) : ‖z.1‖ ≤ 1 := by
  have h := norm_fst_le z
  rwa [hz] at h

omit [NormedSpace ℝ Y] [NormedSpace ℝ W] in
theorem norm_snd_le_one {z : Y × W} (hz : ‖z‖ = 1) : ‖z.2‖ ≤ 1 := by
  have h := norm_snd_le z
  rwa [hz] at h

/-! ### Test functionals and norming pairs -/

/-- The functional `z ↦ φ z.1`. -/
def liftFst (φ : Y →L[ℝ] ℝ) : Y × W →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.fst ℝ Y W)

/-- The functional `z ↦ ψ z.2`. -/
def liftSnd (ψ : W →L[ℝ] ℝ) : Y × W →L[ℝ] ℝ := ψ.comp (ContinuousLinearMap.snd ℝ Y W)

theorem liftFst_apply (φ : Y →L[ℝ] ℝ) (z : Y × W) : liftFst φ z = φ z.1 := rfl

theorem liftSnd_apply (ψ : W →L[ℝ] ℝ) (z : Y × W) : liftSnd ψ z = ψ z.2 := rfl

theorem isNormingPair_liftFst {y : Y} {φ : Y →L[ℝ] ℝ} (h : IsNormingPair y φ) {w : W}
    (hw : ‖w‖ ≤ 1) : IsNormingPair ((y, w) : Y × W) (liftFst φ) := by
  refine isNormingPair_of ?_ h.2.2 fun z => ?_
  · rw [Prod.norm_mk, h.1]
    exact max_eq_left hw
  · rw [liftFst_apply, ← Real.norm_eq_abs]
    calc ‖φ z.1‖ ≤ ‖φ‖ * ‖z.1‖ := φ.le_opNorm z.1
      _ = ‖z.1‖ := by rw [h.2.1, one_mul]
      _ ≤ ‖z‖ := norm_fst_le z

theorem isNormingPair_liftSnd {w : W} {ψ : W →L[ℝ] ℝ} (h : IsNormingPair w ψ) {y : Y}
    (hy : ‖y‖ ≤ 1) : IsNormingPair ((y, w) : Y × W) (liftSnd ψ) := by
  refine isNormingPair_of ?_ h.2.2 fun z => ?_
  · rw [Prod.norm_mk, h.1]
    exact max_eq_right hy
  · rw [liftSnd_apply, ← Real.norm_eq_abs]
    calc ‖ψ z.2‖ ≤ ‖ψ‖ * ‖z.2‖ := ψ.le_opNorm z.2
      _ = ‖z.2‖ := by rw [h.2.1, one_mul]
      _ ≤ ‖z‖ := norm_snd_le z

theorem apply_eq_add (f : Y × W →L[ℝ] ℝ) (z : Y × W) :
    f z = f.comp (ContinuousLinearMap.inl ℝ Y W) z.1 +
      f.comp (ContinuousLinearMap.inr ℝ Y W) z.2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
  congr 1
  ext <;> simp

/-- A norming pair of the sup sum: `f = f₁ ∘ fst + f₂ ∘ snd` with
`‖f₁‖ + ‖f₂‖ ≤ 1`, and each part attains its norm at its coordinate of `x`. -/
theorem normingPair_parts {x : Y × W} {f : Y × W →L[ℝ] ℝ} (h : IsNormingPair x f) :
    ‖f.comp (ContinuousLinearMap.inl ℝ Y W)‖ + ‖f.comp (ContinuousLinearMap.inr ℝ Y W)‖ ≤ 1 ∧
      f.comp (ContinuousLinearMap.inl ℝ Y W) x.1 = ‖f.comp (ContinuousLinearMap.inl ℝ Y W)‖ ∧
      f.comp (ContinuousLinearMap.inr ℝ Y W) x.2 = ‖f.comp (ContinuousLinearMap.inr ℝ Y W)‖ := by
  set f₁ := f.comp (ContinuousLinearMap.inl ℝ Y W) with hf₁
  set f₂ := f.comp (ContinuousLinearMap.inr ℝ Y W) with hf₂
  have hball : ∀ (a : Y) (b : W), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → f₁ a + f₂ b ≤ 1 := by
    intro a b ha hb
    have h1 := f.le_opNorm (a, b)
    have hn : ‖((a, b) : Y × W)‖ ≤ 1 := by
      rw [Prod.norm_mk]
      exact max_le ha hb
    have he : f (a, b) = f₁ a + f₂ b := apply_eq_add f (a, b)
    rw [h.2.1, one_mul, he, Real.norm_eq_abs] at h1
    linarith [le_abs_self (f₁ a + f₂ b)]
  have hf₂le : ∀ b : W, ‖b‖ ≤ 1 → f₂ b ≤ 1 := by
    intro b hb
    have h0 := hball 0 b (by rw [norm_zero]; exact zero_le_one) hb
    rwa [map_zero, zero_add] at h0
  have hf₁le : ‖f₁‖ ≤ 1 := by
    refine Gen.opNorm_le_of_apply_le zero_le_one fun a ha => ?_
    have h0 := hball a 0 ha.le (by rw [norm_zero]; exact zero_le_one)
    rwa [map_zero, add_zero] at h0
  have hsum : ‖f₂‖ ≤ 1 - ‖f₁‖ := by
    refine Gen.opNorm_le_of_apply_le (by linarith) fun b hb => ?_
    have h1 : ‖f₁‖ ≤ 1 - f₂ b := by
      refine Gen.opNorm_le_of_apply_le (by linarith [hf₂le b hb.le]) fun a ha => ?_
      linarith [hball a b ha.le hb.le]
    linarith
  have hx₁ := norm_fst_le_one h.1
  have hx₂ := norm_snd_le_one h.1
  have hfx : f₁ x.1 + f₂ x.2 = 1 := (apply_eq_add f x).symm.trans h.2.2
  have c₁ : f₁ x.1 ≤ ‖f₁‖ :=
    (Gen.apply_le_norm_mul f₁ x.1).trans (mul_le_of_le_one_right (norm_nonneg _) hx₁)
  have c₂ : f₂ x.2 ≤ ‖f₂‖ :=
    (Gen.apply_le_norm_mul f₂ x.2).trans (mul_le_of_le_one_right (norm_nonneg _) hx₂)
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Block-diagonal operators -/

/-- The block-diagonal operator `diag(S, R)`. -/
def diag (S : Y →L[ℝ] Y) (R : W →L[ℝ] W) : Y × W →L[ℝ] Y × W := S.prodMap R

theorem diag_apply (S : Y →L[ℝ] Y) (R : W →L[ℝ] W) (z : Y × W) :
    diag S R z = (S z.1, R z.2) := rfl

/-- `v(diag(S, R)) ≤ max (v S) (v R)`. -/
theorem numericalRadius_diag_le (S : Y →L[ℝ] Y) (R : W →L[ℝ] W) :
    numericalRadius (diag S R) ≤ max (numericalRadius S) (numericalRadius R) := by
  refine numericalRadius_le_of (le_max_of_le_left (numericalRadius_nonneg S)) fun x f h => ?_
  obtain ⟨hs, h₁, h₂⟩ := normingPair_parts h
  have he : f (diag S R x) = f.comp (ContinuousLinearMap.inl ℝ Y W) (S x.1) +
      f.comp (ContinuousLinearMap.inr ℝ Y W) (R x.2) := apply_eq_add f _
  rw [he]
  have a₁ := Gen.abs_apply_le_of_apply_eq_norm (norm_fst_le_one h.1) h₁ S
  have a₂ := Gen.abs_apply_le_of_apply_eq_norm (norm_snd_le_one h.1) h₂ R
  have m₁ := mul_le_mul_of_nonneg_left (le_max_left (numericalRadius S) (numericalRadius R))
    (norm_nonneg (f.comp (ContinuousLinearMap.inl ℝ Y W)))
  have m₂ := mul_le_mul_of_nonneg_left (le_max_right (numericalRadius S) (numericalRadius R))
    (norm_nonneg (f.comp (ContinuousLinearMap.inr ℝ Y W)))
  have hM : 0 ≤ max (numericalRadius S) (numericalRadius R) :=
    le_max_of_le_left (numericalRadius_nonneg S)
  calc _ ≤ |f.comp (ContinuousLinearMap.inl ℝ Y W) (S x.1)| +
        |f.comp (ContinuousLinearMap.inr ℝ Y W) (R x.2)| := abs_add_le _ _
    _ ≤ (‖f.comp (ContinuousLinearMap.inl ℝ Y W)‖ + ‖f.comp (ContinuousLinearMap.inr ℝ Y W)‖) *
        max (numericalRadius S) (numericalRadius R) := by nlinarith
    _ ≤ 1 * max (numericalRadius S) (numericalRadius R) := mul_le_mul_of_nonneg_right hs hM
    _ = _ := one_mul _

theorem numericalRadius_diag_eq_zero {S : Y →L[ℝ] Y} {R : W →L[ℝ] W}
    (hS : numericalRadius S = 0) (hR : numericalRadius R = 0) :
    numericalRadius (diag S R) = 0 := by
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  have h := numericalRadius_diag_le S R
  rwa [hS, hR, max_self] at h

/-! ### The quotient norm from the rows -/

/-- If `v S = v R = 0` and both rows of `T − diag(S, R)` satisfy
`m ‖row‖ ≤ V` on the unit ball, then `m q(T) ≤ V`. -/
theorem mul_quotientNorm_le {T : Y × W →L[ℝ] Y × W} {S : Y →L[ℝ] Y} {R : W →L[ℝ] W}
    (hS : numericalRadius S = 0) (hR : numericalRadius R = 0) {m V : ℝ} (hm : 0 < m)
    (hV : 0 ≤ V)
    (h₁ : ∀ (x : Y) (y : W), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → m * ‖b11 T x - S x + b12 T y‖ ≤ V)
    (h₂ : ∀ (x : Y) (y : W), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → m * ‖b21 T x + b22 T y - R y‖ ≤ V) :
    m * quotientNorm T ≤ V := by
  have hK := numericalRadius_diag_eq_zero hS hR
  have hnorm : ‖T - diag S R‖ ≤ V / m := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hV hm.le) fun z hz => ?_
    have e₁ : ((T - diag S R) z).1 = b11 T z.1 - S z.1 + b12 T z.2 := by
      rw [sub_apply, Prod.fst_sub, diag_apply]
      have h := apply_fst T z.1 z.2
      rw [show ((z.1, z.2) : Y × W) = z from rfl] at h
      rw [h]
      abel
    have e₂ : ((T - diag S R) z).2 = b21 T z.1 + b22 T z.2 - R z.2 := by
      rw [sub_apply, Prod.snd_sub, diag_apply]
      have h := apply_snd T z.1 z.2
      rw [show ((z.1, z.2) : Y × W) = z from rfl] at h
      rw [h]
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [e₁, le_div_iff₀ hm, mul_comm]
      exact h₁ _ _ (norm_fst_le_one hz) (norm_snd_le_one hz)
    · rw [e₂, le_div_iff₀ hm, mul_comm]
      exact h₂ _ _ (norm_fst_le_one hz) (norm_snd_le_one hz)
  calc m * quotientNorm T ≤ m * ‖T - diag S R‖ :=
        mul_le_mul_of_nonneg_left (quotientNorm_le hK) hm.le
    _ ≤ m * (V / m) := mul_le_mul_of_nonneg_left hnorm hm.le
    _ = V := by field_simp

end GenSup

end SecondNumericalIndexOfRealHilbertSupAndS
