/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.IndexBasics

/-!
# Lemma lem:index-zero

If `H` is a real inner product space containing two orthonormal vectors and `W`
is any real normed space, then `n(H ⊕∞ W) = n(H ⊕₁ W) = 0`.

The witness is `diag(J, 0)`, where `J x = ⟪e₁, x⟫ e₂ − ⟪e₂, x⟫ e₁` rotates the
plane of an orthonormal pair `e₁, e₂` and vanishes on its orthogonal complement.
It has norm one. For a norming pair `(x, f)` put `d = diag(J, 0) x` and
`a = f d`. Since `⟪x₁, J x₁⟫ = 0` and `‖J x₁‖ ≤ ‖x₁‖ ≤ 1`, every perturbation
`x + s d` has norm at most `1 + s²`, so `1 + s a = f (x + s d) ≤ 1 + s²` for all
real `s`, which forces `a = 0`. Hence the numerical radius of the witness is zero.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS.Index

open scoped InnerProductSpace

section Perturb

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem eq_zero_of_forall_mul_le_sq {a : ℝ} (h : ∀ s : ℝ, s * a ≤ s ^ 2) : a = 0 := by
  have h1 := h (a / 2)
  have h2 : a ^ 2 ≤ 0 := by nlinarith
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg a))

/-- A norming functional vanishes on every direction `d` along which the norm of
`x` grows at most quadratically. -/
theorem normingPair_apply_eq_zero_of_perturb {x d : Z} {f : Z →L[ℝ] ℝ}
    (h : IsNormingPair x f) (hd : ∀ s : ℝ, ‖x + s • d‖ ≤ 1 + s ^ 2) : f d = 0 := by
  refine eq_zero_of_forall_mul_le_sq fun s => ?_
  have h1 : f (x + s • d) = 1 + s * f d := by
    rw [map_add, map_smul, h.2.2, smul_eq_mul]
  have h2 : f (x + s • d) ≤ ‖x + s • d‖ := by
    have h3 := f.le_opNorm (x + s • d)
    rw [h.2.1, one_mul, Real.norm_eq_abs] at h3
    exact (le_abs_self _).trans h3
  linarith [hd s]

end Perturb

section Rotation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The rotation `e₁ ↦ e₂ ↦ −e₁` of the plane of `e₁, e₂`, zero on its
orthogonal complement when the pair is orthonormal. -/
def planeRotation (e₁ e₂ : H) : H →L[ℝ] H :=
  (innerSL ℝ e₁).smulRight e₂ - (innerSL ℝ e₂).smulRight e₁

theorem planeRotation_apply (e₁ e₂ x : H) :
    planeRotation e₁ e₂ x = ⟪e₁, x⟫_ℝ • e₂ - ⟪e₂, x⟫_ℝ • e₁ := by
  simp [planeRotation]

theorem inner_planeRotation_self (e₁ e₂ x : H) : ⟪x, planeRotation e₁ e₂ x⟫_ℝ = 0 := by
  rw [planeRotation_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x e₂, real_inner_comm x e₁]
  ring

variable {e₁ e₂ : H}

theorem planeRotation_first (h₁ : ‖e₁‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    planeRotation e₁ e₂ e₁ = e₂ := by
  rw [planeRotation_apply, real_inner_self_eq_norm_sq, h₁, real_inner_comm e₁ e₂, h₁₂]
  simp

theorem norm_planeRotation_apply_le (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (x : H) : ‖planeRotation e₁ e₂ x‖ ≤ ‖x‖ := by
  have hsq : ‖planeRotation e₁ e₂ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hv : planeRotation e₁ e₂ x = (-⟪e₂, x⟫_ℝ) • e₁ + ⟪e₁, x⟫_ℝ • e₂ := by
      rw [planeRotation_apply, neg_smul]
      abel
    rw [hv, norm_sq_pair h₁ h₂ h₁₂, neg_sq]
    linarith [inner_sq_add_le h₁ h₂ h₁₂ x]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- The quadratic growth of the norm along the rotation. -/
theorem norm_add_smul_planeRotation_le (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {x : H} (hx : ‖x‖ ≤ 1) (s : ℝ) :
    ‖x + s • planeRotation e₁ e₂ x‖ ≤ ‖x‖ + s ^ 2 := by
  have hJ := norm_planeRotation_apply_le h₁ h₂ h₁₂ x
  have hJ2 : ‖planeRotation e₁ e₂ x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hJ 2
  have hx2 : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
  have hsq : ‖x + s • planeRotation e₁ e₂ x‖ ^ 2 ≤ (‖x‖ + s ^ 2) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, inner_planeRotation_self, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hJ2 (sq_nonneg s),
      mul_le_mul_of_nonneg_left hx2 (sq_nonneg s), sq_nonneg (s ^ 2),
      mul_nonneg (sq_nonneg s) (norm_nonneg x)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Rotation

section Sums

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `diag(J, 0)` on `H ⊕∞ W`. -/
def rotationSup (e₁ e₂ : H) : H × W →L[ℝ] H × W :=
  (ContinuousLinearMap.inl ℝ H W).comp ((planeRotation e₁ e₂).comp (ContinuousLinearMap.fst ℝ H W))

theorem rotationSup_apply (e₁ e₂ : H) (z : H × W) :
    rotationSup W e₁ e₂ z = (planeRotation e₁ e₂ z.1, 0) := rfl

/-- `diag(J, 0)` on `H ⊕₁ W`. -/
def rotationSum (e₁ e₂ : H) : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ H W).symm.toContinuousLinearMap.comp
    ((rotationSup W e₁ e₂).comp (WithLp.prodContinuousLinearEquiv 1 ℝ H W).toContinuousLinearMap)

theorem rotationSum_apply (e₁ e₂ : H) (z : WithLp 1 (H × W)) :
    rotationSum W e₁ e₂ z = WithLp.toLp 1 (planeRotation e₁ e₂ z.fst, 0) := rfl

variable {W} {e₁ e₂ : H}

theorem norm_rotationSup (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    ‖rotationSup W e₁ e₂‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_) ?_
  · rw [one_mul, rotationSup_apply, Prod.norm_def, Prod.norm_def z]
    exact max_le ((norm_planeRotation_apply_le h₁ h₂ h₁₂ z.1).trans (le_max_left _ _))
      ((norm_zero (E := W)).trans_le (le_max_of_le_right (norm_nonneg _)))
  · have h := (rotationSup W e₁ e₂).le_opNorm (e₁, 0)
    rw [rotationSup_apply, planeRotation_first h₁ h₁₂, Prod.norm_def, Prod.norm_def] at h
    simp only [norm_zero, h₁, h₂, max_eq_left zero_le_one, mul_one] at h
    exact h

theorem norm_rotationSum (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    ‖rotationSum W e₁ e₂‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_) ?_
  · rw [one_mul, rotationSum_apply, WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1 z,
      WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, add_zero]
    exact (norm_planeRotation_apply_le h₁ h₂ h₁₂ z.fst).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · have h := (rotationSum W e₁ e₂).le_opNorm (WithLp.toLp 1 (e₁, 0))
    rw [rotationSum_apply, WithLp.toLp_fst, planeRotation_first h₁ h₁₂,
      WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1] at h
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, h₁, h₂, add_zero, mul_one] at h
    exact h

theorem numericalRadius_rotationSup (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    numericalRadius (rotationSup W e₁ e₂) = 0 := by
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f h => ?_) (numericalRadius_nonneg _)
  have hx : max ‖x.1‖ ‖x.2‖ = 1 := by
    rw [← Prod.norm_def]
    exact h.1
  have hx₁ : ‖x.1‖ ≤ 1 := hx ▸ le_max_left _ _
  have hx₂ : ‖x.2‖ ≤ 1 := hx ▸ le_max_right _ _
  have h0 : f (rotationSup W e₁ e₂ x) = 0 := by
    refine normingPair_apply_eq_zero_of_perturb h fun s => ?_
    have hv : x + s • rotationSup W e₁ e₂ x = (x.1 + s • planeRotation e₁ e₂ x.1, x.2) := by
      ext <;> simp [rotationSup_apply]
    rw [hv, Prod.norm_def]
    have hb := norm_add_smul_planeRotation_le h₁ h₂ h₁₂ hx₁ s
    exact max_le (by linarith) (by nlinarith [sq_nonneg s])
  rw [h0, abs_zero]

theorem numericalRadius_rotationSum (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    numericalRadius (rotationSum W e₁ e₂) = 0 := by
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f h => ?_) (numericalRadius_nonneg _)
  have hx : ‖x.fst‖ + ‖x.snd‖ = 1 := by
    rw [← WithLp.prod_norm_eq_of_L1]
    exact h.1
  have hx₁ : ‖x.fst‖ ≤ 1 := by linarith [norm_nonneg x.snd]
  have h0 : f (rotationSum W e₁ e₂ x) = 0 := by
    refine normingPair_apply_eq_zero_of_perturb h fun s => ?_
    have e1 : (x + s • rotationSum W e₁ e₂ x).fst = x.fst + s • planeRotation e₁ e₂ x.fst :=
      rfl
    have e2 : (x + s • rotationSum W e₁ e₂ x).snd = x.snd := by
      change x.snd + s • (0 : W) = x.snd
      rw [smul_zero, add_zero]
    rw [WithLp.prod_norm_eq_of_L1, e1, e2]
    have hb := norm_add_smul_planeRotation_le h₁ h₂ h₁₂ hx₁ s
    linarith
  rw [h0, abs_zero]

end Sums

section Index

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Lemma lem:index-zero, sup sum: `n(H ⊕∞ W) = 0`. -/
theorem numericalIndex_sup_eq_zero (hdim : 2 ≤ Module.rank ℝ H) :
    numericalIndex (H × W) = 0 := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  have hle := numericalIndex_le (X := H × W) (T := rotationSup W e₁ e₂)
    (norm_rotationSup h₁ h₂ h₁₂)
  rw [numericalRadius_rotationSup h₁ h₂ h₁₂] at hle
  exact le_antisymm hle (numericalIndex_nonneg _)

/-- Lemma lem:index-zero, sum norm: `n(H ⊕₁ W) = 0`. -/
theorem numericalIndex_sum_eq_zero (hdim : 2 ≤ Module.rank ℝ H) :
    numericalIndex (WithLp 1 (H × W)) = 0 := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  have hle := numericalIndex_le (X := WithLp 1 (H × W)) (T := rotationSum W e₁ e₂)
    (norm_rotationSum h₁ h₂ h₁₂)
  rw [numericalRadius_rotationSum h₁ h₂ h₁₂] at hle
  exact le_antisymm hle (numericalIndex_nonneg _)

end Index

end SecondNumericalIndexOfRealHilbertSupAndS.Index
