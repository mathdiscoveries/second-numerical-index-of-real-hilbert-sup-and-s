/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The dual of a sup sum

For real normed spaces `A` and `B`, a functional `φ` on `A ⊕∞ B` has
`‖φ‖ = ‖φ ∘ inl‖ + ‖φ ∘ inr‖`. With the Riesz map `H ≃ H*` of a real Hilbert
space `H` this gives the linear isometric equivalence
`(H ⊕∞ W)* ≃ H ⊕₁ W*`, `φ ↦ (y, φ ∘ inr)` with `⟪y, ·⟫ = φ ∘ inl`; the pairing
is `(y, w*)(x, w) = ⟪y, x⟫ + w*(w)`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS.Index

open scoped InnerProductSpace

section ProdDual

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem prod_dual_apply (φ : StrongDual ℝ (A × B)) (a : A) (b : B) :
    φ (a, b) = φ.comp (ContinuousLinearMap.inl ℝ A B) a +
      φ.comp (ContinuousLinearMap.inr ℝ A B) b := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,
    zero_add]

/-- The dual norm of the sup sum is the sum of the dual norms. -/
theorem norm_prod_dual (φ : StrongDual ℝ (A × B)) :
    ‖φ‖ = ‖φ.comp (ContinuousLinearMap.inl ℝ A B)‖ +
      ‖φ.comp (ContinuousLinearMap.inr ℝ A B)‖ := by
  set φ₁ := φ.comp (ContinuousLinearMap.inl ℝ A B)
  set φ₂ := φ.comp (ContinuousLinearMap.inr ℝ A B)
  have hball : ∀ (a : A) (b : B), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |φ (a, b)| ≤ ‖φ‖ := by
    intro a b ha hb
    have hab : ‖((a, b) : A × B)‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le ha hb
    have h := φ.le_opNorm (a, b)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hab)
  have key : ∀ (a : A) (b : B), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |φ₁ a| + |φ₂ b| ≤ ‖φ‖ := by
    intro a b ha hb
    have h1 := hball a b ha hb
    have h2 := hball a (-b) ha (by rwa [norm_neg])
    rw [prod_dual_apply] at h1 h2
    rw [map_neg] at h2
    obtain ⟨h1l, h1r⟩ := abs_le.mp h1
    obtain ⟨h2l, h2r⟩ := abs_le.mp h2
    rcases abs_cases (φ₁ a) with ⟨hu, -⟩ | ⟨hu, -⟩ <;>
      rcases abs_cases (φ₂ b) with ⟨hv, -⟩ | ⟨hv, -⟩ <;>
      rw [hu, hv] <;> linarith
  refine le_antisymm (φ.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun z => ?_) ?_
  · rw [show φ z = φ₁ z.1 + φ₂ z.2 from prod_dual_apply φ z.1 z.2, Real.norm_eq_abs]
    have h₁ := φ₁.le_opNorm z.1
    have h₂ := φ₂.le_opNorm z.2
    rw [Real.norm_eq_abs] at h₁ h₂
    have n₁ : ‖φ₁‖ * ‖z.1‖ ≤ ‖φ₁‖ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _)
    have n₂ : ‖φ₂‖ * ‖z.2‖ ≤ ‖φ₂‖ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _)
    calc |φ₁ z.1 + φ₂ z.2| ≤ |φ₁ z.1| + |φ₂ z.2| := abs_add_le _ _
      _ ≤ (‖φ₁‖ + ‖φ₂‖) * ‖z‖ := by linarith
  · have hA : ∀ b : B, ‖b‖ ≤ 1 → ‖φ₁‖ ≤ ‖φ‖ - |φ₂ b| := by
      intro b hb
      have h0 : 0 ≤ ‖φ‖ - |φ₂ b| := by
        have := key 0 b (by rw [norm_zero]; exact zero_le_one) hb
        rw [map_zero, abs_zero, zero_add] at this
        linarith
      refine ContinuousLinearMap.opNorm_le_of_unit_norm h0 fun a ha => ?_
      rw [Real.norm_eq_abs]
      linarith [key a b ha.le hb]
    have hB0 : 0 ≤ ‖φ‖ - ‖φ₁‖ := by
      have := hA 0 (by rw [norm_zero]; exact zero_le_one)
      rw [map_zero, abs_zero, sub_zero] at this
      linarith
    have hB : ‖φ₂‖ ≤ ‖φ‖ - ‖φ₁‖ := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm hB0 fun b hb => ?_
      rw [Real.norm_eq_abs]
      linarith [hA b hb.le]
    linarith

end ProdDual

section Riesz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (H W) in
/-- The duality `(H ⊕∞ W)* ≃ H ⊕₁ W*` for a real Hilbert space `H`, through the
Riesz map on the first coordinate. -/
def dualSupEquiv : StrongDual ℝ (H × W) ≃ₗᵢ[ℝ] WithLp 1 (H × StrongDual ℝ W) where
  toFun φ := WithLp.toLp 1
    ((InnerProductSpace.toDual ℝ H).symm (φ.comp (ContinuousLinearMap.inl ℝ H W)),
      φ.comp (ContinuousLinearMap.inr ℝ H W))
  invFun p := (innerSL ℝ p.fst).comp (ContinuousLinearMap.fst ℝ H W) +
    p.snd.comp (ContinuousLinearMap.snd ℝ H W)
  map_add' φ ψ := by
    simp only [ContinuousLinearMap.add_comp, map_add]
    rfl
  map_smul' c φ := by
    simp only [ContinuousLinearMap.smul_comp, LinearIsometryEquiv.map_smulₛₗ,
      RingHom.id_apply, starRingEnd_apply, star_trivial]
    rfl
  left_inv φ := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    exact (prod_dual_apply φ z.1 z.2).symm
  right_inv p := by
    have h1 : ((innerSL ℝ p.fst).comp (ContinuousLinearMap.fst ℝ H W) +
        p.snd.comp (ContinuousLinearMap.snd ℝ H W)).comp (ContinuousLinearMap.inl ℝ H W) =
        InnerProductSpace.toDual ℝ H p.fst := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp
    have h2 : ((innerSL ℝ p.fst).comp (ContinuousLinearMap.fst ℝ H W) +
        p.snd.comp (ContinuousLinearMap.snd ℝ H W)).comp (ContinuousLinearMap.inr ℝ H W) =
        p.snd := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp
    change WithLp.toLp 1 ((InnerProductSpace.toDual ℝ H).symm (_ : StrongDual ℝ H), _) = p
    rw [h1, h2, LinearIsometryEquiv.symm_apply_apply]
    rfl
  norm_map' φ := by
    change ‖WithLp.toLp 1 ((InnerProductSpace.toDual ℝ H).symm
      (φ.comp (ContinuousLinearMap.inl ℝ H W)), φ.comp (ContinuousLinearMap.inr ℝ H W))‖ = ‖φ‖
    rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd,
      LinearIsometryEquiv.norm_map, norm_prod_dual]

theorem dualSupEquiv_symm_apply (p : WithLp 1 (H × StrongDual ℝ W)) (x : H) (w : W) :
    (dualSupEquiv H W).symm p (x, w) = ⟪p.fst, x⟫_ℝ + p.snd w := rfl

end Riesz

end SecondNumericalIndexOfRealHilbertSupAndS.Index
