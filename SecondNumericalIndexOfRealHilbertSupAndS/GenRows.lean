/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.GenBlocks

/-!
# The Hilbert row and the Hilbert column (Lemma lem:hilbert-row)

Let `H` be a real Hilbert space of rank at least two, `A` an operator on `H` and
`F` any real normed space.

* **Row.** If `|⟪v, A v⟫ + ⟪v, B y⟫| ≤ V` for unit `v` and `‖y‖ ≤ 1`, with
  `B : F → H`, then `‖(A − K₀) x + B y‖ ≤ √(343/243) V` on the unit balls, where
  `K₀` is the skew part of `A`.
* **Column.** If `|⟪v, A v⟫ + ψ (B v)| ≤ V` for unit `v` and every functional
  `ψ` of norm at most one, with `B : H → F`, then
  `‖(A − K₀) u‖ + ‖B u‖ ≤ √(343/243) V` at unit `u`.

Both follow from the planar reduction of the pair proofs, with the plane
spanned by two vectors of `H`; the cross block only enters through one
functional on `H`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

namespace Gen

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Hilbert row: the row `[A − K₀  B]` of a sup sum. -/
theorem hilbert_row (hdim : 2 ≤ Module.rank ℝ H) (A : H →L[ℝ] H) (B : F →L[ℝ] H) {V : ℝ}
    (hV0 : 0 ≤ V)
    (hV : ∀ y : F, ‖y‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 → |⟪v, A v⟫_ℝ + ⟪v, B y⟫_ℝ| ≤ V)
    {x : H} {y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖A x - skewPart A x + B y‖ ≤ Real.sqrt (343 / 243) * V := by
  have hC : 0 ≤ Real.sqrt (343 / 243) * V := mul_nonneg (Real.sqrt_nonneg _) hV0
  refine norm_le_of_inner_le hC fun w hw => ?_
  have hr := planar_reduction planarBound hdim A (innerSL ℝ (B y))
    (fun v hv => by rw [innerSL_apply_apply, real_inner_comm v (B y)]; exact hV y hy v hv) hw hx
  rw [innerSL_apply_apply, real_inner_comm w (B y)] at hr
  have hs := inner_sub_skewPart A w x
  rw [sub_apply, inner_sub_right] at hs
  have he : ⟪w, A x - skewPart A x + B y⟫_ℝ =
      ⟪w, A x⟫_ℝ - ⟪w, skewPart A x⟫_ℝ + ⟪w, B y⟫_ℝ := by
    rw [inner_add_right, inner_sub_right]
  rw [he, hs]
  exact (le_abs_self _).trans hr

/-- The Hilbert column: the column `[A − K₀; B]` of a sum. -/
theorem hilbert_col (hdim : 2 ≤ Module.rank ℝ H) (A : H →L[ℝ] H) (B : H →L[ℝ] F) {V : ℝ}
    (hV : ∀ ψ : F →L[ℝ] ℝ, ‖ψ‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 → |⟪v, A v⟫_ℝ + ψ (B v)| ≤ V)
    {u : H} (hu : ‖u‖ = 1) :
    ‖A u - skewPart A u‖ + ‖B u‖ ≤ Real.sqrt (343 / 243) * V := by
  obtain ⟨ψ, hψ, hψu⟩ := exists_dual_vector'' ℝ (B u)
  have hψu' : ψ (B u) = ‖B u‖ := by simpa using hψu
  have hr := planar_reduction planarBound hdim A (ψ.comp B) (fun v hv => hV ψ hψ v hv) hu
    (norm_normalize_le (A u - skewPart A u))
  rw [ContinuousLinearMap.comp_apply, hψu'] at hr
  have hs := inner_sub_skewPart A (‖A u - skewPart A u‖⁻¹ • (A u - skewPart A u)) u
  rw [sub_apply, inner_normalize_self] at hs
  linarith [(abs_le.mp hr).2]

/-- `c · √(343/243) = 1` for `c = √(243/343)`. -/
theorem sqrt_index_mul_ratio : Real.sqrt (243 / 343) * Real.sqrt (343 / 243) = 1 := by
  rw [← sqrt_ratio_inv, inv_mul_cancel₀ sqrt_ratio_pos.ne']

/-- A bound `‖r‖ ≤ √(343/243) V` is `c ‖r‖ ≤ V`. -/
theorem index_mul_le_of_le {r V : ℝ} (h : r ≤ Real.sqrt (343 / 243) * V) :
    Real.sqrt (243 / 343) * r ≤ V := by
  calc Real.sqrt (243 / 343) * r ≤ Real.sqrt (243 / 343) * (Real.sqrt (343 / 243) * V) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = V := by rw [← mul_assoc, sqrt_index_mul_ratio, one_mul]

end Gen

end SecondNumericalIndexOfRealHilbertSupAndS
