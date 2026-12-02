/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.GenRows
public import SecondNumericalIndexOfRealHilbertSupAndS.GenFold

/-!
# The sup sum `H ⊕∞ W`

* `n′(H ⊕∞ W) ≤ n(W)` when `n(W) > 0`, through `diag(0, R)` (KLMM16,
  Proposition 5.1);
* the lower bound `min {c, n(W)} q(T) ≤ v(T)` when `n(W) > 0`, from the Hilbert
  row for the first row and folding for the second;
* the lower bound `c q(T) ≤ v(T)` when `W` is a Hilbert space of rank at least
  two, from the Hilbert row for both rows.

Hence thm:sup-pos and thm:sup-hilb; a one-dimensional `W` has `n(W) ≥ 1 > c`
and goes through thm:sup-pos.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

namespace GenSup

section Upper

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_diag_zero_le {R : W →L[ℝ] W} (hR : ‖R‖ = 1) :
    ‖diag (0 : Y →L[ℝ] Y) R‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [diag_apply, Prod.norm_def, zero_apply, norm_zero, one_mul]
  refine max_le (norm_nonneg z) ?_
  calc ‖R z.2‖ ≤ ‖R‖ * ‖z.2‖ := R.le_opNorm z.2
    _ = ‖z.2‖ := by rw [hR, one_mul]
    _ ≤ ‖z‖ := norm_snd_le z

/-- With `n(W) > 0`, the operator `diag(0, R)` has quotient norm `‖R‖ = 1`. -/
theorem quotientNorm_diag_zero (hW : 0 < numericalIndex W) {R : W →L[ℝ] W} (hR : ‖R‖ = 1) :
    quotientNorm (diag (0 : Y →L[ℝ] Y) R) = 1 := by
  refine le_antisymm ?_ (le_quotientNorm fun K hK => ?_)
  · calc quotientNorm (diag (0 : Y →L[ℝ] Y) R) ≤ ‖diag (0 : Y →L[ℝ] Y) R - 0‖ :=
          quotientNorm_le numericalRadius_zero'
      _ ≤ 1 := by
          rw [sub_zero]
          exact norm_diag_zero_le hR
  · have hK22 : numericalRadius (b22 K) = 0 := by
      refine le_antisymm (numericalRadius_le_of le_rfl fun w ψ h => ?_)
        (numericalRadius_nonneg _)
      have h1 := le_numericalRadius K
        (isNormingPair_liftSnd h (show ‖(0 : Y)‖ ≤ 1 by rw [norm_zero]; exact zero_le_one))
      rwa [hK, liftSnd_apply, apply_snd, map_zero, zero_add] at h1
    have hz : b22 K = 0 := Gen.eq_zero_of_numericalRadius_eq_zero hW hK22
    rw [← hR]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun w hw => ?_
    have e : ((diag (0 : Y →L[ℝ] Y) R - K) (0, w)).2 = R w := by
      rw [sub_apply, Prod.snd_sub, apply_snd K 0 w, hz, map_zero, zero_add, zero_apply, sub_zero]
      rfl
    calc ‖R w‖ = ‖((diag (0 : Y →L[ℝ] Y) R - K) (0, w)).2‖ := by rw [e]
      _ ≤ ‖(diag (0 : Y →L[ℝ] Y) R - K) (0, w)‖ := norm_snd_le _
      _ ≤ ‖diag (0 : Y →L[ℝ] Y) R - K‖ * ‖((0, w) : Y × W)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖diag (0 : Y →L[ℝ] Y) R - K‖ := by
          rw [Prod.norm_mk, norm_zero, hw, max_eq_right zero_le_one, mul_one]

/-- `n′(Y ⊕∞ W) ≤ n(W)` when `n(W) > 0` (KLMM16, Proposition 5.1). -/
theorem secondNumericalIndex_le_numericalIndex [Nontrivial W] (hW : 0 < numericalIndex W) :
    secondNumericalIndex (Y × W) ≤ numericalIndex W := by
  have hgoal : secondNumericalIndex (Y × W) ≤
      sInf {a : ℝ | ∃ T : W →L[ℝ] W, ‖T‖ = 1 ∧ a = numericalRadius T} := by
    refine le_csInf ⟨_, ContinuousLinearMap.id ℝ W, ContinuousLinearMap.norm_id, rfl⟩ ?_
    rintro a ⟨R, hR, rfl⟩
    calc secondNumericalIndex (Y × W) ≤ numericalRadius (diag (0 : Y →L[ℝ] Y) R) :=
          secondNumericalIndex_le (quotientNorm_diag_zero hW hR)
      _ ≤ max (numericalRadius (0 : Y →L[ℝ] Y)) (numericalRadius R) :=
          numericalRadius_diag_le 0 R
      _ = numericalRadius R := by
          rw [numericalRadius_zero', max_eq_right (numericalRadius_nonneg R)]
  exact hgoal

end Upper

section Lower

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The first row, through the Hilbert row: `c ‖[T₁₁ − K₀  T₁₂]‖ ≤ v(T)`. -/
theorem row_fst [NormedAddCommGroup W] [NormedSpace ℝ W] (hdim : 2 ≤ Module.rank ℝ H)
    (T : H × W →L[ℝ] H × W) {x : H} {y : W} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Real.sqrt (243 / 343) * ‖b11 T x - skewPart (b11 T) x + b12 T y‖ ≤ numericalRadius T := by
  have hV : ∀ y : W, ‖y‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 →
      |⟪v, b11 T v⟫_ℝ + ⟪v, b12 T y⟫_ℝ| ≤ numericalRadius T := by
    intro y hy v hv
    have h := le_numericalRadius T (isNormingPair_liftFst (Gen.isNormingPair_inner hv) hy)
    rwa [liftFst_apply, apply_fst, innerSL_apply_apply, inner_add_right] at h
  exact Gen.index_mul_le_of_le
    (Gen.hilbert_row hdim (b11 T) (b12 T) (numericalRadius_nonneg T) hV hx hy)

omit [CompleteSpace H] in
/-- The second row for a Hilbert `W` of rank at least two. -/
theorem row_snd [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (hdimW : 2 ≤ Module.rank ℝ W) (T : H × W →L[ℝ] H × W) {x : H} {y : W} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) :
    Real.sqrt (243 / 343) * ‖b21 T x + b22 T y - skewPart (b22 T) y‖ ≤ numericalRadius T := by
  have hV : ∀ x : H, ‖x‖ ≤ 1 → ∀ v : W, ‖v‖ = 1 →
      |⟪v, b22 T v⟫_ℝ + ⟪v, b21 T x⟫_ℝ| ≤ numericalRadius T := by
    intro x hx v hv
    have h := le_numericalRadius T (isNormingPair_liftSnd (Gen.isNormingPair_inner hv) hx)
    rwa [liftSnd_apply, apply_snd, innerSL_apply_apply, inner_add_right, add_comm] at h
  have h := Gen.hilbert_row hdimW (b22 T) (b21 T) (numericalRadius_nonneg T) hV hy hx
  have he : b21 T x + b22 T y - skewPart (b22 T) y = b22 T y - skewPart (b22 T) y + b21 T x := by
    abel
  rw [he]
  exact Gen.index_mul_le_of_le h

/-- `min {c, n(W)} q(T) ≤ v(T)` on `H ⊕∞ W` when `n(W) > 0`. -/
theorem lower_of_numericalIndex_pos [NormedAddCommGroup W] [NormedSpace ℝ W] [Nontrivial W]
    (hdim : 2 ≤ Module.rank ℝ H) (hW : 0 < numericalIndex W) (T : H × W →L[ℝ] H × W) :
    min (Real.sqrt (243 / 343)) (numericalIndex W) * quotientNorm T ≤ numericalRadius T := by
  have hc : 0 < Real.sqrt (243 / 343) := Real.sqrt_pos.mpr (by norm_num)
  refine mul_quotientNorm_le (Gen.numericalRadius_skewPart (b11 T)) numericalRadius_zero'
    (lt_min hc hW) (numericalRadius_nonneg T) (fun x y hx hy => ?_) (fun x y hx hy => ?_)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (row_fst hdim T hx hy)
  · rw [zero_apply, sub_zero]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
      (fold_ball T hx hy)

/-- `c q(T) ≤ v(T)` on `H ⊕∞ W` for a Hilbert `W` of rank at least two. -/
theorem lower_of_hilbert [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (hdim : 2 ≤ Module.rank ℝ H) (hdimW : 2 ≤ Module.rank ℝ W) (T : H × W →L[ℝ] H × W) :
    Real.sqrt (243 / 343) * quotientNorm T ≤ numericalRadius T :=
  mul_quotientNorm_le (Gen.numericalRadius_skewPart (b11 T)) (Gen.numericalRadius_skewPart (b22 T))
    (Real.sqrt_pos.mpr (by norm_num)) (numericalRadius_nonneg T)
    (fun _ _ hx hy => row_fst hdim T hx hy) (fun _ _ hx hy => row_snd hdimW T hx hy)

omit [CompleteSpace H] in
/-- Some operator on `H ⊕∞ W` has quotient norm one. -/
theorem exists_quotientNorm_eq_one [NormedAddCommGroup W] [NormedSpace ℝ W] [Nontrivial W]
    (hdim : 2 ≤ Module.rank ℝ H) : ∃ T : H × W →L[ℝ] H × W, quotientNorm T = 1 := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  obtain ⟨w₁, φ, hw₁, hφ, hφw⟩ := Gen.exists_unit_norming (W := W)
  exact ⟨_, quotientNorm_witnessSupW h₁ h₂ h₁₂ hw₁ hφ hφw⟩

end Lower

end GenSup

open GenSup in
/-- Theorem thm:sup-pos: if `n(W) > 0` then `n′(H ⊕∞ W) = min {c, n(W)}`. -/
theorem secondNumericalIndex_sup_of_numericalIndex_pos_gen (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Nontrivial W] (hdim : 2 ≤ Module.rank ℝ H)
    (hW : 0 < numericalIndex W) :
    secondNumericalIndex (H × W) = min (Real.sqrt (243 / 343)) (numericalIndex W) :=
  le_antisymm
    (le_min (secondNumericalIndex_sup_le_gen H W hdim) (secondNumericalIndex_le_numericalIndex hW))
    (Gen.le_secondNumericalIndex_of (exists_quotientNorm_eq_one hdim)
      (lower_of_numericalIndex_pos hdim hW))

open GenSup in
/-- Theorem thm:sup-hilb: `n′(H ⊕∞ W) = c` for a real Hilbert space `W ≠ 0`. -/
theorem secondNumericalIndex_sup_hilbert_gen (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W] (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × W) = Real.sqrt (243 / 343) := by
  by_cases hW2 : 2 ≤ Module.rank ℝ W
  · exact le_antisymm (secondNumericalIndex_sup_le_gen H W hdim)
      (Gen.le_secondNumericalIndex_of (exists_quotientNorm_eq_one hdim)
        (lower_of_hilbert hdim hW2))
  · have h1 := Gen.one_le_numericalIndex_of_finrank (Gen.finrank_eq_one_of_not_two_le hW2)
    have hc : Real.sqrt (243 / 343) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    rw [secondNumericalIndex_sup_of_numericalIndex_pos_gen H W hdim (by linarith),
      min_eq_left (hc.trans h1)]

end SecondNumericalIndexOfRealHilbertSupAndS
