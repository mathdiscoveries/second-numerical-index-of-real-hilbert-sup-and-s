/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.GenSup

/-!
# The sum `H ⊕₁ W`

* `n′(H ⊕₁ W) ≤ n(W)` when `n(W) > 0`, through `diag(0, R)`;
* the lower bound `min {c, n(W)} q(T) ≤ v(T)` when `n(W) > 0`, from the Hilbert
  column for the first column and folding for the second;
* the lower bound `c q(T) ≤ v(T)` when `W` is a Hilbert space of rank at least
  two, from the Hilbert column for both columns.

Hence thm:sum-pos and thm:sum-hilb.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

namespace GenSum

section Upper

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_diag1_zero_le {R : W →L[ℝ] W} (hR : ‖R‖ = 1) :
    ‖diag1 (0 : Y →L[ℝ] Y) R‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [norm1, diag1_fst, diag1_snd, zero_apply, norm_zero, zero_add, one_mul, norm1 z]
  calc ‖R z.snd‖ ≤ ‖R‖ * ‖z.snd‖ := R.le_opNorm z.snd
    _ = ‖z.snd‖ := by rw [hR, one_mul]
    _ ≤ ‖z.fst‖ + ‖z.snd‖ := le_add_of_nonneg_left (norm_nonneg _)

/-- With `n(W) > 0`, the operator `diag(0, R)` on the sum has quotient norm
`‖R‖ = 1`. -/
theorem quotientNorm_diag1_zero (hW : 0 < numericalIndex W) {R : W →L[ℝ] W} (hR : ‖R‖ = 1) :
    quotientNorm (diag1 (0 : Y →L[ℝ] Y) R) = 1 := by
  refine le_antisymm ?_ (le_quotientNorm fun K hK => ?_)
  · calc quotientNorm (diag1 (0 : Y →L[ℝ] Y) R) ≤ ‖diag1 (0 : Y →L[ℝ] Y) R - 0‖ :=
          quotientNorm_le numericalRadius_zero'
      _ ≤ 1 := by
          rw [sub_zero]
          exact norm_diag1_zero_le hR
  · have hK22 : numericalRadius (a22 K) = 0 := by
      refine le_antisymm (numericalRadius_le_of le_rfl fun w ψ h => ?_)
        (numericalRadius_nonneg _)
      have h1 := le_numericalRadius K
        (isNormingPair_col2 h (show ‖(0 : Y →L[ℝ] ℝ)‖ ≤ 1 by rw [norm_zero]; exact zero_le_one))
      rwa [hK, testCol_apply, inr1_fst, inr1_snd, zero_apply, zero_add] at h1
    have hz : a22 K = 0 := Gen.eq_zero_of_numericalRadius_eq_zero hW hK22
    rw [← hR]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun w hw => ?_
    have e : ((diag1 (0 : Y →L[ℝ] Y) R - K) (inr1 w)).snd = R w := by
      rw [sub_apply, WithLp.sub_snd, diag1_snd, inr1_snd K w, hz, zero_apply, sub_zero]
      rfl
    calc ‖R w‖ = ‖((diag1 (0 : Y →L[ℝ] Y) R - K) (inr1 w)).snd‖ := by rw [e]
      _ ≤ ‖(diag1 (0 : Y →L[ℝ] Y) R - K) (inr1 w)‖ := by
          rw [norm1 ((diag1 (0 : Y →L[ℝ] Y) R - K) (inr1 w))]
          exact le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ ‖diag1 (0 : Y →L[ℝ] Y) R - K‖ * ‖(inr1 w : WithLp 1 (Y × W))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖diag1 (0 : Y →L[ℝ] Y) R - K‖ := by rw [norm_inr1, hw, mul_one]

/-- `n′(Y ⊕₁ W) ≤ n(W)` when `n(W) > 0`. -/
theorem secondNumericalIndex_le_numericalIndex [Nontrivial W] (hW : 0 < numericalIndex W) :
    secondNumericalIndex (WithLp 1 (Y × W)) ≤ numericalIndex W := by
  have hgoal : secondNumericalIndex (WithLp 1 (Y × W)) ≤
      sInf {a : ℝ | ∃ T : W →L[ℝ] W, ‖T‖ = 1 ∧ a = numericalRadius T} := by
    refine le_csInf ⟨_, ContinuousLinearMap.id ℝ W, ContinuousLinearMap.norm_id, rfl⟩ ?_
    rintro a ⟨R, hR, rfl⟩
    calc secondNumericalIndex (WithLp 1 (Y × W)) ≤ numericalRadius (diag1 (0 : Y →L[ℝ] Y) R) :=
          secondNumericalIndex_le (quotientNorm_diag1_zero hW hR)
      _ ≤ max (numericalRadius (0 : Y →L[ℝ] Y)) (numericalRadius R) :=
          numericalRadius_diag1_le 0 R
      _ = numericalRadius R := by
          rw [numericalRadius_zero', max_eq_right (numericalRadius_nonneg R)]
  exact hgoal

end Upper

section Lower

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The first column, through the Hilbert column. -/
theorem col_fst [NormedAddCommGroup W] [NormedSpace ℝ W] (hdim : 2 ≤ Module.rank ℝ H)
    (T : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W)) {u : H} (hu : ‖u‖ = 1) :
    Real.sqrt (243 / 343) * (‖a11 T u - skewPart (a11 T) u‖ + ‖a21 T u‖) ≤
      numericalRadius T := by
  have hV : ∀ ψ : W →L[ℝ] ℝ, ‖ψ‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 →
      |⟪v, a11 T v⟫_ℝ + ψ (a21 T v)| ≤ numericalRadius T := by
    intro ψ hψ v hv
    have h := le_numericalRadius T (isNormingPair_col (Gen.isNormingPair_inner hv) hψ)
    rwa [testCol_apply, inl1_fst, inl1_snd, innerSL_apply_apply] at h
  exact Gen.index_mul_le_of_le (Gen.hilbert_col hdim (a11 T) (a21 T) hV hu)

omit [CompleteSpace H] in
/-- The second column for a Hilbert `W` of rank at least two. -/
theorem col_snd [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (hdimW : 2 ≤ Module.rank ℝ W) (T : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W)) {w : W}
    (hw : ‖w‖ = 1) :
    Real.sqrt (243 / 343) * (‖a12 T w‖ + ‖a22 T w - skewPart (a22 T) w‖) ≤
      numericalRadius T := by
  have hV : ∀ ψ : H →L[ℝ] ℝ, ‖ψ‖ ≤ 1 → ∀ v : W, ‖v‖ = 1 →
      |⟪v, a22 T v⟫_ℝ + ψ (a12 T v)| ≤ numericalRadius T := by
    intro ψ hψ v hv
    have h := le_numericalRadius T (isNormingPair_col2 (Gen.isNormingPair_inner hv) hψ)
    rwa [testCol_apply, inr1_fst, inr1_snd, innerSL_apply_apply, add_comm] at h
  rw [add_comm]
  exact Gen.index_mul_le_of_le (Gen.hilbert_col hdimW (a22 T) (a12 T) hV hw)

/-- `min {c, n(W)} q(T) ≤ v(T)` on `H ⊕₁ W` when `n(W) > 0`. -/
theorem lower_of_numericalIndex_pos [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hdim : 2 ≤ Module.rank ℝ H) (hW : 0 < numericalIndex W)
    (T : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W)) :
    min (Real.sqrt (243 / 343)) (numericalIndex W) * quotientNorm T ≤ numericalRadius T := by
  have hc : 0 < Real.sqrt (243 / 343) := Real.sqrt_pos.mpr (by norm_num)
  refine mul_quotientNorm_le (Gen.numericalRadius_skewPart (a11 T)) numericalRadius_zero'
    (lt_min hc hW) (numericalRadius_nonneg T) (fun u hu => ?_) (fun w hw => ?_)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (col_fst hdim T hu)
  · rw [zero_apply, sub_zero]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (fold_col T hw)

/-- `c q(T) ≤ v(T)` on `H ⊕₁ W` for a Hilbert `W` of rank at least two. -/
theorem lower_of_hilbert [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (hdim : 2 ≤ Module.rank ℝ H) (hdimW : 2 ≤ Module.rank ℝ W)
    (T : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W)) :
    Real.sqrt (243 / 343) * quotientNorm T ≤ numericalRadius T :=
  mul_quotientNorm_le (Gen.numericalRadius_skewPart (a11 T)) (Gen.numericalRadius_skewPart (a22 T))
    (Real.sqrt_pos.mpr (by norm_num)) (numericalRadius_nonneg T)
    (fun _ hu => col_fst hdim T hu) (fun _ hw => col_snd hdimW T hw)

omit [CompleteSpace H] in
/-- Some operator on `H ⊕₁ W` has quotient norm one. -/
theorem exists_quotientNorm_eq_one [NormedAddCommGroup W] [NormedSpace ℝ W] [Nontrivial W]
    (hdim : 2 ≤ Module.rank ℝ H) :
    ∃ T : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W), quotientNorm T = 1 := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  obtain ⟨w₁, φ, hw₁, hφ, hφw⟩ := Gen.exists_unit_norming (W := W)
  exact ⟨_, quotientNorm_witnessSumW h₁ h₂ h₁₂ hw₁ hφ hφw⟩

end Lower

end GenSum

open GenSum in
/-- Theorem thm:sum-pos: if `n(W) > 0` then `n′(H ⊕₁ W) = min {c, n(W)}`. -/
theorem secondNumericalIndex_sum_of_numericalIndex_pos_gen (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Nontrivial W] (hdim : 2 ≤ Module.rank ℝ H)
    (hW : 0 < numericalIndex W) :
    secondNumericalIndex (WithLp 1 (H × W)) = min (Real.sqrt (243 / 343)) (numericalIndex W) :=
  le_antisymm
    (le_min (secondNumericalIndex_sum_le_gen H W hdim) (secondNumericalIndex_le_numericalIndex hW))
    (Gen.le_secondNumericalIndex_of (exists_quotientNorm_eq_one hdim)
      (lower_of_numericalIndex_pos hdim hW))

open GenSum in
/-- Theorem thm:sum-hilb: `n′(H ⊕₁ W) = c` for a real Hilbert space `W ≠ 0`. -/
theorem secondNumericalIndex_sum_hilbert_gen (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W] (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × W)) = Real.sqrt (243 / 343) := by
  by_cases hW2 : 2 ≤ Module.rank ℝ W
  · exact le_antisymm (secondNumericalIndex_sum_le_gen H W hdim)
      (Gen.le_secondNumericalIndex_of (exists_quotientNorm_eq_one hdim)
        (lower_of_hilbert hdim hW2))
  · have h1 := Gen.one_le_numericalIndex_of_finrank (Gen.finrank_eq_one_of_not_two_le hW2)
    have hc : Real.sqrt (243 / 343) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    rw [secondNumericalIndex_sum_of_numericalIndex_pos_gen H W hdim (by linarith),
      min_eq_left (hc.trans h1)]

end SecondNumericalIndexOfRealHilbertSupAndS
