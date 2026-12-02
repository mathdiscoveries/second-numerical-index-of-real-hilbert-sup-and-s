/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.Main
public import SecondNumericalIndexOfRealHilbertSupAndS.CitedE1
public import SecondNumericalIndexOfRealHilbertSupAndS.CitedE2
public import SecondNumericalIndexOfRealHilbertSupAndS.NormingPairs
public import SecondNumericalIndexOfRealHilbertSupAndS.SupportingLemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-! Tests of the Spec definitions: non-vacuity of the headline hypotheses, and
for each definition values it must take and values it must not take. On the
real line all three norms are computed in closed form; on the complex plane,
viewed as a real Hilbert space, multiplication by `i` is a nonzero operator of
numerical radius zero, which the quotient norm must kill. -/

public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

/-! ### Non-vacuity of the headline hypotheses -/

theorem secondNumericalIndex_sup_pair_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : 2 ≤ Module.rank ℝ H), True := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, ?_, trivial⟩
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact le_rfl

theorem secondNumericalIndex_sum_pair_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : 2 ≤ Module.rank ℝ H), True :=
  secondNumericalIndex_sup_pair_nonvacuous

/-- The sum hypotheses are met by `H = ℓ₂²` (rank two) and `W = ℝ`. -/
theorem secondNumericalIndex_sup_le_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : CompleteSpace W) (_ : Nontrivial W) (_ : 2 ≤ Module.rank ℝ H), True := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, ?_, trivial⟩
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact le_rfl

theorem secondNumericalIndex_sum_le_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : CompleteSpace W) (_ : Nontrivial W) (_ : 2 ≤ Module.rank ℝ H), True :=
  secondNumericalIndex_sup_le_nonvacuous

/-- The positive-index hypotheses are met by `H = ℓ₂²` and `W = ℝ`, where
`n(ℝ) = 1`. -/
theorem secondNumericalIndex_sup_of_numericalIndex_pos_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : CompleteSpace W) (_ : Nontrivial W) (_ : 2 ≤ Module.rank ℝ H)
      (_ : 0 < numericalIndex W), True := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, trivial⟩
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact le_rfl
  · rw [Index.numericalIndex_real]
    exact one_pos

theorem secondNumericalIndex_sum_of_numericalIndex_pos_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : CompleteSpace W) (_ : Nontrivial W) (_ : 2 ≤ Module.rank ℝ H)
      (_ : 0 < numericalIndex W), True :=
  secondNumericalIndex_sup_of_numericalIndex_pos_nonvacuous

/-- The Hilbert-sum hypotheses are met by `H = ℓ₂²` and `W = ℝ`. -/
theorem secondNumericalIndex_sup_hilbert_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : CompleteSpace W) (_ : Nontrivial W) (_ : 2 ≤ Module.rank ℝ H), True := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, ?_, trivial⟩
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact le_rfl

theorem secondNumericalIndex_sum_hilbert_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : CompleteSpace W) (_ : Nontrivial W) (_ : 2 ≤ Module.rank ℝ H), True :=
  secondNumericalIndex_sup_hilbert_nonvacuous

/-! ### `IsNormingPair` -/

theorem isNormingPair_real_one : IsNormingPair (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨norm_one, ContinuousLinearMap.norm_id, rfl⟩

theorem not_isNormingPair_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X →L[ℝ] ℝ) : ¬ IsNormingPair (0 : X) f := by
  intro h
  have h1 := h.1
  rw [norm_zero] at h1
  exact zero_ne_one h1

/-- Unit norms with pairing `-1` are not enough. -/
theorem not_isNormingPair_neg :
    ¬ IsNormingPair (-1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h1 : (-1 : ℝ) = 1 := h.2.2
  norm_num at h1

/-- Pairing one is not enough without unit norms. -/
theorem not_isNormingPair_rescaled :
    ¬ IsNormingPair (2 : ℝ) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h1 := h.1
  norm_num at h1

/-! ### `numericalRadius` -/

/-- On the real line the numerical radius is the absolute value of the slope. -/
theorem numericalRadius_real (T : ℝ →L[ℝ] ℝ) : numericalRadius T = |T 1| := by
  refine le_antisymm (numericalRadius_le_of (abs_nonneg _) fun x f h => ?_) ?_
  · have hx : |x| = 1 := h.1
    have hf := f.le_opNorm (T x)
    rw [h.2.1, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hf
    have hT : T x = x * T 1 := by
      have e := T.map_smul x 1
      rwa [smul_eq_mul, smul_eq_mul, mul_one] at e
    rwa [hT, abs_mul, hx, one_mul, ← hT] at hf
  · exact le_numericalRadius T isNormingPair_real_one

/-- A skew operator on a real Hilbert space has numerical radius zero. -/
theorem numericalRadius_of_skew {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hT : ∀ x : H, ⟪x, T x⟫_ℝ = 0) :
    numericalRadius T = 0 := by
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f h => ?_) (numericalRadius_nonneg _)
  obtain ⟨g, hg⟩ := exists_inner_eq f
  have hgx : ⟪g, x⟫_ℝ = 1 := (hg x).trans h.2.2
  have hge : 1 ≤ ‖g‖ := by
    have e := real_inner_le_norm g x
    rwa [hgx, h.1, mul_one] at e
  have hle : ‖g‖ ^ 2 ≤ ‖g‖ := by
    have e := (le_abs_self (f g)).trans (f.le_opNorm g)
    rwa [h.2.1, one_mul, ← hg g, real_inner_self_eq_norm_sq] at e
  have hgn : ‖g‖ = 1 := le_antisymm (by nlinarith) hge
  have e := eq_smul_of_inner_eq_norm h.1.le (hgx.trans hgn.symm)
  rw [hgn, one_smul] at e
  rw [← hg, e, hT, abs_zero]

theorem numericalRadius_id_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] : numericalRadius (ContinuousLinearMap.id ℝ X) ≠ 0 := by
  obtain ⟨x, f, h⟩ := exists_normingPair (X := X)
  have e := le_numericalRadius (ContinuousLinearMap.id ℝ X) h
  rw [ContinuousLinearMap.id_apply, h.2.2, abs_one] at e
  exact fun h0 => absurd (e.trans_eq h0) (by norm_num)

/-! ### `quotientNorm` -/

/-- On the real line no nonzero operator is killed by the quotient. -/
theorem quotientNorm_real (T : ℝ →L[ℝ] ℝ) : quotientNorm T = |T 1| := by
  refine le_antisymm ((quotientNorm_le numericalRadius_zero').trans ?_)
    (le_quotientNorm fun K hK => ?_)
  · rw [sub_zero]
    refine T.opNorm_le_bound (abs_nonneg _) fun y => ?_
    have e := T.map_smul y 1
    rw [smul_eq_mul, smul_eq_mul, mul_one] at e
    rw [e, norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
  · rw [numericalRadius_real, abs_eq_zero] at hK
    have e := (T - K).le_opNorm 1
    rwa [sub_apply, hK, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at e

/-- Multiplication by `i` on the complex plane as a real Hilbert space. -/
theorem quotientNorm_mul_I : quotientNorm (ContinuousLinearMap.mul ℝ ℂ Complex.I) = 0 := by
  have hr : numericalRadius (ContinuousLinearMap.mul ℝ ℂ Complex.I) = 0 := by
    refine numericalRadius_of_skew _ fun z => ?_
    rw [Complex.inner, ContinuousLinearMap.mul_apply']
    simp
    ring
  refine le_antisymm ((quotientNorm_le hr).trans ?_) (le_quotientNorm fun K _ => norm_nonneg _)
  rw [sub_self, norm_zero]

/-- The quotient norm is not the operator norm. -/
theorem quotientNorm_ne_norm_mul_I : quotientNorm (ContinuousLinearMap.mul ℝ ℂ Complex.I) ≠
    ‖ContinuousLinearMap.mul ℝ ℂ Complex.I‖ := by
  rw [quotientNorm_mul_I, ContinuousLinearMap.opNorm_mul_apply, Complex.norm_I]
  exact zero_ne_one

theorem quotientNorm_zero_ne_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    quotientNorm (0 : X →L[ℝ] X) ≠ 1 := by
  have e := quotientNorm_le (T := (0 : X →L[ℝ] X)) numericalRadius_zero'
  rw [sub_zero, norm_zero] at e
  exact fun h => absurd (h ▸ e) (by norm_num)

/-! ### `secondNumericalIndex` -/

/-- The second numerical index of the real line, computed from the definition. -/
theorem secondNumericalIndex_real : secondNumericalIndex ℝ = 1 := by
  have hid : quotientNorm (ContinuousLinearMap.id ℝ ℝ) = 1 := quotientNorm_id
  refine le_antisymm ?_ ?_
  · have e := secondNumericalIndex_le hid
    rwa [numericalRadius_real, ContinuousLinearMap.id_apply, abs_one] at e
  · have e := inv_le_secondNumericalIndex (X := ℝ) (κ := 1) one_pos ⟨_, hid⟩ fun T => by
      rw [quotientNorm_real, numericalRadius_real, one_mul]
    rwa [inv_one] at e

/-- The sup pair of planes in closed form. -/
theorem secondNumericalIndex_plane_sup :
    secondNumericalIndex (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      9 * Real.sqrt 21 / 49 :=
  secondNumericalIndex_plane_pair.1.trans sqrt_index_eq

/-- The upper bound `√3 / 2` of Kim, Lee, Martín and Merí is not attained on the sup pair. -/
theorem secondNumericalIndex_plane_sup_ne :
    secondNumericalIndex (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≠
      Real.sqrt 3 / 2 := by
  rw [secondNumericalIndex_plane_pair.1]
  intro h
  have e := congrArg (fun t : ℝ => t ^ 2) h
  simp only [div_pow] at e
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at e
  norm_num at e

/-- The same wrong constant on the sum pair. -/
theorem secondNumericalIndex_plane_sum_ne :
    secondNumericalIndex (WithLp 1 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ≠
      Real.sqrt 3 / 2 := by
  rw [secondNumericalIndex_plane_pair.2, ← secondNumericalIndex_plane_pair.1]
  exact secondNumericalIndex_plane_sup_ne

/-- The index of the sup pair of planes is not one. -/
theorem secondNumericalIndex_plane_sup_ne_one :
    secondNumericalIndex (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≠ 1 := by
  rw [secondNumericalIndex_plane_pair.1]
  exact ((Real.sqrt_lt' one_pos).mpr (by norm_num)).ne

/-! ### Cited hypotheses of the range and dual corollaries

`secondNumericalIndex_range` takes `TwoDimNumericalIndexValues` and
`ExistsSecondNumericalIndexZero`, and `secondNumericalIndex_dual` takes
`NumericalIndexDualPairs`. These are published existence theorems (DMPW 1970,
Thm 3.6; KLMM 2016, Ex. 3.2 and Ex. 2.6). The first two are now proved in Lean
(`twoDimNumericalIndexValues` in CitedE1, `existsSecondNumericalIndexZero` in
CitedE2), so neither is cited and both binders of the range corollary have a
witness below. The third remains cited, and no `∃ binders, True` receipt is
possible for its binder. The receipts below cover what Lean can check:
* both binders of the range corollary are satisfiable;
* the remaining binders of the dual corollary are satisfiable;
* each cited Prop is not trivially strong: widened past the range the paper
  uses, it is false, since `n(X) ≤ 1` for every `X`;
* the `Nontrivial` guard in `ExistsSecondNumericalIndexZero` is needed: without
  it, the zero space satisfies the Prop through the empty-infimum convention. -/

/-- Both binders of the conditional range corollary are satisfiable: each is a
theorem (DMPW 1970, Thm 3.6, on `(0, c]`; KLMM 2016, Ex. 3.2). -/
theorem secondNumericalIndex_range_nonvacuous :
    ∃ (_ : TwoDimNumericalIndexValues) (_ : ExistsSecondNumericalIndexZero), True :=
  ⟨twoDimNumericalIndexValues, existsSecondNumericalIndexZero, trivial⟩

/-- The order binders of the dual corollary are satisfiable (`s = t = c`). -/
theorem secondNumericalIndex_dual_order_nonvacuous :
    ∃ (s : ℝ) (t : ℝ) (_ : 0 < t) (_ : t ≤ s) (_ : s ≤ √(243 / 343)), True :=
  ⟨√(243 / 343), √(243 / 343), Real.sqrt_pos.2 (by norm_num), le_rfl, le_rfl, trivial⟩

/-- Every real normed space has numerical index at most one: on a nonzero space
the identity has norm one and numerical radius one, and on the zero space the
infimum is over the empty set. -/
theorem numericalIndex_le_one (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    numericalIndex X ≤ 1 := by
  by_cases hX : Nontrivial X
  · have := hX
    have hid : ‖ContinuousLinearMap.id ℝ X‖ = 1 := ContinuousLinearMap.norm_id
    have hv : numericalRadius (ContinuousLinearMap.id ℝ X) ≤ 1 :=
      numericalRadius_le_of zero_le_one fun x f h => by simp [h.2.2]
    unfold numericalIndex
    have hmem : numericalRadius (ContinuousLinearMap.id ℝ X) ∈
        {a : ℝ | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ a = numericalRadius T} := ⟨_, hid, rfl⟩
    refine (csInf_le ?_ hmem).trans hv
    exact ⟨0, by rintro a ⟨T, -, rfl⟩; exact numericalRadius_nonneg T⟩
  · rw [not_nontrivial_iff_subsingleton] at hX
    have hempty : {a : ℝ | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ a = numericalRadius T} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨T, hT, -⟩
      rw [show T = 0 from ContinuousLinearMap.ext fun x => Subsingleton.elim _ _,
        norm_zero] at hT
      norm_num at hT
    unfold numericalIndex
    rw [hempty, Real.sInf_empty]
    norm_num

/-- Ground value of `numericalIndex`: the real line has numerical index one. -/
theorem numericalIndex_real_ground : numericalIndex ℝ = 1 :=
  Index.numericalIndex_real

/-- Planted mutant of `numericalIndex`: the real line does not have index zero
(as a real Hilbert space of dimension two or more would). -/
theorem numericalIndex_real_ne_zero : numericalIndex ℝ ≠ 0 := by
  rw [Index.numericalIndex_real]
  exact one_ne_zero

/-- `TwoDimNumericalIndexValues` widened to `t ≤ 2` is false. -/
theorem twoDimNumericalIndexValues_shape_mutant :
    ¬ (∀ t : ℝ, 0 < t → t ≤ 2 →
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W),
        Module.finrank ℝ W = 2 ∧ numericalIndex W = t) := by
  intro h
  obtain ⟨W, _, _, -, hn⟩ := h 2 (by norm_num) le_rfl
  have := numericalIndex_le_one W
  linarith

/-- `NumericalIndexDualPairs` widened to `s ≤ 2` is false. -/
theorem numericalIndexDualPairs_shape_mutant :
    ¬ (∀ s t : ℝ, 0 < t → t ≤ s → s ≤ 2 →
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W),
        CompleteSpace W ∧ numericalIndex W = s ∧ numericalIndex (StrongDual ℝ W) = t) := by
  intro h
  obtain ⟨W, _, _, -, hs, -⟩ := h 2 2 (by norm_num) le_rfl le_rfl
  have := numericalIndex_le_one W
  linarith

/-- On the zero space the second numerical index is `0`: no operator has
quotient norm one, so the infimum is over the empty set. -/
theorem secondNumericalIndex_of_subsingleton (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Subsingleton X] : secondNumericalIndex X = 0 := by
  have hz : ∀ S : X →L[ℝ] X, S = 0 := fun S =>
    ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
  have hv : ∀ K : X →L[ℝ] X, numericalRadius K = 0 := fun K =>
    le_antisymm (numericalRadius_le_of le_rfl fun x f h => by
      have h1 := h.1
      rw [Subsingleton.elim x 0, norm_zero] at h1
      norm_num at h1) (numericalRadius_nonneg K)
  have hq : ∀ T : X →L[ℝ] X, quotientNorm T = 0 := fun T => by
    unfold quotientNorm
    have hset : {a : ℝ | ∃ K : X →L[ℝ] X, numericalRadius K = 0 ∧ a = ‖T - K‖} = {0} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨K, -, rfl⟩
        rw [hz (T - K), norm_zero]
      · rintro rfl
        exact ⟨0, hv 0, by rw [hz (T - 0), norm_zero]⟩
    rw [hset, csInf_singleton]
  unfold secondNumericalIndex
  have hempty : {a : ℝ | ∃ T : X →L[ℝ] X, quotientNorm T = 1 ∧ a = numericalRadius T} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨T, hT, -⟩
    rw [hq T] at hT
    norm_num at hT
  rw [hempty, Real.sInf_empty]

/-- `ExistsSecondNumericalIndexZero` without its `Nontrivial` guard is met by
the zero space, so the guard is what makes the cited Prop say something. -/
theorem existsSecondNumericalIndexZero_guard_mutant :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ secondNumericalIndex X = 0 :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, secondNumericalIndex_of_subsingleton Unit⟩

/-! ### Non-vacuity witnesses for Supporting Lemmas (Draft 2 Lemmas 14-22) -/

theorem supSum_rows_nonvacuous :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : CompleteSpace Y) (_ : CompleteSpace W) (_ : Nontrivial Y) (_ : Nontrivial W)
      (_ : (Y × W) →L[ℝ] (Y × W)), True :=
  ⟨ℝ, inferInstance, inferInstance, ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 0, trivial⟩

theorem oneSum_cols_nonvacuous :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : CompleteSpace Y) (_ : CompleteSpace W) (_ : Nontrivial Y) (_ : Nontrivial W)
      (_ : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)), True :=
  ⟨ℝ, inferInstance, inferInstance, ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 0, trivial⟩

theorem lieAlgebra_supSum_oneSum_nonvacuous :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : CompleteSpace Y) (_ : CompleteSpace W) (_ : Nontrivial Y) (_ : Nontrivial W), True :=
  ⟨ℝ, inferInstance, inferInstance, ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩

theorem numericalIndex_hilbert_sum_eq_zero_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (_ : ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0), True := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, ?_, trivial⟩
  refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], ?_, ?_, ?_⟩
  · apply norm_eq_one_of_sq
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  · apply norm_eq_one_of_sq
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num

theorem scalar_inequality_nonvacuous :
    ∃ (r : ℝ) (_ : 0 ≤ r) (_ : r ≤ 1), True :=
  ⟨1 / 3, by norm_num, by norm_num, trivial⟩

theorem planar_inequality_nonvacuous :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (_ : ∀ x y : EuclideanSpace ℝ (Fin 2), @inner ℝ _ _ (S x) y = @inner ℝ _ _ x (S y))
      (_ : EuclideanSpace ℝ (Fin 2)), True :=
  ⟨0, fun _ _ => by simp, 0, trivial⟩

theorem hilbert_row_inequality_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : 2 ≤ Module.rank ℝ H) (A S : H →L[ℝ] H)
      (_ : S = (2 : ℝ)⁻¹ • (A + ContinuousLinearMap.adjoint A))
      (Φ : Set (H →L[ℝ] ℝ)) (_ : Φ.Nonempty) (_ : ∀ φ ∈ Φ, -φ ∈ Φ)
      (_ : Bornology.IsBounded Φ), True := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, ?_,
    0, 0, ?_, {0}, Set.singleton_nonempty 0, ?_, Bornology.isBounded_singleton, trivial⟩
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact le_rfl
  · simp
  · intro φ hφ
    rw [Set.mem_singleton_iff] at hφ ⊢
    rw [hφ, neg_zero]

theorem folding_supSum_oneSum_nonvacuous :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : CompleteSpace Y) (_ : CompleteSpace W) (_ : 0 < numericalIndex W), True :=
  ⟨ℝ, inferInstance, inferInstance, ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, Index.numericalIndex_real ▸ one_pos, trivial⟩

theorem witness_supSum_oneSum_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (e₁ e₂ : H) (_ : ‖e₁‖ = 1) (_ : ‖e₂‖ = 1) (_ : @inner ℝ _ _ e₁ e₂ = 0)
      (w₁ : W) (w₁' : W →L[ℝ] ℝ) (_ : IsNormingPair w₁ w₁')
      (T : (H × W) →L[ℝ] (H × W))
      (_ : ∀ (y : H) (w : W), T (y, w) =
        ((7 * @inner ℝ _ _ y e₁) • e₁ - (@inner ℝ _ _ y e₂) • e₂ + (8 * w₁' w) • e₂, 0))
      (T' : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W))
      (_ : ∀ (y : H) (w : W), T' (WithLp.toLp (p := 1) ((y, w) : H × W)) =
        WithLp.toLp (p := 1)
          (((7 * @inner ℝ _ _ y e₁) • e₁ - (@inner ℝ _ _ y e₂) • e₂,
            (8 * @inner ℝ _ _ y e₂) • w₁) : H × W)), True := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e₁ : H := WithLp.toLp 2 ![1, 0]
  let e₂ : H := WithLp.toLp 2 ![0, 1]
  have he₁ : ‖e₁‖ = 1 := by
    apply norm_eq_one_of_sq; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e₁]
  have he₂ : ‖e₂‖ = 1 := by
    apply norm_eq_one_of_sq; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e₂]
  have he₁₂ : @inner ℝ _ _ e₁ e₂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₁, e₂]
  let w₁ : ℝ := 1
  let w₁' : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let Aop : H →L[ℝ] H :=
    (7 : ℝ) • (innerSL ℝ e₁).smulRight e₁ - (innerSL ℝ e₂).smulRight e₂
  let T : (H × ℝ) →L[ℝ] (H × ℝ) :=
    (Aop.comp (ContinuousLinearMap.fst ℝ H ℝ) +
      ((8 : ℝ) • w₁'.comp (ContinuousLinearMap.snd ℝ H ℝ)).smulRight e₂).prod 0
  let T'aux : (H × ℝ) →L[ℝ] (H × ℝ) :=
    (Aop.comp (ContinuousLinearMap.fst ℝ H ℝ)).prod
      (((8 : ℝ) • (innerSL ℝ e₂).comp (ContinuousLinearMap.fst ℝ H ℝ)).smulRight w₁)
  let T' : WithLp 1 (H × ℝ) →L[ℝ] WithLp 1 (H × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ H ℝ).symm.toContinuousLinearMap.comp
      (T'aux.comp (WithLp.prodContinuousLinearEquiv 1 ℝ H ℝ).toContinuousLinearMap)
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance,
    e₁, e₂, he₁, he₂, he₁₂, w₁, w₁', isNormingPair_real_one, T, ?_, T', ?_, trivial⟩
  · intro y w
    apply Prod.ext
    · simp only [T, Aop, ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_smul, smul_eq_mul]
      change (7 * inner ℝ e₁ y) • e₁ - inner ℝ e₂ y • e₂ + (8 * w₁' w) • e₂ = _
      rw [real_inner_comm y e₁, real_inner_comm y e₂]
    · rfl
  · intro y w
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp only [T', T'aux, Aop, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_apply,
        WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
        sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_smul]
      change (7 * inner ℝ e₁ y) • e₁ - inner ℝ e₂ y • e₂ = _
      rw [real_inner_comm y e₁, real_inner_comm y e₂]
    · simp only [T', T'aux, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_apply,
        WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
      change (8 * inner ℝ e₂ y) • w₁ = 8 * inner ℝ y e₂ * w₁
      rw [real_inner_comm y e₂, smul_eq_mul]

/-! ### Ground-value and mutant-killing tests for the 15 new Spec definitions -/

/-- Concrete `2 × 2` test operator `(y, w) ↦ (2 y + 3 w, 5 y + 7 w)` on `ℝ ⊕∞ ℝ`. -/
noncomputable def sanitySupOp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (7 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Concrete `2 × 2` test operator `(y, w) ↦ (2 y + 3 w, 5 y + 7 w)` on `ℝ ⊕₁ ℝ`. -/
noncomputable def sanityOneOp : WithLp 1 (ℝ × ℝ) →L[ℝ] WithLp 1 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    (sanitySupOp.comp (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ ℝ).toContinuousLinearMap)

theorem supBlock11_sanity : supBlock11 sanitySupOp 1 = 2 := by
  change (2 : ℝ) * 1 + 3 * 0 = 2; norm_num

theorem supBlock11_sanity_ne : supBlock11 sanitySupOp 1 ≠ 0 := by
  rw [supBlock11_sanity]; norm_num

theorem supBlock12_sanity : supBlock12 sanitySupOp 1 = 3 := by
  change (2 : ℝ) * 0 + 3 * 1 = 3; norm_num

theorem supBlock12_sanity_ne : supBlock12 sanitySupOp 1 ≠ 5 := by
  rw [supBlock12_sanity]; norm_num

theorem supBlock21_sanity : supBlock21 sanitySupOp 1 = 5 := by
  change (5 : ℝ) * 1 + 7 * 0 = 5; norm_num

theorem supBlock21_sanity_ne : supBlock21 sanitySupOp 1 ≠ 3 := by
  rw [supBlock21_sanity]; norm_num

theorem supBlock22_sanity : supBlock22 sanitySupOp 1 = 7 := by
  change (5 : ℝ) * 0 + 7 * 1 = 7; norm_num

theorem supBlock22_sanity_ne : supBlock22 sanitySupOp 1 ≠ 2 := by
  rw [supBlock22_sanity]; norm_num

theorem oneBlock11_sanity : oneBlock11 sanityOneOp 1 = 2 := by
  change (2 : ℝ) * 1 + 3 * 0 = 2; norm_num

theorem oneBlock11_sanity_ne : oneBlock11 sanityOneOp 1 ≠ 0 := by
  rw [oneBlock11_sanity]; norm_num

theorem oneBlock12_sanity : oneBlock12 sanityOneOp 1 = 3 := by
  change (2 : ℝ) * 0 + 3 * 1 = 3; norm_num

theorem oneBlock12_sanity_ne : oneBlock12 sanityOneOp 1 ≠ 5 := by
  rw [oneBlock12_sanity]; norm_num

theorem oneBlock21_sanity : oneBlock21 sanityOneOp 1 = 5 := by
  change (5 : ℝ) * 1 + 7 * 0 = 5; norm_num

theorem oneBlock21_sanity_ne : oneBlock21 sanityOneOp 1 ≠ 3 := by
  rw [oneBlock21_sanity]; norm_num

theorem oneBlock22_sanity : oneBlock22 sanityOneOp 1 = 7 := by
  change (5 : ℝ) * 0 + 7 * 1 = 7; norm_num

theorem oneBlock22_sanity_ne : oneBlock22 sanityOneOp 1 ≠ 2 := by
  rw [oneBlock22_sanity]; norm_num

theorem isSupDiag_id :
    IsSupDiag (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
  fun _ _ => rfl

theorem not_isSupDiag_sanitySupOp :
    ¬ IsSupDiag sanitySupOp (supBlock11 sanitySupOp) (supBlock22 sanitySupOp) := by
  intro h
  have h01 := congrArg Prod.fst (h 0 1)
  change (2 : ℝ) * 0 + 3 * 1 = 2 * 0 + 3 * 0 at h01
  norm_num at h01

theorem isOneDiag_id :
    IsOneDiag (ContinuousLinearMap.id ℝ (WithLp 1 (ℝ × ℝ)))
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
  fun _ _ => rfl

theorem not_isOneDiag_sanityOneOp :
    ¬ IsOneDiag sanityOneOp
      ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ((7 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h01 := congrArg (fun z => (WithLp.ofLp z).1) (h 0 1)
  change (2 : ℝ) * 0 + 3 * 1 = 2 * 0 at h01
  norm_num at h01

theorem rowRadius_real_id_id :
    rowRadius (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) = 2 := by
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ (by norm_num)
    rintro a ⟨x, f, h, rfl⟩
    rw [ContinuousLinearMap.id_apply, h.2.2, abs_one, ContinuousLinearMap.comp_id, h.2.1]
    norm_num
  · have hbdd : BddAbove {a : ℝ | ∃ (x : ℝ) (f : ℝ →L[ℝ] ℝ), IsNormingPair x f ∧
        a = |f (ContinuousLinearMap.id ℝ ℝ x)| + ‖f.comp (ContinuousLinearMap.id ℝ ℝ)‖} := by
      refine ⟨2, ?_⟩
      rintro a ⟨x, f, h, rfl⟩
      rw [ContinuousLinearMap.id_apply, h.2.2, abs_one, ContinuousLinearMap.comp_id, h.2.1]
      norm_num
    have hmem : (2 : ℝ) ∈ {a : ℝ | ∃ (x : ℝ) (f : ℝ →L[ℝ] ℝ), IsNormingPair x f ∧
        a = |f (ContinuousLinearMap.id ℝ ℝ x)| + ‖f.comp (ContinuousLinearMap.id ℝ ℝ)‖} := by
      refine ⟨1, ContinuousLinearMap.id ℝ ℝ, isNormingPair_real_one, ?_⟩
      rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, abs_one,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.norm_id]
      norm_num
    exact le_csSup hbdd hmem

theorem rowRadius_real_id_id_ne_one :
    rowRadius (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) ≠ 1 := by
  rw [rowRadius_real_id_id]; norm_num

theorem colRadius_real_id_id :
    colRadius (fun x : ℝ => x) (fun x : ℝ => x) = 2 := by
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ (by norm_num)
    rintro a ⟨x, f, h, rfl⟩
    rw [h.2.2, abs_one, h.1]
    norm_num
  · have hbdd : BddAbove {a : ℝ | ∃ (x : ℝ) (f : ℝ →L[ℝ] ℝ), IsNormingPair x f ∧
        a = |f x| + ‖x‖} := by
      refine ⟨2, ?_⟩
      rintro a ⟨x, f, h, rfl⟩
      rw [h.2.2, abs_one, h.1]
      norm_num
    have hmem : (2 : ℝ) ∈ {a : ℝ | ∃ (x : ℝ) (f : ℝ →L[ℝ] ℝ), IsNormingPair x f ∧
        a = |f x| + ‖x‖} :=
      ⟨1, ContinuousLinearMap.id ℝ ℝ, isNormingPair_real_one, by norm_num⟩
    exact le_csSup hbdd hmem

theorem colRadius_real_id_id_ne_one :
    colRadius (fun x : ℝ => x) (fun x : ℝ => x) ≠ 1 := by
  rw [colRadius_real_id_id]; norm_num

theorem colNorm_real_id_id :
    colNorm (fun x : ℝ => x) (fun x : ℝ => x) = 2 := by
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ (by norm_num)
    rintro a ⟨x, hx, rfl⟩
    rw [hx]
    norm_num
  · have hbdd : BddAbove {a : ℝ | ∃ x : ℝ, ‖x‖ = 1 ∧ a = ‖x‖ + ‖x‖} := by
      refine ⟨2, ?_⟩
      rintro a ⟨x, hx, rfl⟩
      rw [hx]; norm_num
    exact le_csSup hbdd ⟨1, norm_one, by norm_num⟩

theorem colNorm_real_id_id_ne_one :
    colNorm (fun x : ℝ => x) (fun x : ℝ => x) ≠ 1 := by
  rw [colNorm_real_id_id]; norm_num

theorem dualSetSup_pair_ground :
    dualSetSup ({ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) 2 = 2 := by
  unfold dualSetSup
  have hset : {a : ℝ | ∃ φ ∈ ({ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ} :
      Set (ℝ →L[ℝ] ℝ)), a = φ 2} = {2, -2} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨φ, rfl | rfl, rfl⟩
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨ContinuousLinearMap.id ℝ ℝ, Or.inl rfl, rfl⟩
      · exact ⟨-ContinuousLinearMap.id ℝ ℝ, Or.inr rfl, rfl⟩
  rw [hset]
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ (by norm_num)
    rintro a (rfl | rfl) <;> norm_num
  · exact le_csSup ⟨2, by rintro a (rfl | rfl) <;> norm_num⟩ (Or.inl rfl)

/-- `dualSetSup` takes `φ u` without an absolute value, so on `{id}` at `-1` it is `-1`, not `1`. -/
theorem dualSetSup_singleton_neg_ne_one :
    dualSetSup ({ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) (-1) ≠ 1 := by
  unfold dualSetSup
  have hset : {a : ℝ | ∃ φ ∈ ({ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)), a = φ (-1)} =
      {-1} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨φ, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨ContinuousLinearMap.id ℝ ℝ, rfl, rfl⟩
  rw [hset, csSup_singleton]
  norm_num

theorem scalarG_one_third : scalarG (1 / 3) = 343 / 243 := by
  unfold scalarG
  norm_num

theorem scalarG_zero_ne_peak : scalarG 0 ≠ 343 / 243 := by
  unfold scalarG
  norm_num

end SecondNumericalIndexOfRealHilbertSupAndS
