/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.IndexZero
public import SecondNumericalIndexOfRealHilbertSupAndS.IndexIsometry
public import SecondNumericalIndexOfRealHilbertSupAndS.IndexDual
public import SecondNumericalIndexOfRealHilbertSupAndS.IndexFinDim
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Corollaries cor:range and cor:dual

Both corollaries are proved from the positivity theorems thm:sup-pos and
thm:sum-pos, taken here as hypotheses `SupPosStatement` and `SumPosStatement`
(their exact statements, at universe `Type`), together with the cited existence
results of the Spec. Write `E = ℓ₂²` and `c = √(243/343)`.

* cor:range. For `0 < t ≤ c`, a two-dimensional `W` with `n(W) = t` gives
  `X = E ⊕∞ W` with `n(X) = 0` (lem:index-zero) and `n'(X) = min(c, t) = t`; it
  has dimension four. For `t = c`, `X = E ⊕∞ ℝ` has `n'(X) = min(c, n(ℝ)) = c`
  and dimension three. For `t = 0`, the cited space with `n' = 0` has
  `0 ≤ n ≤ n' = 0`. Finite-dimensional positivity is KLMM16 Proposition 3.1.
* cor:dual. For `W` with `n(W) = s` and `n(W*) = t`, take `X = E ⊕∞ W`. Then
  `X* ≅ E ⊕₁ W*`, so `n'(X) = min(c, s) = s`, `n'(X*) = min(c, t) = t`, and
  `n(X) = n(X*) = 0` by lem:index-zero transported along the isometry.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

/-- The statement of Theorem thm:sup-pos, for `H` and `W` in `Type`. -/
def SupPosStatement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [Nontrivial W],
    2 ≤ Module.rank ℝ H → 0 < numericalIndex W →
      secondNumericalIndex (H × W) = min (Real.sqrt (243 / 343)) (numericalIndex W)

/-- The statement of Theorem thm:sum-pos, for `H` and `W` in `Type`. -/
def SumPosStatement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [Nontrivial W],
    2 ≤ Module.rank ℝ H → 0 < numericalIndex W →
      secondNumericalIndex (WithLp 1 (H × W)) =
        min (Real.sqrt (243 / 343)) (numericalIndex W)

namespace Index

theorem rank_euclideanPlane : 2 ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact le_rfl

theorem sqrt_index_lt_one : Real.sqrt (243 / 343) < 1 :=
  (Real.sqrt_lt' one_pos).mpr (by norm_num)

/-- The four-dimensional example of cor:range: `ℓ₂² ⊕∞ W` with `n(W) = t`. -/
theorem exists_range_example (hsup : SupPosStatement) (hE1 : TwoDimNumericalIndexValues)
    {t : ℝ} (ht : 0 < t) (htc : t ≤ Real.sqrt (243 / 343)) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ Nontrivial X ∧ Module.finrank ℝ X = 4 ∧
        numericalIndex X = 0 ∧ secondNumericalIndex X = t := by
  obtain ⟨W, _, _, hrank, hW⟩ := hE1 t ht htc
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by rw [hrank]; norm_num)
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have : Nontrivial W := nontrivial_of_numericalIndex_pos (hW ▸ ht)
  refine ⟨EuclideanSpace ℝ (Fin 2) × W, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, numericalIndex_sup_eq_zero _ W rank_euclideanPlane, ?_⟩
  · rw [Module.finrank_prod, finrank_euclideanSpace_fin, hrank]
  · rw [hsup _ W rank_euclideanPlane (hW ▸ ht), hW, min_eq_right htc]

end Index

open Index

universe u

/-- Corollary cor:range, from thm:sup-pos (taken as the hypothesis `hsup`) and the
two cited existence results. The conclusion is the Spec's, verbatim. -/
theorem secondNumericalIndex_range_of_pos (hsup : SupPosStatement)
    (hE1 : TwoDimNumericalIndexValues) (hE2 : ExistsSecondNumericalIndexZero) :
    (∀ t : ℝ, 0 ≤ t → t ≤ Real.sqrt (243 / 343) →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
        CompleteSpace X ∧ Nontrivial X ∧ numericalIndex X = 0 ∧
          secondNumericalIndex X = t) ∧
    (∀ t : ℝ, 0 < t → t ≤ Real.sqrt (243 / 343) →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
        Module.finrank ℝ X = 4 ∧ numericalIndex X = 0 ∧ secondNumericalIndex X = t) ∧
    (∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
        Module.finrank ℝ X = 3 ∧ numericalIndex X = 0 ∧
          secondNumericalIndex X = Real.sqrt (243 / 343)) ∧
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X],
        FiniteDimensional ℝ X → 0 < secondNumericalIndex X) := by
  refine ⟨fun t ht htc => ?_, fun t ht htc => ?_, ?_,
    fun X _ _ _ hX => secondNumericalIndex_pos_of_finiteDimensional hX⟩
  · rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      obtain ⟨X, _, _, hc, hnt, hX⟩ := hE2
      refine ⟨X, inferInstance, inferInstance, hc, hnt, ?_, hX⟩
      exact le_antisymm (numericalIndex_le_secondNumericalIndex.trans_eq hX)
        (numericalIndex_nonneg X)
    · obtain ⟨X, _, _, hc, hnt, -, hn, hn'⟩ := exists_range_example hsup hE1 hpos htc
      exact ⟨X, inferInstance, inferInstance, hc, hnt, hn, hn'⟩
  · obtain ⟨X, _, _, -, -, hr, hn, hn'⟩ := exists_range_example hsup hE1 ht htc
    exact ⟨X, inferInstance, inferInstance, hr, hn, hn'⟩
  · have hR : 0 < numericalIndex ℝ := by rw [numericalIndex_real]; exact one_pos
    refine ⟨EuclideanSpace ℝ (Fin 2) × ℝ, inferInstance, inferInstance, ?_,
      numericalIndex_sup_eq_zero _ ℝ rank_euclideanPlane, ?_⟩
    · rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    · rw [hsup _ ℝ rank_euclideanPlane hR, numericalIndex_real,
        min_eq_left sqrt_index_lt_one.le]

/-- Corollary cor:dual, from thm:sup-pos and thm:sum-pos (taken as the
hypotheses `hsup` and `hsum`) and the cited existence result. The conclusion is
the Spec's, verbatim. -/
theorem secondNumericalIndex_dual_of_pos (hsup : SupPosStatement) (hsum : SumPosStatement)
    (hE4 : NumericalIndexDualPairs) :
    ∀ s t : ℝ, 0 < t → t ≤ s → s ≤ Real.sqrt (243 / 343) →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
        CompleteSpace X ∧ numericalIndex X = 0 ∧ numericalIndex (StrongDual ℝ X) = 0 ∧
          secondNumericalIndex X = s ∧ secondNumericalIndex (StrongDual ℝ X) = t := by
  intro s t ht hts hsc
  obtain ⟨W, _, _, _, hWs, hWt⟩ := hE4 s t ht hts hsc
  have hs : 0 < s := ht.trans_le hts
  have : Nontrivial W := nontrivial_of_numericalIndex_pos (hWs ▸ hs)
  have : Nontrivial (StrongDual ℝ W) := nontrivial_of_numericalIndex_pos (hWt ▸ ht)
  refine ⟨EuclideanSpace ℝ (Fin 2) × W, inferInstance, inferInstance, inferInstance,
    numericalIndex_sup_eq_zero _ W rank_euclideanPlane, ?_, ?_, ?_⟩
  · rw [numericalIndex_congr (dualSupEquiv (EuclideanSpace ℝ (Fin 2)) W)]
    exact numericalIndex_sum_eq_zero _ (StrongDual ℝ W) rank_euclideanPlane
  · rw [hsup _ W rank_euclideanPlane (hWs ▸ hs), hWs, min_eq_right hsc]
  · rw [secondNumericalIndex_congr (dualSupEquiv (EuclideanSpace ℝ (Fin 2)) W),
      hsum _ (StrongDual ℝ W) rank_euclideanPlane (hWt ▸ ht), hWt,
      min_eq_right (hts.trans hsc)]

end SecondNumericalIndexOfRealHilbertSupAndS
