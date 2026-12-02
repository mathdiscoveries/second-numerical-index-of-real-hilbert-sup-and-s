/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.Main
public import SecondNumericalIndexOfRealHilbertSupAndS.CitedE1

/-!
# The range corollary from one citation

`secondNumericalIndex_range` (Corollary cor:range) takes two cited
hypotheses. The first,
`TwoDimNumericalIndexValues` (DMPW 1970, Thm 3.6 on `(0, c]`), is now a
theorem, so the corollary holds with the second hypothesis alone:
`ExistsSecondNumericalIndexZero` (KLMM 2016, Ex. 3.2), the infinite-dimensional
space with second numerical index zero.
-/

@[expose] public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

universe u

/-- Corollary cor:range, taking only the cited hypothesis
`ExistsSecondNumericalIndexZero`: every `t ∈ [0, c]` is the second numerical
index of a nonzero real Banach space with numerical index zero; every
`t ∈ (0, c]` of a four-dimensional one; `c` of a three-dimensional one; and a
nonzero finite-dimensional space has positive second numerical index. -/
theorem secondNumericalIndex_range_of_existsSecondNumericalIndexZero
    (hE2 : ExistsSecondNumericalIndexZero) :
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
        FiniteDimensional ℝ X → 0 < secondNumericalIndex X) :=
  secondNumericalIndex_range.{u} twoDimNumericalIndexValues hE2

end SecondNumericalIndexOfRealHilbertSupAndS
