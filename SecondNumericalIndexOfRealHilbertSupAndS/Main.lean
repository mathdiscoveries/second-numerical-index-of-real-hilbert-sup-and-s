/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.DualitySum
public import SecondNumericalIndexOfRealHilbertSupAndS.GenMain
public import SecondNumericalIndexOfRealHilbertSupAndS.IndexRange
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The main specification theorems, with the exact names and statements of
`Spec.lean` (pair theorems, `H ⊕ W` direct sums, and range/dual corollaries). -/

public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact second numerical index of the sup sum of two real Hilbert spaces
equal to H, in every dimension at least two. -/
theorem secondNumericalIndex_sup_pair (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × H) = Real.sqrt (243 / 343) :=
  secondNumericalIndex_sup_pair' H hdim

/-- The exact second numerical index of the sum-norm pair on the same H. -/
theorem secondNumericalIndex_sum_pair (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × H)) = Real.sqrt (243 / 343) :=
  secondNumericalIndex_sum_pair' H hdim

/-- Both printed instances of KLMM Problem 10.7, with each real plane
represented by EuclideanSpace ℝ (Fin 2). -/
theorem secondNumericalIndex_plane_pair :
    let E := EuclideanSpace ℝ (Fin 2)
    secondNumericalIndex (E × E) = Real.sqrt (243 / 343) ∧
      secondNumericalIndex (WithLp 1 (E × E)) = Real.sqrt (243 / 343) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have h : 2 ≤ Module.rank ℝ E := by
    change 2 ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 2))
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact le_rfl
  exact ⟨secondNumericalIndex_sup_pair E h, secondNumericalIndex_sum_pair E h⟩

/-- The constant √(243/343) equals 9√21/49. -/
theorem index_constant_closed_form :
    Real.sqrt (243 / 343) = 9 * Real.sqrt 21 / 49 :=
  sqrt_index_eq

/-- As real spaces, ℂ ⊕∞ ℂ and ℂ ⊕₁ ℂ both have second numerical index √(243/343). -/
theorem secondNumericalIndex_complex_pair :
    secondNumericalIndex (ℂ × ℂ) = Real.sqrt (243 / 343) ∧
      secondNumericalIndex (WithLp 1 (ℂ × ℂ)) = Real.sqrt (243 / 343) := by
  have h : 2 ≤ Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    exact le_rfl
  exact ⟨secondNumericalIndex_sup_pair ℂ h, secondNumericalIndex_sum_pair ℂ h⟩

/-! ## The direct sums `H ⊕ W`

The Spec binders include `[CompleteSpace W]`, which the proofs do not use.
Each section redeclares `H` as the Spec does, so the auto-named universes
(`u_3`, `u_4`) match the Spec's, which the comparator checks. -/

set_option linter.unusedSectionVars false

section Sums

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [Nontrivial W]

/-- Theorem thm:sup-upper: `n'(H ⊕∞ W) ≤ c`. -/
theorem secondNumericalIndex_sup_le (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × W) ≤ Real.sqrt (243 / 343) :=
  secondNumericalIndex_sup_le_aux H W hdim

/-- Theorem thm:sum-upper: `n'(H ⊕₁ W) ≤ c`. -/
theorem secondNumericalIndex_sum_le (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × W)) ≤ Real.sqrt (243 / 343) :=
  secondNumericalIndex_sum_le_aux H W hdim

/-- Theorem thm:sup-pos: if `n(W) > 0` then `n'(H ⊕∞ W) = min {c, n(W)}`. -/
theorem secondNumericalIndex_sup_of_numericalIndex_pos (hdim : 2 ≤ Module.rank ℝ H)
    (hW : 0 < numericalIndex W) :
    secondNumericalIndex (H × W) = min (Real.sqrt (243 / 343)) (numericalIndex W) :=
  secondNumericalIndex_sup_of_numericalIndex_pos_aux H W hdim hW

/-- Theorem thm:sum-pos: if `n(W) > 0` then `n'(H ⊕₁ W) = min {c, n(W)}`. -/
theorem secondNumericalIndex_sum_of_numericalIndex_pos (hdim : 2 ≤ Module.rank ℝ H)
    (hW : 0 < numericalIndex W) :
    secondNumericalIndex (WithLp 1 (H × W)) =
      min (Real.sqrt (243 / 343)) (numericalIndex W) :=
  secondNumericalIndex_sum_of_numericalIndex_pos_aux H W hdim hW

end Sums

section HilbertSums

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Nontrivial W]

/-- Theorem thm:sup-hilb: `W` a real Hilbert space of any positive dimension. -/
theorem secondNumericalIndex_sup_hilbert (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × W) = Real.sqrt (243 / 343) :=
  secondNumericalIndex_sup_hilbert_aux H W hdim

/-- Theorem thm:sum-hilb: `W` a real Hilbert space of any positive dimension. -/
theorem secondNumericalIndex_sum_hilbert (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × W)) = Real.sqrt (243 / 343) :=
  secondNumericalIndex_sum_hilbert_aux H W hdim

end HilbertSums

/-- Corollary cor:plane-line: `n'(ℓ₂² ⊕∞ ℝ) = n'(ℓ₂² ⊕₁ ℝ) = c`. -/
theorem secondNumericalIndex_plane_line :
    let E := EuclideanSpace ℝ (Fin 2)
    secondNumericalIndex (E × ℝ) = Real.sqrt (243 / 343) ∧
      secondNumericalIndex (WithLp 1 (E × ℝ)) = Real.sqrt (243 / 343) :=
  secondNumericalIndex_plane_line_aux

/-! ## The range and dual corollaries, under their atomic
cited hypotheses -/

universe u

/-- Corollary cor:range. Every `t ∈ [0, c]` is `n'(X)` for a nonzero real Banach
space `X` with `n(X) = 0`; for `0 < t ≤ c` the space can be four-dimensional, for
`t = c` three-dimensional; and every nonzero finite-dimensional `X` has
`n'(X) > 0`, so for `t = 0` every such nonzero space is infinite-dimensional. -/
theorem secondNumericalIndex_range (hE1 : TwoDimNumericalIndexValues)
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
  secondNumericalIndex_range_of_pos
    (by intro H _ _ _ W _ _ _ _ hdim hW
        exact secondNumericalIndex_sup_of_numericalIndex_pos H W hdim hW)
    hE1 hE2

/-- Corollary cor:dual: for `c ≥ s ≥ t > 0` some real Banach space `X` has
`n(X) = n(X*) = 0`, `n'(X) = s` and `n'(X*) = t`. -/
theorem secondNumericalIndex_dual (hE4 : NumericalIndexDualPairs) :
    ∀ s t : ℝ, 0 < t → t ≤ s → s ≤ Real.sqrt (243 / 343) →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
        CompleteSpace X ∧ numericalIndex X = 0 ∧ numericalIndex (StrongDual ℝ X) = 0 ∧
          secondNumericalIndex X = s ∧ secondNumericalIndex (StrongDual ℝ X) = t :=
  secondNumericalIndex_dual_of_pos
    (by intro H _ _ _ W _ _ _ _ hdim hW
        exact secondNumericalIndex_sup_of_numericalIndex_pos H W hdim hW)
    (by intro H _ _ _ W _ _ _ _ hdim hW
        exact secondNumericalIndex_sum_of_numericalIndex_pos H W hdim hW)
    hE4

end SecondNumericalIndexOfRealHilbertSupAndS
