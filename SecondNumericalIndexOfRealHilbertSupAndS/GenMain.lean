/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.GenSum

/-!
# The theorems on the sums `H ⊕ W`

Each theorem has the statement and binders of the Spec theorem of the same name
without the suffix `_aux`.
-/

set_option linter.unusedSectionVars false

public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

section Sums

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [Nontrivial W]

/-- Theorem thm:sup-upper: `n'(H ⊕∞ W) ≤ c`. -/
theorem secondNumericalIndex_sup_le_aux (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × W) ≤ Real.sqrt (243 / 343) :=
  secondNumericalIndex_sup_le_gen H W hdim

/-- Theorem thm:sum-upper: `n'(H ⊕₁ W) ≤ c`. -/
theorem secondNumericalIndex_sum_le_aux (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × W)) ≤ Real.sqrt (243 / 343) :=
  secondNumericalIndex_sum_le_gen H W hdim

/-- Theorem thm:sup-pos: if `n(W) > 0` then `n'(H ⊕∞ W) = min {c, n(W)}`. -/
theorem secondNumericalIndex_sup_of_numericalIndex_pos_aux (hdim : 2 ≤ Module.rank ℝ H)
    (hW : 0 < numericalIndex W) :
    secondNumericalIndex (H × W) = min (Real.sqrt (243 / 343)) (numericalIndex W) :=
  secondNumericalIndex_sup_of_numericalIndex_pos_gen H W hdim hW

/-- Theorem thm:sum-pos: if `n(W) > 0` then `n'(H ⊕₁ W) = min {c, n(W)}`. -/
theorem secondNumericalIndex_sum_of_numericalIndex_pos_aux (hdim : 2 ≤ Module.rank ℝ H)
    (hW : 0 < numericalIndex W) :
    secondNumericalIndex (WithLp 1 (H × W)) =
      min (Real.sqrt (243 / 343)) (numericalIndex W) :=
  secondNumericalIndex_sum_of_numericalIndex_pos_gen H W hdim hW

end Sums

section HilbertSums

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Nontrivial W]

/-- Theorem thm:sup-hilb: `W` a real Hilbert space of any positive dimension. -/
theorem secondNumericalIndex_sup_hilbert_aux (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × W) = Real.sqrt (243 / 343) :=
  secondNumericalIndex_sup_hilbert_gen H W hdim

/-- Theorem thm:sum-hilb: `W` a real Hilbert space of any positive dimension. -/
theorem secondNumericalIndex_sum_hilbert_aux (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × W)) = Real.sqrt (243 / 343) :=
  secondNumericalIndex_sum_hilbert_gen H W hdim

end HilbertSums

/-- Corollary cor:plane-line: `n'(ℓ₂² ⊕∞ ℝ) = n'(ℓ₂² ⊕₁ ℝ) = c`. -/
theorem secondNumericalIndex_plane_line_aux :
    let E := EuclideanSpace ℝ (Fin 2)
    secondNumericalIndex (E × ℝ) = Real.sqrt (243 / 343) ∧
      secondNumericalIndex (WithLp 1 (E × ℝ)) = Real.sqrt (243 / 343) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have h : 2 ≤ Module.rank ℝ E := by
    change 2 ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 2))
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact le_rfl
  have h1 : 1 ≤ numericalIndex ℝ := Gen.one_le_numericalIndex_of_finrank (Module.finrank_self ℝ)
  have hc : Real.sqrt (243 / 343) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hpos : 0 < numericalIndex ℝ := by linarith
  exact ⟨(secondNumericalIndex_sup_of_numericalIndex_pos_gen E ℝ h hpos).trans
      (min_eq_left (hc.trans h1)),
    (secondNumericalIndex_sum_of_numericalIndex_pos_gen E ℝ h hpos).trans
      (min_eq_left (hc.trans h1))⟩

end SecondNumericalIndexOfRealHilbertSupAndS
