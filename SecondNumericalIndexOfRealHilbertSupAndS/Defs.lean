/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! The norming-pair and quotient-norm definitions from Kim, Lee, Martín and Merí,
arXiv:1604.06198, pp. 1–2. The dimension uses cardinal rank to include infinite
Hilbert spaces. -/

@[expose] public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A norm-one vector and norm-one functional attaining their dual pairing. -/
def IsNormingPair (x : X) (f : X →L[ℝ] ℝ) : Prop :=
  ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ f x = 1

/-- Numerical radius of a real bounded linear operator on a normed space. -/
noncomputable def numericalRadius (T : X →L[ℝ] X) : ℝ :=
  sSup {a : ℝ | ∃ (x : X) (f : X →L[ℝ] ℝ), IsNormingPair x f ∧ a = |f (T x)|}

/-- Operator-norm distance to the zero-numerical-radius operators. -/
noncomputable def quotientNorm (T : X →L[ℝ] X) : ℝ :=
  sInf {a : ℝ | ∃ K : X →L[ℝ] X, numericalRadius K = 0 ∧ a = ‖T - K‖}

/-- The second numerical index, using the unit sphere of the quotient. -/
noncomputable def secondNumericalIndex (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℝ :=
  sInf {a : ℝ | ∃ T : X →L[ℝ] X, quotientNorm T = 1 ∧ a = numericalRadius T}

/-! ## Numerical index definitions (matching `Spec.lean`) -/

section NumericalIndex

/- In `Spec.lean` an earlier `variable (H : Type*)` is still in scope, so the
universe of `numericalIndex` is auto-named `u_3` there. The Spec-vs-library
comparator checks universe parameter names, so the name is pinned here. -/
universe u_3

/-- The numerical index `n(X) = inf {v(T) : ‖T‖ = 1}` (KLMM16, pp. 1–2). -/
noncomputable def numericalIndex (X : Type u_3) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℝ :=
  sInf {a : ℝ | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ a = numericalRadius T}

end NumericalIndex

/-! ### Cited existence results (atomic hypotheses)

Each is the existence statement of a published theorem that is not in Mathlib,
restricted to the range the corollary uses. They enter only the corollary that
uses them. -/

/-- DMPW 1970, Theorem 3.6 (quoted as KLMM16, Proposition 2.1): every value
`t ∈ (0, c]` is the numerical index of a two-dimensional real normed space. -/
def TwoDimNumericalIndexValues : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ Real.sqrt (243 / 343) →
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W),
      Module.finrank ℝ W = 2 ∧ numericalIndex W = t

/-- KLMM16, Example 3.2 (from Martín and Payá 2000, Example 3(b)): some nonzero
real Banach space has second numerical index zero. (The zero space has `n' = 0`
only because the infimum is over the empty set, so it is excluded.) -/
def ExistsSecondNumericalIndexZero : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
    CompleteSpace X ∧ Nontrivial X ∧ secondNumericalIndex X = 0

/-- KLMM16, Example 2.6 (via Martín 2008, Proposition 4.2, and Martín and Payá
2000, Proposition 1): for `c ≥ s ≥ t > 0` some real Banach space `W` has
`n(W) = s` and `n(W*) = t`. -/
def NumericalIndexDualPairs : Prop :=
  ∀ s t : ℝ, 0 < t → t ≤ s → s ≤ Real.sqrt (243 / 343) →
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W),
      CompleteSpace W ∧ numericalIndex W = s ∧ numericalIndex (StrongDual ℝ W) = t

end SecondNumericalIndexOfRealHilbertSupAndS
