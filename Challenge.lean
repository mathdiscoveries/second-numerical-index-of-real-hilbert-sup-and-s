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
public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false

/-! Main statements: the norming-pair and quotient-norm definitions from
Kim, Lee, Martín and Merí, arXiv:1604.06198, pp. 1–2, and the exact second
numerical index of the sup and sum pairs of a real Hilbert space. This settles
the plus_inf and plus_1 instances printed in KLMM16 Problem 10.7 and makes
Example 5.8 exact. The dimension uses cardinal rank to include infinite Hilbert
spaces. -/

@[expose] public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

section MainTheorems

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

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact second numerical index of the sup sum of two real Hilbert spaces
equal to H, in every dimension at least two. -/
theorem secondNumericalIndex_sup_pair (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × H) = Real.sqrt (243 / 343) := by
  sorry

/-- The exact second numerical index of the sum-norm pair on the same H. -/
theorem secondNumericalIndex_sum_pair (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × H)) = Real.sqrt (243 / 343) := by
  sorry

/-- Both printed instances of KLMM Problem 10.7, with each real plane
represented by EuclideanSpace ℝ (Fin 2). -/
theorem secondNumericalIndex_plane_pair :
    let E := EuclideanSpace ℝ (Fin 2)
    secondNumericalIndex (E × E) = Real.sqrt (243 / 343) ∧
      secondNumericalIndex (WithLp 1 (E × E)) = Real.sqrt (243 / 343) := by
  sorry

/-! ## Closed form and complex pairs -/

/-- The constant √(243/343) equals 9√21/49. -/
theorem index_constant_closed_form :
    Real.sqrt (243 / 343) = 9 * Real.sqrt 21 / 49 := by sorry

/-- As real spaces, ℂ ⊕∞ ℂ and ℂ ⊕₁ ℂ both have second numerical index √(243/343). -/
theorem secondNumericalIndex_complex_pair :
    secondNumericalIndex (ℂ × ℂ) = Real.sqrt (243 / 343) ∧
      secondNumericalIndex (WithLp 1 (ℂ × ℂ)) = Real.sqrt (243 / 343) := by sorry

/-! ## The direct sums `H ⊕ W`

`H` is a real Hilbert space containing two orthonormal vectors (`2 ≤ Module.rank`),
and `W` is a nonzero real Banach space. `H × W` carries the max norm (`H ⊕∞ W`)
and `WithLp 1 (H × W)` the sum norm (`H ⊕₁ W`). The constant is
`c = √(243/343)`. -/

/-- The numerical index `n(X) = inf {v(T) : ‖T‖ = 1}` (KLMM16, pp. 1–2). -/
noncomputable def numericalIndex (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℝ :=
  sInf {a : ℝ | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ a = numericalRadius T}

section Sums

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [Nontrivial W]

/-- Theorem thm:sup-upper: `n'(H ⊕∞ W) ≤ c`. -/
theorem secondNumericalIndex_sup_le (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × W) ≤ Real.sqrt (243 / 343) := by
  sorry

/-- Theorem thm:sum-upper: `n'(H ⊕₁ W) ≤ c`. -/
theorem secondNumericalIndex_sum_le (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × W)) ≤ Real.sqrt (243 / 343) := by
  sorry

/-- Theorem thm:sup-pos: if `n(W) > 0` then `n'(H ⊕∞ W) = min {c, n(W)}`. -/
theorem secondNumericalIndex_sup_of_numericalIndex_pos (hdim : 2 ≤ Module.rank ℝ H)
    (hW : 0 < numericalIndex W) :
    secondNumericalIndex (H × W) = min (Real.sqrt (243 / 343)) (numericalIndex W) := by
  sorry

/-- Theorem thm:sum-pos: if `n(W) > 0` then `n'(H ⊕₁ W) = min {c, n(W)}`. -/
theorem secondNumericalIndex_sum_of_numericalIndex_pos (hdim : 2 ≤ Module.rank ℝ H)
    (hW : 0 < numericalIndex W) :
    secondNumericalIndex (WithLp 1 (H × W)) =
      min (Real.sqrt (243 / 343)) (numericalIndex W) := by
  sorry

end Sums

section HilbertSums

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Nontrivial W]

/-- Theorem thm:sup-hilb: `W` a real Hilbert space of any positive dimension. -/
theorem secondNumericalIndex_sup_hilbert (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × W) = Real.sqrt (243 / 343) := by
  sorry

/-- Theorem thm:sum-hilb: `W` a real Hilbert space of any positive dimension. -/
theorem secondNumericalIndex_sum_hilbert (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × W)) = Real.sqrt (243 / 343) := by
  sorry

end HilbertSums

/-- Corollary cor:plane-line: `n'(ℓ₂² ⊕∞ ℝ) = n'(ℓ₂² ⊕₁ ℝ) = c`. -/
theorem secondNumericalIndex_plane_line :
    let E := EuclideanSpace ℝ (Fin 2)
    secondNumericalIndex (E × ℝ) = Real.sqrt (243 / 343) ∧
      secondNumericalIndex (WithLp 1 (E × ℝ)) = Real.sqrt (243 / 343) := by
  sorry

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
        FiniteDimensional ℝ X → 0 < secondNumericalIndex X) := by
  sorry

/-- Corollary cor:dual: for `c ≥ s ≥ t > 0` some real Banach space `X` has
`n(X) = n(X*) = 0`, `n'(X) = s` and `n'(X*) = t`. -/
theorem secondNumericalIndex_dual (hE4 : NumericalIndexDualPairs) :
    ∀ s t : ℝ, 0 < t → t ≤ s → s ≤ Real.sqrt (243 / 343) →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
        CompleteSpace X ∧ numericalIndex X = 0 ∧ numericalIndex (StrongDual ℝ X) = 0 ∧
          secondNumericalIndex X = s ∧ secondNumericalIndex (StrongDual ℝ X) = t := by
  sorry

end MainTheorems

/-! ## KLMM16, Example 3.2, and the unconditional range corollary

KLMM16, Example 3.2 yields an infinite-dimensional real Banach space `X` with
`n'(X) = 0`. The first theorem states that directly, and the second gives the
unconditional range corollary without external hypotheses; the conditional form
`secondNumericalIndex_range` above is also retained. -/

/-- KLMM16, Example 3.2 (built from Martín and Payá 2000, Example 3(b)): some
infinite-dimensional real Banach space has second numerical index zero. -/
theorem exists_infiniteDimensional_secondNumericalIndex_eq_zero :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧ secondNumericalIndex X = 0 := by
  sorry

universe u

/-- Corollary cor:range as printed. Every `t ∈ [0, c]` is `n'(X)` for a nonzero
real Banach space `X` with `n(X) = 0`; for `0 < t ≤ c` the space can be
four-dimensional, for `t = c` three-dimensional; and every nonzero
finite-dimensional `X` has `n'(X) > 0`, so for `t = 0` every such nonzero space
is infinite-dimensional. -/
theorem secondNumericalIndex_range_unconditional :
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
  sorry

/-! ## Supporting lemmas (Lemmas 14–22) -/

section SupportingLemmas

universe u_2 u_3 u_4 u_5

section SpecDefs

/-! ### Row, column and block helpers

`Y × W` carries the max norm (`Y ⊕∞ W`) and `WithLp 1 (Y × W)` the sum norm
(`Y ⊕₁ W`). For `T` on either, `T(y, w) = (T₁₁ y + T₁₂ w, T₂₁ y + T₂₂ w)`. -/

/-- `sup_{(x, x*) ∈ Π(E)} (|x*(D x)| + ‖C* x*‖)` with `C* x* = x* ∘ C`: the row
radius `R_Y` (`D = T₁₁`, `C = T₁₂`) or `R_W` (`D = T₂₂`, `C = T₂₁`) of Lemma 14. -/
noncomputable def rowRadius {E : Type u_3} {F : Type u_4} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] E) (C : F →L[ℝ] E) : ℝ :=
  sSup {a : ℝ | ∃ (x : E) (f : E →L[ℝ] ℝ), IsNormingPair x f ∧ a = |f (D x)| + ‖f.comp C‖}

/-- `sup_{(x, x*) ∈ Π(E)} (|x*(D x)| + ‖C x‖)`: the column radius `C_Y`
(`D = T₁₁`, `C = T₂₁`) or `C_W` (`D = T₂₂`, `C = T₁₂`) of Lemma 15. -/
noncomputable def colRadius {E : Type u_3} {F : Type u_4} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (D : E → E) (C : E → F) : ℝ :=
  sSup {a : ℝ | ∃ (x : E) (f : E →L[ℝ] ℝ), IsNormingPair x f ∧ a = |f (D x)| + ‖C x‖}

/-- `sup_{x ∈ S_E} (‖P x‖ + ‖Q x‖)`: a column norm of a sum-norm operator. -/
noncomputable def colNorm {E : Type u_3} {F : Type u_4} {G : Type u_5} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] (P : E → F) (Q : E → G) : ℝ :=
  sSup {a : ℝ | ∃ x : E, ‖x‖ = 1 ∧ a = ‖P x‖ + ‖Q x‖}

/-- `q(u) = sup_{φ ∈ Φ} φ(u)` for a set `Φ` of functionals (Lemma 20). -/
noncomputable def dualSetSup {E : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : Set (E →L[ℝ] ℝ)) (u : E) : ℝ :=
  sSup {a : ℝ | ∃ φ ∈ Φ, a = φ u}

variable {Y : Type u_3} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {W : Type u_4} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Block `T₁₁ : Y → Y` of an operator on the sup sum `Y ⊕∞ W`. -/
noncomputable def supBlock11 (T : (Y × W) →L[ℝ] (Y × W)) : Y →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ Y W).comp (T.comp (ContinuousLinearMap.inl ℝ Y W))

/-- Block `T₁₂ : W → Y` of an operator on the sup sum `Y ⊕∞ W`. -/
noncomputable def supBlock12 (T : (Y × W) →L[ℝ] (Y × W)) : W →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ Y W).comp (T.comp (ContinuousLinearMap.inr ℝ Y W))

/-- Block `T₂₁ : Y → W` of an operator on the sup sum `Y ⊕∞ W`. -/
noncomputable def supBlock21 (T : (Y × W) →L[ℝ] (Y × W)) : Y →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ Y W).comp (T.comp (ContinuousLinearMap.inl ℝ Y W))

/-- Block `T₂₂ : W → W` of an operator on the sup sum `Y ⊕∞ W`. -/
noncomputable def supBlock22 (T : (Y × W) →L[ℝ] (Y × W)) : W →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ Y W).comp (T.comp (ContinuousLinearMap.inr ℝ Y W))

/-- Block `T₁₁ y` of an operator on the sum `Y ⊕₁ W`. -/
noncomputable def oneBlock11 (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (y : Y) : Y :=
  (WithLp.ofLp (T (WithLp.toLp (p := 1) ((y, 0) : Y × W)))).1

/-- Block `T₁₂ w` of an operator on the sum `Y ⊕₁ W`. -/
noncomputable def oneBlock12 (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (w : W) : Y :=
  (WithLp.ofLp (T (WithLp.toLp (p := 1) ((0, w) : Y × W)))).1

/-- Block `T₂₁ y` of an operator on the sum `Y ⊕₁ W`. -/
noncomputable def oneBlock21 (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (y : Y) : W :=
  (WithLp.ofLp (T (WithLp.toLp (p := 1) ((y, 0) : Y × W)))).2

/-- Block `T₂₂ w` of an operator on the sum `Y ⊕₁ W`. -/
noncomputable def oneBlock22 (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (w : W) : W :=
  (WithLp.ofLp (T (WithLp.toLp (p := 1) ((0, w) : Y × W)))).2

/-- `K = diag(S, R)` on the sup sum: `K (y, w) = (S y, R w)`. -/
def IsSupDiag (K : (Y × W) →L[ℝ] (Y × W)) (S : Y →L[ℝ] Y) (R : W →L[ℝ] W) : Prop :=
  ∀ (y : Y) (w : W), K (y, w) = (S y, R w)

/-- `K = diag(S, R)` on the sum: `K (y, w) = (S y, R w)`. -/
def IsOneDiag (K : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) (S : Y →L[ℝ] Y)
    (R : W →L[ℝ] W) : Prop :=
  ∀ (y : Y) (w : W),
    K (WithLp.toLp (p := 1) ((y, w) : Y × W)) = WithLp.toLp (p := 1) ((S y, R w) : Y × W)

/-- `G(r) = (5 - r)(r² - 2r - 1)² / (4(3r + 1))`, used for `0 ≤ r ≤ 1`. -/
noncomputable def scalarG (r : ℝ) : ℝ :=
  (5 - r) * (r ^ 2 - 2 * r - 1) ^ 2 / (4 * (3 * r + 1))

end SpecDefs

/-- Lemma 14 (lem:rows), rows of a sup sum: for nonzero Banach spaces `Y, W` and
`T` on `X = Y ⊕∞ W`, `v(T) = max {R_Y, R_W}` and `‖T‖` is the larger row norm
`‖[T₁₁ T₁₂]‖`, `‖[T₂₁ T₂₂]‖`; if `Z(X)` is the block-diagonal set
`{diag(S, R) : S ∈ Z(Y), R ∈ Z(W)}`, then `‖T + Z(X)‖ = max {N_Y, N_W}`. -/
theorem supSum_rows (Y : Type u_3) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : Type u_4) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace Y] [CompleteSpace W] [Nontrivial Y] [Nontrivial W]
    (T : (Y × W) →L[ℝ] (Y × W)) :
    numericalRadius T =
        max (rowRadius (supBlock11 T) (supBlock12 T))
          (rowRadius (supBlock22 T) (supBlock21 T)) ∧
      ‖T‖ = max ‖(supBlock11 T).coprod (supBlock12 T)‖
        ‖(supBlock21 T).coprod (supBlock22 T)‖ ∧
      ({K : (Y × W) →L[ℝ] (Y × W) | numericalRadius K = 0} =
          {K : (Y × W) →L[ℝ] (Y × W) | ∃ (S : Y →L[ℝ] Y) (R : W →L[ℝ] W),
            numericalRadius S = 0 ∧ numericalRadius R = 0 ∧ IsSupDiag K S R} →
        quotientNorm T =
          max
            (sInf {a : ℝ | ∃ S : Y →L[ℝ] Y, numericalRadius S = 0 ∧
              a = ‖(supBlock11 T - S).coprod (supBlock12 T)‖})
            (sInf {a : ℝ | ∃ R : W →L[ℝ] W, numericalRadius R = 0 ∧
              a = ‖(supBlock21 T).coprod (supBlock22 T - R)‖})) := by
  sorry

/-- Lemma 15 (lem:cols), columns of a sum: for nonzero Banach spaces `Y, W` and
`T` on `X = Y ⊕₁ W`, `v(T) = max {C_Y, C_W}` and `‖T‖` is the larger column norm
`sup_{y ∈ S_Y} (‖T₁₁ y‖ + ‖T₂₁ y‖)`, `sup_{w ∈ S_W} (‖T₁₂ w‖ + ‖T₂₂ w‖)`; if
`Z(X)` is the block-diagonal set, then `‖T + Z(X)‖ = max {M_Y, M_W}`. -/
theorem oneSum_cols (Y : Type u_3) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : Type u_4) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace Y] [CompleteSpace W] [Nontrivial Y] [Nontrivial W]
    (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) :
    numericalRadius T =
        max (colRadius (oneBlock11 T) (oneBlock21 T))
          (colRadius (oneBlock22 T) (oneBlock12 T)) ∧
      ‖T‖ = max (colNorm (oneBlock11 T) (oneBlock21 T))
        (colNorm (oneBlock12 T) (oneBlock22 T)) ∧
      ({K : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W) | numericalRadius K = 0} =
          {K : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W) |
            ∃ (S : Y →L[ℝ] Y) (R : W →L[ℝ] W),
              numericalRadius S = 0 ∧ numericalRadius R = 0 ∧ IsOneDiag K S R} →
        quotientNorm T =
          max
            (sInf {a : ℝ | ∃ S : Y →L[ℝ] Y, numericalRadius S = 0 ∧
              a = colNorm (fun y : Y => oneBlock11 T y - S y) (oneBlock21 T)})
            (sInf {a : ℝ | ∃ R : W →L[ℝ] W, numericalRadius R = 0 ∧
              a = colNorm (oneBlock12 T) (fun w : W => oneBlock22 T w - R w)})) := by
  sorry

/-- Lemma 16 (lem:lie), the Lie algebra of a sum: for nonzero Banach spaces
`Y, W` and `X = Y ⊕∞ W` or `X = Y ⊕₁ W`,
`Z(X) = {diag(S, R) : S ∈ Z(Y), R ∈ Z(W)}`. -/
theorem lieAlgebra_supSum_oneSum (Y : Type u_3) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : Type u_4) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace Y] [CompleteSpace W] [Nontrivial Y] [Nontrivial W] :
    {K : (Y × W) →L[ℝ] (Y × W) | numericalRadius K = 0} =
        {K : (Y × W) →L[ℝ] (Y × W) | ∃ (S : Y →L[ℝ] Y) (R : W →L[ℝ] W),
          numericalRadius S = 0 ∧ numericalRadius R = 0 ∧ IsSupDiag K S R} ∧
      {K : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W) | numericalRadius K = 0} =
        {K : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W) |
          ∃ (S : Y →L[ℝ] Y) (R : W →L[ℝ] W),
            numericalRadius S = 0 ∧ numericalRadius R = 0 ∧ IsOneDiag K S R} := by
  sorry

/-- Lemma 17 (lem:index-zero): if the real Hilbert space `H` contains two
orthonormal vectors and `W` is a real Banach space (possibly `{0}`), then
`X = H ⊕∞ W` and `X = H ⊕₁ W` satisfy `n(X) = n(X*) = 0`. -/
theorem numericalIndex_hilbert_sum_eq_zero (H : Type u_2) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Type u_4) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W]
    (horth : ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0) :
    numericalIndex (H × W) = 0 ∧ numericalIndex (StrongDual ℝ (H × W)) = 0 ∧
      numericalIndex (WithLp 1 (H × W)) = 0 ∧
        numericalIndex (StrongDual ℝ (WithLp 1 (H × W))) = 0 := by
  sorry

/-- Lemma 18 (lem:scalar): for `0 ≤ r ≤ 1`, the identity for `343/243 - G(r)`
holds, the cubic factor is positive, and `G(r) ≤ c⁻²` with equality only at
`r = 1/3`. -/
theorem scalar_inequality (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    343 / 243 - scalarG r =
        (3 * r - 1) ^ 2 * (27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157) /
          (972 * (3 * r + 1)) ∧
      0 < 27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157 ∧
      scalarG r ≤ (Real.sqrt (243 / 343))⁻¹ ^ 2 ∧
      (scalarG r = (Real.sqrt (243 / 343))⁻¹ ^ 2 → r = 1 / 3) := by
  sorry

/-- Lemma 19 (lem:planar): for every symmetric operator `S` of the Euclidean
plane (a symmetric real `2 × 2` matrix in an orthonormal basis) and every `b`,
`max_{u ∈ S¹} (‖S u‖ + |⟪b, u⟫|) ≤ c⁻¹ max_{v ∈ S¹} |⟪S v, v⟫ + ⟪b, v⟫|`. -/
theorem planar_inequality
    (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hS : ∀ x y : EuclideanSpace ℝ (Fin 2), @inner ℝ _ _ (S x) y = @inner ℝ _ _ x (S y))
    (b : EuclideanSpace ℝ (Fin 2)) :
    sSup {a : ℝ | ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧
        a = ‖S u‖ + |@inner ℝ _ _ b u|} ≤
      (Real.sqrt (243 / 343))⁻¹ *
        sSup {a : ℝ | ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧
          a = |@inner ℝ _ _ (S v) v + @inner ℝ _ _ b v|} := by
  sorry

/-- Lemma 20 (lem:hilbert-row): for a real Hilbert space `H` of dimension at least
two, `A ∈ L(H)`, `S = (A + A*)/2`, and a nonempty, symmetric, bounded
`Φ ⊆ H*` with `q(u) = sup_{φ ∈ Φ} φ(u)`,
`sup_{u ∈ S_H} (‖S u‖ + q(u)) ≤ c⁻¹ sup_{u ∈ S_H} (|⟪A u, u⟫| + q(u))`. -/
theorem hilbert_row_inequality (H : Type u_2) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H)
    (A S : H →L[ℝ] H) (hS : S = (2 : ℝ)⁻¹ • (A + ContinuousLinearMap.adjoint A))
    (Φ : Set (H →L[ℝ] ℝ)) (hne : Φ.Nonempty) (hsymm : ∀ φ ∈ Φ, -φ ∈ Φ)
    (hbdd : Bornology.IsBounded Φ) :
    sSup {a : ℝ | ∃ u : H, ‖u‖ = 1 ∧ a = ‖S u‖ + dualSetSup Φ u} ≤
      (Real.sqrt (243 / 343))⁻¹ *
        sSup {a : ℝ | ∃ u : H, ‖u‖ = 1 ∧
          a = |@inner ℝ _ _ (A u) u| + dualSetSup Φ u} := by
  sorry

/-- Lemma 21 (lem:fold), folding: for Banach spaces `Y, W` with `n(W) > 0`,
(1) in `Y ⊕∞ W`, `R_W ≥ n(W) ‖[T₂₁ T₂₂]‖`, and
(2) in `Y ⊕₁ W`, `C_W ≥ n(W) sup_{w ∈ S_W} (‖T₁₂ w‖ + ‖T₂₂ w‖)`. -/
theorem folding_supSum_oneSum (Y : Type u_3) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : Type u_4) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace Y] [CompleteSpace W] (hW : 0 < numericalIndex W) :
    (∀ T : (Y × W) →L[ℝ] (Y × W),
      numericalIndex W * ‖(supBlock21 T).coprod (supBlock22 T)‖ ≤
        rowRadius (supBlock22 T) (supBlock21 T)) ∧
    (∀ T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W),
      numericalIndex W * colNorm (oneBlock12 T) (oneBlock22 T) ≤
        colRadius (oneBlock22 T) (oneBlock12 T)) := by
  sorry

/-- Lemma 22 (lem:witness): for orthonormal `e₁, e₂ ∈ H`, a norming pair
`(w₁, w₁*)` of `W`, `A y = 7⟪y, e₁⟫e₁ - ⟪y, e₂⟫e₂`,
`T (y, w) = (A y + 8 w₁*(w) e₂, 0)` on `H ⊕∞ W` and
`T' (y, w) = (A y, 8⟪y, e₂⟫ w₁)` on `H ⊕₁ W`: `v(T) = v(T') = 9` and
`‖T + Z‖ = ‖T' + Z‖ = 7√21/3 = 7√(7/3)`, hence `n'(X) ≤ c` for both sums. -/
theorem witness_supSum_oneSum (H : Type u_2) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Type u_4) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (e₁ e₂ : H) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : @inner ℝ _ _ e₁ e₂ = 0) (w₁ : W) (w₁' : W →L[ℝ] ℝ)
    (hw : IsNormingPair w₁ w₁')
    (T : (H × W) →L[ℝ] (H × W))
    (hT : ∀ (y : H) (w : W), T (y, w) =
      ((7 * @inner ℝ _ _ y e₁) • e₁ - (@inner ℝ _ _ y e₂) • e₂ + (8 * w₁' w) • e₂, 0))
    (T' : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W))
    (hT' : ∀ (y : H) (w : W), T' (WithLp.toLp (p := 1) ((y, w) : H × W)) =
      WithLp.toLp (p := 1)
        (((7 * @inner ℝ _ _ y e₁) • e₁ - (@inner ℝ _ _ y e₂) • e₂,
          (8 * @inner ℝ _ _ y e₂) • w₁) : H × W)) :
    numericalRadius T = 9 ∧ numericalRadius T' = 9 ∧
      quotientNorm T = 7 * Real.sqrt 21 / 3 ∧ quotientNorm T' = 7 * Real.sqrt 21 / 3 ∧
      7 * Real.sqrt 21 / 3 = 7 * Real.sqrt (7 / 3) ∧
      secondNumericalIndex (H × W) ≤ Real.sqrt (243 / 343) ∧
      secondNumericalIndex (WithLp 1 (H × W)) ≤ Real.sqrt (243 / 343) := by
  sorry

end SupportingLemmas

end SecondNumericalIndexOfRealHilbertSupAndS
