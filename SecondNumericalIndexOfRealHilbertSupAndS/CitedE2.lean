/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.RangeE2
public import SecondNumericalIndexOfRealHilbertSupAndS.CitedE1
public import SecondNumericalIndexOfRealHilbertSupAndS.GenBlocks
public import SecondNumericalIndexOfRealHilbertSupAndS.IndexBasics
public import SecondNumericalIndexOfRealHilbertSupAndS.IndexFinDim
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# An infinite-dimensional real Banach space with second numerical index zero

This proves the cited hypothesis `ExistsSecondNumericalIndexZero` (Kim, Lee,
Martín and Merí 2016, Example 3.2, built from Martín and Payá 2000,
Example 3(b)), the Spec theorem
`exists_infiniteDimensional_secondNumericalIndex_eq_zero`, and with it
Corollary cor:range with no hypotheses.

The space is the `ℓ₁`-sum `X = ℓ₁(E)` of a sequence of real normed spaces `E k`
with `n(E k) > 0` and `n(E k) → 0`; for the theorem, `E k` is a plane
`Plane s_k` with `n(E k) = 1 / (k + 1)`, which exists by the intermediate value
theorem for `s ↦ n(Plane s)` (the route to DMPW 1970, Theorem 3.6). Write `ι_k` for the
coordinate injection and `P_k` for the coordinate projection. The route needs
neither `Z(X) = {0}` nor a density argument.

1. For `R : E k → E k` with `‖R‖ = 1`, put `T = ι_k R P_k`; then `‖T‖ ≤ 1`.
2. `q(T) = 1`. If `v(K) = 0` then the compression `P_k K ι_k` has numerical
   radius zero, because a norming pair `(u, φ)` of `E k` gives the norming pair
   `(ι_k u, φ P_k)` of `X`. As `n(E k) > 0`, the compression is zero, so
   `‖T − K‖ ≥ ‖P_k (T − K) ι_k‖ = ‖R‖ = 1`.
3. `v(T) ≤ v(R)`. For a norming pair `(x, f)` of `X`, the `ℓ₁` identity
   `‖x‖ = ‖x_k‖ + ‖x − ι_k x_k‖` forces `f (ι_k x_k) = ‖x_k‖`, so `f ι_k` attains
   its norm at `x_k` and `|f (T x)| ≤ ‖x_k‖ v(R) ≤ v(R)`.
4. Choosing `R` with `v(R) < n(E k) + δ` gives `n'(X) ≤ v(T) < n(E k) + δ` for
   every `k` and `δ > 0`, so `n'(X) = 0`.
5. `X` is complete and nonzero, and it is not finite-dimensional because every
   nonzero finite-dimensional space has `n' > 0` (KLMM16, Proposition 3.1,
   `Index.secondNumericalIndex_pos_of_finiteDimensional`).
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

namespace L1Sum

/-! ### Coordinates of the `ℓ₁`-sum -/

section Coordinates

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]

/-- The coordinate injection `ι_k : E k → ℓ₁(E)`. -/
def inj (k : ℕ) : E k →L[ℝ] lp E 1 := lp.singleContinuousLinearMap ℝ E 1 k

/-- The coordinate projection `P_k : ℓ₁(E) → E k`. -/
def proj (k : ℕ) : lp E 1 →L[ℝ] E k where
  toFun x := x k
  map_add' x y := by simp only [lp.coeFn_add, Pi.add_apply]
  map_smul' c x := by simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
  cont := (lp.lipschitzWith_one_eval (E := E) 1 k).continuous

theorem inj_apply (k : ℕ) (u : E k) : inj k u = lp.single 1 k u :=
  lp.singleContinuousLinearMap_apply k u

theorem proj_apply (k : ℕ) (x : lp E 1) : proj k x = x k := rfl

theorem inj_apply_self (k : ℕ) (u : E k) : (inj k u : lp E 1) k = u := by
  rw [inj_apply]
  exact lp.single_apply_self 1 k u

theorem proj_inj (k : ℕ) (u : E k) : proj k (inj k u) = u := by
  rw [proj_apply, inj_apply_self]

theorem norm_inj (k : ℕ) (u : E k) : ‖(inj k u : lp E 1)‖ = ‖u‖ := by
  rw [inj_apply]
  exact lp.norm_single zero_lt_one k u

omit [∀ k, NormedSpace ℝ (E k)] in
theorem norm_apply_le (k : ℕ) (x : lp E 1) : ‖x k‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm one_ne_zero x k

/-- The `ℓ₁` identity `‖x‖ = ‖x_k‖ + ‖x − ι_k x_k‖`. -/
theorem norm_eq_add (x : lp E 1) (k : ℕ) : ‖x‖ = ‖x k‖ + ‖x - inj k (x k)‖ := by
  have h := lp.norm_sub_norm_compl_sub_single (p := 1) (by simp) x {k}
  simp only [ENNReal.toReal_one, Real.rpow_one, Finset.sum_singleton] at h
  rw [inj_apply]
  linarith

/-- A norming pair `(u, φ)` of `E k` gives the norming pair `(ι_k u, φ P_k)` of
`ℓ₁(E)`. -/
theorem isNormingPair_inj {k : ℕ} {u : E k} {φ : E k →L[ℝ] ℝ} (h : IsNormingPair u φ) :
    IsNormingPair (inj k u) (φ.comp (proj k)) := by
  have hval : (φ.comp (proj k)) (inj k u) = 1 := by
    rw [ContinuousLinearMap.comp_apply, proj_inj]
    exact h.2.2
  have hu : ‖(inj k u : lp E 1)‖ = 1 := by
    rw [norm_inj]
    exact h.1
  refine ⟨hu, le_antisymm ?_ ?_, hval⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [ContinuousLinearMap.comp_apply, one_mul]
    calc ‖φ (proj k x)‖ ≤ ‖φ‖ * ‖proj k x‖ := φ.le_opNorm _
      _ = ‖x k‖ := by rw [h.2.1, one_mul, proj_apply]
      _ ≤ ‖x‖ := norm_apply_le k x
  · have h1 := (φ.comp (proj k)).le_opNorm (inj k u)
    rw [hval, hu, mul_one, norm_one] at h1
    exact h1

/-- A norming pair `(x, f)` of `ℓ₁(E)` has `f (ι_k x_k) = ‖x_k‖` for every `k`. -/
theorem apply_inj_eq_norm {x : lp E 1} {f : lp E 1 →L[ℝ] ℝ} (h : IsNormingPair x f)
    (k : ℕ) : f (inj k (x k)) = ‖x k‖ := by
  have hf : ∀ z : lp E 1, f z ≤ ‖z‖ := fun z => by
    have h0 := f.le_opNorm z
    rw [h.2.1, one_mul, Real.norm_eq_abs] at h0
    exact (le_abs_self _).trans h0
  have h1 := hf (inj k (x k))
  have h2 := hf (x - inj k (x k))
  rw [norm_inj] at h1
  rw [map_sub] at h2
  have h3 := norm_eq_add x k
  have h4 : f x = 1 := h.2.2
  have h5 : ‖x‖ = 1 := h.1
  linarith

/-- The compression `P_k A ι_k` has norm at most `‖A‖`. -/
theorem norm_compress_le (k : ℕ) (A : lp E 1 →L[ℝ] lp E 1) :
    ‖(proj k).comp (A.comp (inj k))‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u => ?_
  simp only [ContinuousLinearMap.comp_apply]
  calc ‖proj k (A (inj k u))‖ = ‖(A (inj k u)) k‖ := by rw [proj_apply]
    _ ≤ ‖A (inj k u)‖ := norm_apply_le k _
    _ ≤ ‖A‖ * ‖(inj k u : lp E 1)‖ := A.le_opNorm _
    _ = ‖A‖ * ‖u‖ := by rw [norm_inj]

/-- If `v(K) = 0` on `ℓ₁(E)` then its compression to `E k` has `v = 0`. -/
theorem numericalRadius_compress_eq_zero {K : lp E 1 →L[ℝ] lp E 1}
    (hK : numericalRadius K = 0) (k : ℕ) :
    numericalRadius ((proj k).comp (K.comp (inj k))) = 0 := by
  refine le_antisymm (numericalRadius_le_of le_rfl fun u φ h => ?_) (numericalRadius_nonneg _)
  have h1 := le_numericalRadius K (isNormingPair_inj h)
  rw [hK] at h1
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  exact h1

end Coordinates

/-! ### The block operator `T = ι_k R P_k` -/

section Block

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]

/-- The block operator `T = ι_k R P_k` on `ℓ₁(E)`. -/
def blockOp (k : ℕ) (R : E k →L[ℝ] E k) : lp E 1 →L[ℝ] lp E 1 :=
  (inj k).comp (R.comp (proj k))

theorem blockOp_apply (k : ℕ) (R : E k →L[ℝ] E k) (x : lp E 1) :
    blockOp k R x = inj k (R (x k)) := rfl

theorem norm_blockOp_le (k : ℕ) (R : E k →L[ℝ] E k) : ‖blockOp k R‖ ≤ ‖R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun x => ?_
  rw [blockOp_apply, norm_inj]
  calc ‖R (x k)‖ ≤ ‖R‖ * ‖x k‖ := R.le_opNorm _
    _ ≤ ‖R‖ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_apply_le k x) (norm_nonneg R)

/-- `P_k T ι_k = R`. -/
theorem compress_blockOp (k : ℕ) (R : E k →L[ℝ] E k) :
    (proj k).comp ((blockOp k R).comp (inj k)) = R := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, blockOp_apply, inj_apply_self, proj_inj]

/-- `q(T) = 1` when `‖R‖ = 1` and `n(E k) > 0`. -/
theorem quotientNorm_blockOp {k : ℕ} (hn : 0 < numericalIndex (E k)) {R : E k →L[ℝ] E k}
    (hR : ‖R‖ = 1) : quotientNorm (blockOp k R) = 1 := by
  refine le_antisymm ?_ (le_quotientNorm fun K hK => ?_)
  · calc quotientNorm (blockOp k R) ≤ ‖blockOp k R - 0‖ := quotientNorm_le numericalRadius_zero'
      _ = ‖blockOp k R‖ := by rw [sub_zero]
      _ ≤ ‖R‖ := norm_blockOp_le k R
      _ = 1 := hR
  · have hKk : (proj k).comp (K.comp (inj k)) = 0 :=
      Index.eq_zero_of_numericalRadius_eq_zero hn (numericalRadius_compress_eq_zero hK k)
    have hc : (proj k).comp ((blockOp k R - K).comp (inj k)) = R := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hKk, sub_zero,
        compress_blockOp]
    have h := norm_compress_le k (blockOp k R - K)
    rw [hc, hR] at h
    exact h

/-- `v(T) ≤ v(R)`. -/
theorem numericalRadius_blockOp_le (k : ℕ) (R : E k →L[ℝ] E k) :
    numericalRadius (blockOp k R) ≤ numericalRadius R := by
  refine numericalRadius_le_of (numericalRadius_nonneg R) fun x f h => ?_
  have hg : ‖f.comp (inj k)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [ContinuousLinearMap.comp_apply]
    calc ‖f (inj k u)‖ ≤ ‖f‖ * ‖(inj k u : lp E 1)‖ := f.le_opNorm _
      _ = 1 * ‖u‖ := by rw [h.2.1, norm_inj]
  have hgy : (f.comp (inj k)) (x k) = ‖x k‖ := by
    rw [ContinuousLinearMap.comp_apply]
    exact apply_inj_eq_norm h k
  have h1 := Gen.abs_apply_le_of_norm_le_one hg hgy R
  rw [ContinuousLinearMap.comp_apply] at h1
  have h2 : ‖x k‖ ≤ 1 := (norm_apply_le k x).trans_eq h.1
  rw [blockOp_apply]
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (numericalRadius_nonneg R)).trans_eq
    (one_mul _))

end Block

/-! ### Second numerical index zero -/

/-- Some `R` with `‖R‖ = 1` has `v(R) < n(W) + δ`. -/
theorem exists_norm_eq_one_numericalRadius_lt (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Nontrivial W] {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : W →L[ℝ] W, ‖R‖ = 1 ∧ numericalRadius R < numericalIndex W + δ := by
  have hne : {a : ℝ | ∃ T : W →L[ℝ] W, ‖T‖ = 1 ∧ a = numericalRadius T}.Nonempty :=
    ⟨_, ContinuousLinearMap.id ℝ W, ContinuousLinearMap.norm_id, rfl⟩
  have hlt : sInf {a : ℝ | ∃ T : W →L[ℝ] W, ‖T‖ = 1 ∧ a = numericalRadius T} <
      numericalIndex W + δ :=
    lt_add_of_pos_right _ hδ
  obtain ⟨a, ⟨R, hR, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨R, hR, ha⟩

section Sum

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]

/-- The `ℓ₁`-sum of a sequence of real normed spaces with positive numerical
indices tending to zero has second numerical index zero. -/
theorem secondNumericalIndex_lp_one_eq_zero [∀ k, Nontrivial (E k)]
    (hpos : ∀ k, 0 < numericalIndex (E k))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ k, numericalIndex (E k) < ε) :
    secondNumericalIndex (lp E 1) = 0 := by
  refine le_antisymm ?_ (Index.secondNumericalIndex_nonneg _)
  by_contra hcon
  have hε : 0 < secondNumericalIndex (lp E 1) := not_le.mp hcon
  obtain ⟨k, hk⟩ := hlim (secondNumericalIndex (lp E 1) / 2) (half_pos hε)
  obtain ⟨R, hR, hv⟩ := exists_norm_eq_one_numericalRadius_lt (E k) (half_pos hε)
  have h1 := secondNumericalIndex_le (quotientNorm_blockOp (hpos k) hR)
  have h2 := numericalRadius_blockOp_le k R
  linarith

/-- The `ℓ₁`-sum of a sequence of nonzero spaces is nonzero. -/
theorem nontrivial_lp_one [Nontrivial (E 0)] : Nontrivial (lp E 1) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E 0)
  refine ⟨⟨inj (E := E) 0 u, 0, fun h => hu ?_⟩⟩
  calc u = proj 0 (inj (E := E) 0 u) := (proj_inj (E := E) 0 u).symm
    _ = proj 0 (0 : lp E 1) := by rw [h]
    _ = 0 := map_zero _

end Sum

end L1Sum

namespace TwoDim

instance finiteDimensional_plane (s : ℝ) : FiniteDimensional ℝ (Plane s) :=
  (toVec s).symm.finiteDimensional

instance completeSpace_plane (s : ℝ) : CompleteSpace (Plane s) :=
  FiniteDimensional.complete ℝ (Plane s)

/-- A sequence of planes with `n(Plane s_k) = 1 / (k + 1)`. -/
theorem exists_planeParam :
    ∃ s : ℕ → ℝ, ∀ k : ℕ, numericalIndex (Plane (s k)) = 1 / ((k : ℝ) + 1) := by
  have h : ∀ k : ℕ, ∃ s : ℝ, numericalIndex (Plane s) = 1 / ((k : ℝ) + 1) := fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    obtain ⟨s, -, hs⟩ := exists_plane_numericalIndex_eq (t := 1 / ((k : ℝ) + 1))
      (by positivity) ((div_le_one hk1).mpr (by linarith))
    exact ⟨s, hs⟩
  choose s hs using h
  exact ⟨s, hs⟩

end TwoDim

open TwoDim L1Sum

/-- KLMM16, Example 3.2: the `ℓ₁`-sum of the planes `Plane s_k` with
`n(Plane s_k) = 1 / (k + 1)` is a nonzero, infinite-dimensional real Banach
space with second numerical index zero. -/
theorem exists_complete_nontrivial_infiniteDimensional_secondNumericalIndex_eq_zero :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ Nontrivial X ∧ ¬ FiniteDimensional ℝ X ∧
        secondNumericalIndex X = 0 := by
  obtain ⟨s, hs⟩ := exists_planeParam
  have h0 : secondNumericalIndex (lp (fun k => Plane (s k)) 1) = 0 :=
    secondNumericalIndex_lp_one_eq_zero (E := fun k => Plane (s k))
      (fun k => by
        show 0 < numericalIndex (Plane (s k))
        rw [hs]
        positivity)
      (fun ε hε => by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        refine ⟨k, ?_⟩
        show numericalIndex (Plane (s k)) < ε
        rw [hs]
        exact hk)
  have hnt : Nontrivial (lp (fun k => Plane (s k)) 1) := nontrivial_lp_one
  refine ⟨lp (fun k => Plane (s k)) 1, inferInstance, inferInstance, inferInstance, hnt,
    fun hfin => ?_, h0⟩
  exact (Index.secondNumericalIndex_pos_of_finiteDimensional hfin).ne' h0

/-- KLMM16, Example 3.2 (built from Martín and Payá 2000, Example 3(b)): some
infinite-dimensional real Banach space has second numerical index zero. -/
theorem exists_infiniteDimensional_secondNumericalIndex_eq_zero :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧ secondNumericalIndex X = 0 := by
  obtain ⟨X, i₁, i₂, hc, -, hfin, h0⟩ :=
    exists_complete_nontrivial_infiniteDimensional_secondNumericalIndex_eq_zero
  exact ⟨X, i₁, i₂, hc, hfin, h0⟩

/-- The cited hypothesis `ExistsSecondNumericalIndexZero` of cor:range, proved. -/
theorem existsSecondNumericalIndexZero : ExistsSecondNumericalIndexZero := by
  obtain ⟨X, i₁, i₂, hc, hnt, -, h0⟩ :=
    exists_complete_nontrivial_infiniteDimensional_secondNumericalIndex_eq_zero
  exact ⟨X, i₁, i₂, hc, hnt, h0⟩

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
        FiniteDimensional ℝ X → 0 < secondNumericalIndex X) :=
  secondNumericalIndex_range.{u} twoDimNumericalIndexValues existsSecondNumericalIndexZero

end SecondNumericalIndexOfRealHilbertSupAndS
