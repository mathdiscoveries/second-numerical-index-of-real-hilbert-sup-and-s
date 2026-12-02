/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Hilbert-space reduction shared by the sup-sum and sum-norm cases

* generic bounds for `numericalRadius`, `quotientNorm` and `secondNumericalIndex`;
* `planar_reduction`: the adjoint-free compression of a Hilbert-space row or
  column to the planar support bound `PlanarBound`;
* the skew part of an operator and antisymmetry from a vanishing quadratic form;
* the extremal witness blocks `witnessS`, `witnessB`, their two test-vector
  pairs and the scalar inequalities they satisfy.

`PlanarBound` is the coordinate form of the planar support bound
at the first basis vector; the headline theorems discharge it.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

/-- The planar support bound at the first basis vector, in coordinates: a planar
quadratic row bounded by `V` on the unit circle has every support value at
`(1, 0)` bounded by `√(343/243) · V`. -/
def PlanarBound : Prop :=
  ∀ xx xy yy bx bY V : ℝ,
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      |xx * x ^ 2 + 2 * xy * x * y + yy * y ^ 2 + bx * x + bY * y| ≤ V) →
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      |xx * x + xy * y + bx| ≤ Real.sqrt (343 / 243) * V

theorem sqrt_ratio_inv : (Real.sqrt (343 / 243))⁻¹ = Real.sqrt (243 / 343) := by
  rw [← Real.sqrt_inv]; norm_num

theorem sqrt_ratio_pos : 0 < Real.sqrt (343 / 243) := Real.sqrt_pos.mpr (by norm_num)

/-- The sharp constant in closed form. -/
theorem sqrt_index_eq : Real.sqrt (243 / 343) = 9 * Real.sqrt 21 / 49 := by
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  rw [show (243 / 343 : ℝ) = (9 * Real.sqrt 21 / 49) ^ 2 by rw [div_pow, mul_pow, h21]; norm_num]
  exact Real.sqrt_sq (by positivity)

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem numericalRadius_bddAbove (T : X →L[ℝ] X) :
    BddAbove {a : ℝ | ∃ (x : X) (f : X →L[ℝ] ℝ), IsNormingPair x f ∧ a = |f (T x)|} := by
  refine ⟨‖T‖, ?_⟩
  rintro a ⟨x, f, h, rfl⟩
  have hf := f.le_opNorm (T x)
  have hx := T.le_opNorm x
  rw [Real.norm_eq_abs, h.2.1, one_mul] at hf
  rw [h.1, mul_one] at hx
  exact hf.trans hx

theorem le_numericalRadius (T : X →L[ℝ] X) {x : X} {f : X →L[ℝ] ℝ}
    (h : IsNormingPair x f) : |f (T x)| ≤ numericalRadius T :=
  le_csSup (numericalRadius_bddAbove T) ⟨x, f, h, rfl⟩

theorem numericalRadius_nonneg (T : X →L[ℝ] X) : 0 ≤ numericalRadius T := by
  apply Real.sSup_nonneg
  rintro a ⟨x, f, _, rfl⟩
  exact abs_nonneg _

theorem numericalRadius_le_of {T : X →L[ℝ] X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (x : X) (f : X →L[ℝ] ℝ), IsNormingPair x f → |f (T x)| ≤ M) :
    numericalRadius T ≤ M := by
  apply Real.sSup_le _ hM
  rintro a ⟨x, f, hxf, rfl⟩
  exact h x f hxf

theorem numericalRadius_zero' : numericalRadius (0 : X →L[ℝ] X) = 0 :=
  le_antisymm (numericalRadius_le_of le_rfl fun x f _ => by simp) (numericalRadius_nonneg _)

theorem quotientNorm_le {T K : X →L[ℝ] X} (hK : numericalRadius K = 0) :
    quotientNorm T ≤ ‖T - K‖ := by
  unfold quotientNorm
  refine csInf_le ⟨0, ?_⟩ ⟨K, hK, rfl⟩
  rintro a ⟨S, _, rfl⟩
  exact norm_nonneg _

theorem le_quotientNorm {T : X →L[ℝ] X} {m : ℝ}
    (h : ∀ K : X →L[ℝ] X, numericalRadius K = 0 → m ≤ ‖T - K‖) : m ≤ quotientNorm T := by
  unfold quotientNorm
  refine le_csInf ⟨‖T - 0‖, 0, numericalRadius_zero', rfl⟩ ?_
  rintro a ⟨K, hK, rfl⟩
  exact h K hK

theorem secondNumericalIndex_le {T : X →L[ℝ] X} (hT : quotientNorm T = 1) :
    secondNumericalIndex X ≤ numericalRadius T := by
  unfold secondNumericalIndex
  refine csInf_le ⟨0, ?_⟩ ⟨T, hT, rfl⟩
  rintro a ⟨S, _, rfl⟩
  exact numericalRadius_nonneg S

/-- A uniform bound `quotientNorm ≤ κ · numericalRadius` gives `κ⁻¹ ≤ n′`. -/
theorem inv_le_secondNumericalIndex {κ : ℝ} (hκ : 0 < κ)
    (hne : ∃ T : X →L[ℝ] X, quotientNorm T = 1)
    (h : ∀ T : X →L[ℝ] X, quotientNorm T ≤ κ * numericalRadius T) :
    κ⁻¹ ≤ secondNumericalIndex X := by
  obtain ⟨T₀, hT₀⟩ := hne
  unfold secondNumericalIndex
  refine le_csInf ⟨_, T₀, hT₀, rfl⟩ ?_
  rintro a ⟨T, hT, rfl⟩
  have h1 : 1 ≤ κ * numericalRadius T := by simpa [hT] using h T
  calc κ⁻¹ = κ⁻¹ * 1 := (mul_one _).symm
    _ ≤ κ⁻¹ * (κ * numericalRadius T) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hκ.le)
    _ = numericalRadius T := inv_mul_cancel_left₀ hκ.ne' _

omit [NormedSpace ℝ X] in
theorem norm_eq_one_of_sq {v : X} (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg v), h, Real.sqrt_one]

end Generic

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_unit_perp (hdim : 2 ≤ Module.rank ℝ H) {w : H} (hw : ‖w‖ = 1) :
    ∃ e : H, ‖e‖ = 1 ∧ ⟪w, e⟫_ℝ = 0 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank
    (Cardinal.one_lt_two.trans_le hdim) hw0
  have hne : y - ⟪w, y⟫_ℝ • w ≠ 0 := by
    intro h0
    have h := (LinearIndependent.pair_iff.mp hy) (-⟪w, y⟫_ℝ) 1
      (by rw [neg_smul, one_smul, neg_add_eq_sub]; exact h0)
    exact one_ne_zero h.2
  have hperp : ⟪w, y - ⟪w, y⟫_ℝ • w⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
    ring
  refine ⟨‖y - ⟪w, y⟫_ℝ • w‖⁻¹ • (y - ⟪w, y⟫_ℝ • w), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · rw [real_inner_smul_right, hperp, mul_zero]

theorem exists_unit (hdim : 2 ≤ Module.rank ℝ H) : ∃ e : H, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ : ∃ x : H, x ≠ 0 :=
    rank_pos_iff_exists_ne_zero.mp ((zero_lt_one.trans Cardinal.one_lt_two).trans_le hdim)
  exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

/-- An orthonormal pair, from the dimension premise. -/
theorem exists_orthonormal_pair (hdim : 2 ≤ Module.rank ℝ H) :
    ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 := by
  obtain ⟨e₁, h₁⟩ := exists_unit hdim
  obtain ⟨e₂, h₂, h₁₂⟩ := exists_unit_perp hdim h₁
  exact ⟨e₁, e₂, h₁, h₂, h₁₂⟩

/-- Every vector lies in a plane spanned by a given unit vector and a unit vector
orthogonal to it. -/
theorem exists_frame (hdim : 2 ≤ Module.rank ℝ H) {w : H} (hw : ‖w‖ = 1) (x : H) :
    ∃ e : H, ‖e‖ = 1 ∧ ⟪w, e⟫_ℝ = 0 ∧ x = ⟪w, x⟫_ℝ • w + ⟪e, x⟫_ℝ • e := by
  by_cases hx : x - ⟪w, x⟫_ℝ • w = 0
  · obtain ⟨e, he, hwe⟩ := exists_unit_perp hdim hw
    refine ⟨e, he, hwe, ?_⟩
    have hx' : x = ⟪w, x⟫_ℝ • w := sub_eq_zero.mp hx
    have h0 : ⟪e, x⟫_ℝ = 0 := by
      rw [hx', real_inner_smul_right, real_inner_comm w e, hwe, mul_zero]
    rw [h0, zero_smul, add_zero]
    exact hx'
  · have hr0 : ‖x - ⟪w, x⟫_ℝ • w‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨‖x - ⟪w, x⟫_ℝ • w‖⁻¹ • (x - ⟪w, x⟫_ℝ • w), ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0]
    · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hw]
      ring
    · have hdx : ⟪x - ⟪w, x⟫_ℝ • w, x⟫_ℝ = ‖x - ⟪w, x⟫_ℝ • w‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_smul, hw, real_inner_comm w x, Real.norm_eq_abs,
          mul_one, sq_abs]
        ring
      have hc : ‖x - ⟪w, x⟫_ℝ • w‖⁻¹ * ‖x - ⟪w, x⟫_ℝ • w‖ ^ 2 * ‖x - ⟪w, x⟫_ℝ • w‖⁻¹ = 1 := by
        rw [sq, mul_assoc, mul_assoc, mul_inv_cancel₀ hr0, mul_one, inv_mul_cancel₀ hr0]
      rw [real_inner_smul_left, hdx, smul_smul, hc, one_smul]
      abel

theorem norm_sq_pair {w e : H} (hw : ‖w‖ = 1) (he : ‖e‖ = 1) (hwe : ⟪w, e⟫_ℝ = 0) (p q : ℝ) :
    ‖p • w + q • e‖ ^ 2 = p ^ 2 + q ^ 2 := by
  have h1 : ‖p • w‖ = |p| := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
  have h2 : ‖q • e‖ = |q| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have h3 : ⟪p • w, q • e⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hwe]
    ring
  rw [norm_add_sq_real, h1, h2, h3, sq_abs, sq_abs]
  ring

/-- Bessel's inequality for an orthonormal pair. -/
theorem inner_sq_add_le {w e : H} (hw : ‖w‖ = 1) (he : ‖e‖ = 1) (hwe : ⟪w, e⟫_ℝ = 0) (x : H) :
    ⟪w, x⟫_ℝ ^ 2 + ⟪e, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := sq_nonneg ‖x - (⟪w, x⟫_ℝ • w + ⟪e, x⟫_ℝ • e)‖
  rw [norm_sub_sq_real, norm_sq_pair hw he hwe, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm w x, real_inner_comm e x] at h
  nlinarith [h]

/-- A value affine in `t` is bounded on `[-s, s]` by its bounds at the endpoints. -/
theorem abs_affine_le {c₀ c₁ s t M : ℝ} (h₁ : |c₀ + c₁ * s| ≤ M) (h₂ : |c₀ + c₁ * -s| ≤ M)
    (ht : |t| ≤ s) : |c₀ + c₁ * t| ≤ M := by
  rw [abs_le] at h₁ h₂ ht ⊢
  rcases le_total 0 c₁ with hc | hc
  · have k₁ := mul_le_mul_of_nonneg_left ht.2 hc
    have k₂ := mul_le_mul_of_nonneg_left ht.1 hc
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · have k₁ := mul_le_mul_of_nonpos_left ht.2 hc
    have k₂ := mul_le_mul_of_nonpos_left ht.1 hc
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **Planar reduction.** If the quadratic-plus-linear form `⟪v, A v⟫ + ℓ v` is
bounded by `V` on the unit sphere, then the symmetrized pairing of a unit vector
`w` with any `x` in the unit ball, plus `ℓ w`, is bounded by `√(343/243) · V`.
No adjoint and no finite dimension enter: the plane is spanned by `w` and `x`. -/
theorem planar_reduction (hP : PlanarBound) (hdim : 2 ≤ Module.rank ℝ H)
    (A : H →L[ℝ] H) (ℓ : H →L[ℝ] ℝ) {V : ℝ}
    (hV : ∀ v : H, ‖v‖ = 1 → |⟪v, A v⟫_ℝ + ℓ v| ≤ V)
    {w x : H} (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ 1) :
    |(⟪w, A x⟫_ℝ + ⟪x, A w⟫_ℝ) / 2 + ℓ w| ≤ Real.sqrt (343 / 243) * V := by
  obtain ⟨e, he, hwe, hxe⟩ := exists_frame hdim hw x
  have hab : ⟪w, x⟫_ℝ ^ 2 + ⟪e, x⟫_ℝ ^ 2 ≤ 1 := by
    have h := inner_sq_add_le hw he hwe x
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    linarith
  generalize ⟪w, x⟫_ℝ = a at hxe hab
  generalize ⟪e, x⟫_ℝ = b at hxe hab
  subst hxe
  have hplane : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 →
      |⟪w, A w⟫_ℝ * p ^ 2 + 2 * ((⟪w, A e⟫_ℝ + ⟪e, A w⟫_ℝ) / 2) * p * q +
        ⟪e, A e⟫_ℝ * q ^ 2 + ℓ w * p + ℓ e * q| ≤ V := by
    intro p q hpq
    have hv : ‖p • w + q • e‖ = 1 := by
      apply norm_eq_one_of_sq
      rw [norm_sq_pair hw he hwe, hpq]
    have h := hV _ hv
    have hexp : ⟪p • w + q • e, A (p • w + q • e)⟫_ℝ + ℓ (p • w + q • e) =
        ⟪w, A w⟫_ℝ * p ^ 2 + 2 * ((⟪w, A e⟫_ℝ + ⟪e, A w⟫_ℝ) / 2) * p * q +
          ⟪e, A e⟫_ℝ * q ^ 2 + ℓ w * p + ℓ e * q := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul]
      ring
    rwa [hexp] at h
  have hs0 : 0 ≤ 1 - a ^ 2 := by nlinarith [sq_nonneg b]
  have hs2 : a ^ 2 + Real.sqrt (1 - a ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt hs0]
    ring
  have hbs : |b| ≤ Real.sqrt (1 - a ^ 2) := Real.abs_le_sqrt (by linarith)
  have h₁ := hP ⟪w, A w⟫_ℝ ((⟪w, A e⟫_ℝ + ⟪e, A w⟫_ℝ) / 2) ⟪e, A e⟫_ℝ (ℓ w) (ℓ e) V hplane
    a (Real.sqrt (1 - a ^ 2)) hs2
  have h₂ := hP ⟪w, A w⟫_ℝ ((⟪w, A e⟫_ℝ + ⟪e, A w⟫_ℝ) / 2) ⟪e, A e⟫_ℝ (ℓ w) (ℓ e) V hplane
    a (-Real.sqrt (1 - a ^ 2)) (by rw [neg_sq]; exact hs2)
  have htarget : (⟪w, A (a • w + b • e)⟫_ℝ + ⟪a • w + b • e, A w⟫_ℝ) / 2 + ℓ w =
      (⟪w, A w⟫_ℝ * a + ℓ w) + ((⟪w, A e⟫_ℝ + ⟪e, A w⟫_ℝ) / 2) * b := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [htarget]
  refine abs_affine_le ?_ ?_ hbs
  · convert h₁ using 2
    ring
  · convert h₂ using 2
    ring

/-- A vanishing quadratic form on the unit sphere makes the bilinear form
antisymmetric. -/
theorem inner_antisymm_of_sphere {K : H →L[ℝ] H} (hK : ∀ v : H, ‖v‖ = 1 → ⟪v, K v⟫_ℝ = 0)
    (x y : H) : ⟪x, K y⟫_ℝ = -⟪y, K x⟫_ℝ := by
  have hall : ∀ v : H, ⟪v, K v⟫_ℝ = 0 := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have h := hK (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (inv_ne_zero hn)
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' (inv_ne_zero hn)
        · exact h''
  have h := hall (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hall x, hall y] at h
  linarith

/-- The unit-ball normalization `‖y‖⁻¹ • y` pairs with `y` to `‖y‖`. -/
theorem inner_normalize_self (y : H) : ⟪‖y‖⁻¹ • y, y⟫_ℝ = ‖y‖ := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hy : ‖y‖ = 0
  · rw [hy]; simp
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]

theorem norm_normalize_le (y : H) : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  by_cases hy : ‖y‖ = 0
  · rw [hy]; simp
  · exact (inv_mul_cancel₀ hy).le

section Skew

variable [CompleteSpace H]

/-- The skew-adjoint part `(A − A†)/2`. -/
def skewPart (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (2⁻¹ : ℝ) • (A - ContinuousLinearMap.adjoint A)

theorem inner_skewPart_self (A : H →L[ℝ] H) (x : H) : ⟪x, skewPart A x⟫_ℝ = 0 := by
  simp only [skewPart, smul_apply, sub_apply,
    real_inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (A x) x]
  ring

/-- Removing the skew part leaves the symmetrized pairing. -/
theorem inner_sub_skewPart (A : H →L[ℝ] H) (w x : H) :
    ⟪w, (A - skewPart A) x⟫_ℝ = (⟪w, A x⟫_ℝ + ⟪x, A w⟫_ℝ) / 2 := by
  simp only [skewPart, sub_apply, smul_apply,
    inner_sub_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (A w) x]
  ring

end Skew

section Witness

/-! ### The extremal witness

`witnessS e₁ e₂ = 7 e₁e₁ᵀ − e₂e₂ᵀ` and `witnessB e₂ = 8 e₂e₂ᵀ` on an orthonormal
pair; the operators scaled by `√21/49` have radius `√(243/343)` and quotient
norm `1` on both sums. -/

def witnessS (e₁ e₂ : H) : H →L[ℝ] H :=
  (7 : ℝ) • (innerSL ℝ e₁).smulRight e₁ - (innerSL ℝ e₂).smulRight e₂

def witnessB (e₂ : H) : H →L[ℝ] H := (8 : ℝ) • (innerSL ℝ e₂).smulRight e₂

/-- The witness scale `√21/49`. -/
def witnessScale : ℝ := Real.sqrt 21 / 49

theorem witnessS_apply (e₁ e₂ x : H) :
    witnessS e₁ e₂ x = (7 * ⟪e₁, x⟫_ℝ) • e₁ - ⟪e₂, x⟫_ℝ • e₂ := by
  simp [witnessS, smul_smul]

theorem witnessB_apply (e₂ x : H) : witnessB e₂ x = (8 * ⟪e₂, x⟫_ℝ) • e₂ := by
  simp [witnessB, smul_smul]

theorem inner_witnessS (e₁ e₂ x y : H) :
    ⟪y, witnessS e₁ e₂ x⟫_ℝ = 7 * ⟪e₁, x⟫_ℝ * ⟪e₁, y⟫_ℝ - ⟪e₂, x⟫_ℝ * ⟪e₂, y⟫_ℝ := by
  rw [witnessS_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm e₁ y, real_inner_comm e₂ y]

theorem inner_witnessB (e₂ x y : H) :
    ⟪y, witnessB e₂ x⟫_ℝ = 8 * ⟪e₂, x⟫_ℝ * ⟪e₂, y⟫_ℝ := by
  rw [witnessB_apply, real_inner_smul_right, real_inner_comm e₂ y]

theorem witness_radius_scalar {a b c : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (hc : |c| ≤ 1) :
    |7 * a ^ 2 - b ^ 2 + 8 * b * c| ≤ 9 := by
  have hbc : |b * c| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg b) hc
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have hb1 : |b| ≤ 1 := by nlinarith [sq_abs b, abs_nonneg b]
  rw [abs_le] at hbc ⊢
  constructor
  · nlinarith [sq_nonneg a, hbc.1]
  · nlinarith [sq_nonneg (2 * |b| - 1), sq_abs b, hbc.2]

/-- The radius form of the witness is at most `9` on the unit ball. -/
theorem witness_form_le {e₁ e₂ : H} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    {x y : H} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |⟪x, witnessS e₁ e₂ x⟫_ℝ + ⟪y, witnessB e₂ x⟫_ℝ| ≤ 9 := by
  have hab : ⟪e₁, x⟫_ℝ ^ 2 + ⟪e₂, x⟫_ℝ ^ 2 ≤ 1 := by
    have h := inner_sq_add_le h₁ h₂ h₁₂ x
    nlinarith [norm_nonneg x]
  have hc : |⟪e₂, y⟫_ℝ| ≤ 1 := by
    have h := abs_real_inner_le_norm e₂ y
    rw [h₂, one_mul] at h
    linarith
  rw [inner_witnessS, inner_witnessB]
  have h := witness_radius_scalar hab hc
  convert h using 2
  ring

/-- The witness cross block is symmetric. -/
theorem inner_witnessB_comm (e₂ x y : H) : ⟪x, witnessB e₂ y⟫_ℝ = ⟪y, witnessB e₂ x⟫_ℝ := by
  rw [inner_witnessB, inner_witnessB]
  ring

theorem witness_sup_norm_scalar {a b c : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (hc : |c| ≤ 1) :
    49 * a ^ 2 + (8 * c - b) ^ 2 ≤ 343 / 3 := by
  have hc' := abs_le.mp hc
  have h2 : (8 * c - b) ^ 2 ≤ (8 + |b|) ^ 2 :=
    sq_le_sq' (by linarith [le_abs_self b, hc'.1]) (by linarith [neg_abs_le b, hc'.2])
  nlinarith [sq_nonneg (6 * |b| - 1), sq_abs b, abs_nonneg b]

theorem witness_sum_norm_scalar (a b : ℝ) :
    (Real.sqrt (49 * a ^ 2 + b ^ 2) + 8 * |b|) ^ 2 ≤ 343 / 3 * (a ^ 2 + b ^ 2) := by
  have hp := Real.sq_sqrt (show (0 : ℝ) ≤ 49 * a ^ 2 + b ^ 2 by positivity)
  nlinarith [sq_nonneg (Real.sqrt (49 * a ^ 2 + b ^ 2) - 6 * |b|), sq_abs b]

theorem norm_witnessS {e₁ e₂ : H} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (x : H) : ‖witnessS e₁ e₂ x‖ = Real.sqrt (49 * ⟪e₁, x⟫_ℝ ^ 2 + ⟪e₂, x⟫_ℝ ^ 2) := by
  have h : ‖witnessS e₁ e₂ x‖ ^ 2 = 49 * ⟪e₁, x⟫_ℝ ^ 2 + ⟪e₂, x⟫_ℝ ^ 2 := by
    rw [witnessS_apply, sub_eq_add_neg, ← neg_smul, norm_sq_pair h₁ h₂ h₁₂]
    ring
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_witnessB {e₂ : H} (h₂ : ‖e₂‖ = 1) (x : H) :
    ‖witnessB e₂ x‖ = 8 * |⟪e₂, x⟫_ℝ| := by
  rw [witnessB_apply, norm_smul, h₂, mul_one, Real.norm_eq_abs, abs_mul]
  norm_num

/-! The two test pairs. With `α = √15/6`, `β = √21/6`:
`u_σ = α e₁ + σβ e₂` and `z_σ = 7αγ e₁ − σβγ e₂` for `σ = ±1`, with `γ = √21/21`. -/

def testU (e₁ e₂ : H) (σ : ℝ) : H := (Real.sqrt 15 / 6) • e₁ + (σ * (Real.sqrt 21 / 6)) • e₂

def testZ (e₁ e₂ : H) (σ : ℝ) : H :=
  (7 * (Real.sqrt 15 / 6) * (Real.sqrt 21 / 21)) • e₁ -
    (σ * (Real.sqrt 21 / 6) * (Real.sqrt 21 / 21)) • e₂

theorem sq_sqrt15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
theorem sq_sqrt21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)

variable {e₁ e₂ : H}

theorem norm_testU (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {σ : ℝ}
    (hσ : σ ^ 2 = 1) : ‖testU e₁ e₂ σ‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [testU, norm_sq_pair h₁ h₂ h₁₂]
  linear_combination (1 / 36 : ℝ) * sq_sqrt15 + (Real.sqrt 21 ^ 2 / 36) * hσ +
    (1 / 36 : ℝ) * sq_sqrt21

theorem norm_testZ (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {σ : ℝ}
    (hσ : σ ^ 2 = 1) : ‖testZ e₁ e₂ σ‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [testZ, sub_eq_add_neg, ← neg_smul, norm_sq_pair h₁ h₂ h₁₂]
  linear_combination (49 * Real.sqrt 21 ^ 2 / 15876) * sq_sqrt15 +
    (Real.sqrt 21 ^ 4 / 15876) * hσ + ((Real.sqrt 21 ^ 2 + 756) / 15876) * sq_sqrt21

/-- Inner products of the witness test vectors with the basis. -/
theorem inner_e₁_testU (h₁ : ‖e₁‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (σ : ℝ) :
    ⟪e₁, testU e₁ e₂ σ⟫_ℝ = Real.sqrt 15 / 6 := by
  rw [testU, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h₁, h₁₂]
  ring

theorem inner_e₂_testU (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (σ : ℝ) :
    ⟪e₂, testU e₁ e₂ σ⟫_ℝ = σ * (Real.sqrt 21 / 6) := by
  rw [testU, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h₂, real_inner_comm, h₁₂]
  ring

theorem inner_e₁_testZ (h₁ : ‖e₁‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (σ : ℝ) :
    ⟪e₁, testZ e₁ e₂ σ⟫_ℝ = 7 * (Real.sqrt 15 / 6) * (Real.sqrt 21 / 21) := by
  rw [testZ, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h₁, h₁₂]
  ring

theorem inner_e₂_testZ (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (σ : ℝ) :
    ⟪e₂, testZ e₁ e₂ σ⟫_ℝ = -(σ * (Real.sqrt 21 / 6) * (Real.sqrt 21 / 21)) := by
  rw [testZ, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h₂, real_inner_comm, h₁₂]
  ring

/-- `⟪u_σ, S₀ z_σ⟫ = √21`, the same for both signs. -/
theorem inner_testU_witnessS (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ⟪testU e₁ e₂ σ, witnessS e₁ e₂ (testZ e₁ e₂ σ)⟫_ℝ = Real.sqrt 21 := by
  rw [inner_witnessS, inner_e₁_testZ h₁ h₁₂, inner_e₂_testZ h₂ h₁₂, inner_e₁_testU h₁ h₁₂,
    inner_e₂_testU h₂ h₁₂]
  linear_combination (49 * Real.sqrt 21 / 756) * sq_sqrt15 + (Real.sqrt 21 ^ 3 / 756) * hσ +
    (Real.sqrt 21 / 756) * sq_sqrt21

/-- The cross-block value `8β` on the matching sign. -/
theorem inner_testU_witnessB (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {σ : ℝ}
    (hσ : σ ^ 2 = 1) :
    ⟪testU e₁ e₂ σ, witnessB e₂ (σ • e₂)⟫_ℝ = 8 * (Real.sqrt 21 / 6) := by
  rw [inner_witnessB, real_inner_smul_right, real_inner_self_eq_norm_sq, h₂,
    inner_e₂_testU h₂ h₁₂]
  linear_combination (8 * (Real.sqrt 21 / 6)) * hσ

/-- The witness scale times the two contributions is exactly one. -/
theorem witnessScale_identity :
    witnessScale * (Real.sqrt 21 + 8 * (Real.sqrt 21 / 6)) = 1 := by
  rw [witnessScale]
  linear_combination (1 / 21 : ℝ) * sq_sqrt21

/-- The skew terms of the two test pairs cancel. -/
theorem skew_testPair_cancel (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) {K : H →L[ℝ] H}
    (hK : ∀ v : H, ‖v‖ = 1 → ⟪v, K v⟫_ℝ = 0) :
    ⟪testU e₁ e₂ 1, K (testZ e₁ e₂ 1)⟫_ℝ + ⟪testU e₁ e₂ (-1), K (testZ e₁ e₂ (-1))⟫_ℝ = 0 := by
  have k₁₁ : ⟪e₁, K e₁⟫_ℝ = 0 := hK e₁ h₁
  have k₂₂ : ⟪e₂, K e₂⟫_ℝ = 0 := hK e₂ h₂
  have k₂₁ : ⟪e₂, K e₁⟫_ℝ = -⟪e₁, K e₂⟫_ℝ := inner_antisymm_of_sphere hK e₂ e₁
  simp only [testU, testZ, map_sub, map_smul, inner_add_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, k₁₁, k₂₂, k₂₁]
  ring

end Witness

end Hilbert

end SecondNumericalIndexOfRealHilbertSupAndS
