/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.ReductionCore
public import SecondNumericalIndexOfRealHilbertSupAndS.Planar

/-!
# The sup sum `H × H`

`planarBound` discharges `PlanarBound` from the planar support theorem
`Row.abs_support_le`. Each row of an operator on `H × H` (sup norm) is a
quadratic-plus-linear form on the sphere of `H`, so `planar_reduction` bounds the
operator minus the skew parts of its diagonal blocks by `√(343/243)` times its
numerical radius. The witness `witnessSup` has quotient norm `1` and numerical
radius `√(243/343)`. Hence `secondNumericalIndex (H × H) = √(243/343)`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

/-- The coordinate planar bound, from the planar support theorem at `(1, 0)`. -/
theorem planarBound : PlanarBound := by
  intro xx xy yy bx bY V hV x y hxy
  have hb : ∀ z : ContactSplit.Point, |(Row.mk xx xy yy bx bY).eval z| ≤ V := by
    intro z
    have h := hV z.x z.y z.unit_sq
    convert h using 2
    simp only [Row.eval, Row.support]
    ring
  have h := Row.abs_support_le ⟨xx, xy, yy, bx, bY⟩ V hb ⟨1, 0, by norm_num⟩ ⟨x, y, hxy⟩
  convert h using 2
  simp only [Row.support]
  ring

section Helpers

theorem isNormingPair_of {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X →L[ℝ] ℝ} (hx : ‖x‖ = 1) (hfx : f x = 1) (hf : ∀ z, |f z| ≤ ‖z‖) :
    IsNormingPair x f := by
  refine ⟨hx, le_antisymm ?_ ?_, hfx⟩
  · exact f.opNorm_le_bound zero_le_one fun z => by
      rw [Real.norm_eq_abs, one_mul]
      exact hf z
  · have h := f.le_opNorm x
    rw [hfx, hx, mul_one, norm_one] at h
    exact h

theorem abs_eq_one_of_sq {σ : ℝ} (h : σ ^ 2 = 1) : |σ| = 1 :=
  (pow_eq_one_iff_of_nonneg (abs_nonneg σ) two_ne_zero).mp (by rw [sq_abs, h])

theorem witnessScale_nonneg : 0 ≤ witnessScale := by
  unfold witnessScale
  positivity

theorem witnessScale_sq : witnessScale ^ 2 = 21 / 2401 := by
  rw [witnessScale, div_pow, sq_sqrt21]
  norm_num

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem inner_self_normalize (y : H) : ⟪y, ‖y‖⁻¹ • y⟫_ℝ = ‖y‖ := by
  rw [real_inner_comm]
  exact inner_normalize_self y

theorem norm_le_of_inner_le {u : H} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w : H, ‖w‖ = 1 → ⟪w, u⟫_ℝ ≤ M) : ‖u‖ ≤ M := by
  by_cases hu : u = 0
  · rw [hu, norm_zero]
    exact hM
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have h' := h (‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    rwa [inner_normalize_self] at h'

/-- Equality in Cauchy–Schwarz against the unit ball. -/
theorem eq_smul_of_inner_eq_norm {g x : H} (hx : ‖x‖ ≤ 1) (h : ⟪g, x⟫_ℝ = ‖g‖) :
    g = ‖g‖ • x := by
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hsq : ‖g - ‖g‖ • x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, h, norm_smul, norm_norm]
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg ‖g‖)]
  have h0 : ‖g - ‖g‖ • x‖ = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem exists_inner_eq [CompleteSpace H] (φ : H →L[ℝ] ℝ) :
    ∃ g : H, ∀ v : H, ⟪g, v⟫_ℝ = φ v :=
  ⟨(InnerProductSpace.toDual ℝ H).symm φ, fun _ => InnerProductSpace.toDual_symm_apply⟩

theorem inner_witnessS_comm (e₁ e₂ x y : H) :
    ⟪x, witnessS e₁ e₂ y⟫_ℝ = ⟪y, witnessS e₁ e₂ x⟫_ℝ := by
  rw [inner_witnessS, inner_witnessS]
  ring

theorem norm_smul_e_of_sq {e : H} (he : ‖e‖ = 1) {σ : ℝ} (hσ : σ ^ 2 = 1) : ‖σ • e‖ = 1 := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_eq_one_of_sq hσ]

end Helpers

namespace SupSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Blocks and test functionals -/

def b11 (T : H × H →L[ℝ] H × H) : H →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H H).comp (T.comp (ContinuousLinearMap.inl ℝ H H))

def b12 (T : H × H →L[ℝ] H × H) : H →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H H).comp (T.comp (ContinuousLinearMap.inr ℝ H H))

def b21 (T : H × H →L[ℝ] H × H) : H →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ H H).comp (T.comp (ContinuousLinearMap.inl ℝ H H))

def b22 (T : H × H →L[ℝ] H × H) : H →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ H H).comp (T.comp (ContinuousLinearMap.inr ℝ H H))

theorem apply_fst (T : H × H →L[ℝ] H × H) (x y : H) :
    (T (x, y)).1 = b11 T x + b12 T y := by
  have h : ((x, y) : H × H) = (x, 0) + (0, y) := by simp
  rw [h, map_add, Prod.fst_add]
  simp [b11, b12]

theorem apply_snd (T : H × H →L[ℝ] H × H) (x y : H) :
    (T (x, y)).2 = b21 T x + b22 T y := by
  have h : ((x, y) : H × H) = (x, 0) + (0, y) := by simp
  rw [h, map_add, Prod.snd_add]
  simp [b21, b22]

/-- The functional `z ↦ ⟪v, z.1⟫`. -/
def testFst (v : H) : H × H →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ H H)

/-- The functional `z ↦ ⟪v, z.2⟫`. -/
def testSnd (v : H) : H × H →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ H H)

theorem testFst_apply (v : H) (z : H × H) : testFst v z = ⟪v, z.1⟫_ℝ := rfl

theorem testSnd_apply (v : H) (z : H × H) : testSnd v z = ⟪v, z.2⟫_ℝ := rfl

theorem isNormingPair_fst {v y : H} (hv : ‖v‖ = 1) (hy : ‖y‖ ≤ 1) :
    IsNormingPair ((v, y) : H × H) (testFst v) := by
  refine isNormingPair_of ?_ ?_ fun z => ?_
  · rw [Prod.norm_mk, hv]
    exact max_eq_left hy
  · show ⟪v, v⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  · rw [testFst_apply]
    calc |⟪v, z.1⟫_ℝ| ≤ ‖v‖ * ‖z.1‖ := abs_real_inner_le_norm v z.1
      _ = ‖z.1‖ := by rw [hv, one_mul]
      _ ≤ ‖z‖ := norm_fst_le z

theorem isNormingPair_snd {v y : H} (hv : ‖v‖ = 1) (hy : ‖y‖ ≤ 1) :
    IsNormingPair ((y, v) : H × H) (testSnd v) := by
  refine isNormingPair_of ?_ ?_ fun z => ?_
  · rw [Prod.norm_mk, hv]
    exact max_eq_right hy
  · show ⟪v, v⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  · rw [testSnd_apply]
    calc |⟪v, z.2⟫_ℝ| ≤ ‖v‖ * ‖z.2‖ := abs_real_inner_le_norm v z.2
      _ = ‖z.2‖ := by rw [hv, one_mul]
      _ ≤ ‖z‖ := norm_snd_le z

omit [InnerProductSpace ℝ H] in
theorem norm_fst_le_one {z : H × H} (hz : ‖z‖ = 1) : ‖z.1‖ ≤ 1 := by
  have h := norm_fst_le z
  rwa [hz] at h

omit [InnerProductSpace ℝ H] in
theorem norm_snd_le_one {z : H × H} (hz : ‖z‖ = 1) : ‖z.2‖ ≤ 1 := by
  have h := norm_snd_le z
  rwa [hz] at h

variable [CompleteSpace H]

/-- A norming pair of the sup sum: `f` is a convex combination of the two
coordinate functionals at `x`. -/
theorem normingPair_struct {x : H × H} {f : H × H →L[ℝ] ℝ} (h : IsNormingPair x f) :
    ∃ g₁ g₂ : H, (∀ z : H × H, f z = ⟪g₁, z.1⟫_ℝ + ⟪g₂, z.2⟫_ℝ) ∧
      g₁ = ‖g₁‖ • x.1 ∧ g₂ = ‖g₂‖ • x.2 ∧ ‖g₁‖ + ‖g₂‖ ≤ 1 := by
  obtain ⟨g₁, hg₁⟩ := exists_inner_eq (f.comp (ContinuousLinearMap.inl ℝ H H))
  obtain ⟨g₂, hg₂⟩ := exists_inner_eq (f.comp (ContinuousLinearMap.inr ℝ H H))
  have hf : ∀ z : H × H, f z = ⟪g₁, z.1⟫_ℝ + ⟪g₂, z.2⟫_ℝ := by
    intro z
    rw [hg₁, hg₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    ext <;> simp
  have hsum : ‖g₁‖ + ‖g₂‖ ≤ 1 := by
    have hz : ‖((‖g₁‖⁻¹ • g₁, ‖g₂‖⁻¹ • g₂) : H × H)‖ ≤ 1 := by
      rw [Prod.norm_mk]
      exact max_le (norm_normalize_le g₁) (norm_normalize_le g₂)
    have h1 := f.le_opNorm ((‖g₁‖⁻¹ • g₁, ‖g₂‖⁻¹ • g₂) : H × H)
    have h2 : f ((‖g₁‖⁻¹ • g₁, ‖g₂‖⁻¹ • g₂) : H × H) = ‖g₁‖ + ‖g₂‖ := by
      rw [hf]
      show ⟪g₁, ‖g₁‖⁻¹ • g₁⟫_ℝ + ⟪g₂, ‖g₂‖⁻¹ • g₂⟫_ℝ = ‖g₁‖ + ‖g₂‖
      rw [inner_self_normalize, inner_self_normalize]
    rw [h.2.1, one_mul, h2, Real.norm_eq_abs] at h1
    linarith [le_abs_self (‖g₁‖ + ‖g₂‖)]
  have hx₁ := norm_fst_le_one h.1
  have hx₂ := norm_snd_le_one h.1
  have hfx := h.2.2
  rw [hf] at hfx
  have c₁ : ⟪g₁, x.1⟫_ℝ ≤ ‖g₁‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx₁)
  have c₂ : ⟪g₂, x.2⟫_ℝ ≤ ‖g₂‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx₂)
  exact ⟨g₁, g₂, hf, eq_smul_of_inner_eq_norm hx₁ (by linarith),
    eq_smul_of_inner_eq_norm hx₂ (by linarith), hsum⟩

/-! ### The upper bound on the quotient norm -/

/-- The skew parts of the two diagonal blocks. -/
def diagSkew (T : H × H →L[ℝ] H × H) : H × H →L[ℝ] H × H :=
  (skewPart (b11 T)).prodMap (skewPart (b22 T))

theorem diagSkew_apply (T : H × H →L[ℝ] H × H) (z : H × H) :
    diagSkew T z = (skewPart (b11 T) z.1, skewPart (b22 T) z.2) := rfl

theorem numericalRadius_diagSkew (T : H × H →L[ℝ] H × H) :
    numericalRadius (diagSkew T) = 0 := by
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f h => ?_) (numericalRadius_nonneg _)
  obtain ⟨g₁, g₂, hf, h₁, h₂, -⟩ := normingPair_struct h
  rw [hf, diagSkew_apply]
  show |⟪g₁, skewPart (b11 T) x.1⟫_ℝ + ⟪g₂, skewPart (b22 T) x.2⟫_ℝ| ≤ 0
  rw [h₁, h₂, real_inner_smul_left, real_inner_smul_left, inner_skewPart_self,
    inner_skewPart_self]
  simp

theorem quotientNorm_le_sup (hdim : 2 ≤ Module.rank ℝ H) (T : H × H →L[ℝ] H × H) :
    quotientNorm T ≤ Real.sqrt (343 / 243) * numericalRadius T := by
  have hC : 0 ≤ Real.sqrt (343 / 243) * numericalRadius T :=
    mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg T)
  have row₁ : ∀ y : H, ‖y‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 →
      |⟪v, b11 T v⟫_ℝ + innerSL ℝ (b12 T y) v| ≤ numericalRadius T := by
    intro y hy v hv
    have h := le_numericalRadius T (isNormingPair_fst hv hy)
    rw [testFst_apply, apply_fst, inner_add_right] at h
    rwa [innerSL_apply_apply, real_inner_comm v (b12 T y)]
  have row₂ : ∀ y : H, ‖y‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 →
      |⟪v, b22 T v⟫_ℝ + innerSL ℝ (b21 T y) v| ≤ numericalRadius T := by
    intro y hy v hv
    have h := le_numericalRadius T (isNormingPair_snd hv hy)
    rw [testSnd_apply, apply_snd, inner_add_right] at h
    rw [innerSL_apply_apply, real_inner_comm v (b21 T y), add_comm]
    exact h
  have comp₁ : ∀ x y : H, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖((T - diagSkew T) (x, y)).1‖ ≤ Real.sqrt (343 / 243) * numericalRadius T := by
    intro x y hx hy
    refine norm_le_of_inner_le hC fun w hw => ?_
    have hr := planar_reduction planarBound hdim (b11 T) (innerSL ℝ (b12 T y)) (row₁ y hy) hw hx
    rw [innerSL_apply_apply, real_inner_comm w (b12 T y)] at hr
    have hs := inner_sub_skewPart (b11 T) w x
    rw [sub_apply, inner_sub_right] at hs
    have he : ⟪w, ((T - diagSkew T) (x, y)).1⟫_ℝ =
        ⟪w, b11 T x⟫_ℝ - ⟪w, skewPart (b11 T) x⟫_ℝ + ⟪w, b12 T y⟫_ℝ := by
      rw [sub_apply, Prod.fst_sub, apply_fst, diagSkew_apply]
      show ⟪w, b11 T x + b12 T y - skewPart (b11 T) x⟫_ℝ = _
      rw [inner_sub_right, inner_add_right]
      ring
    rw [he, hs]
    exact (le_abs_self _).trans hr
  have comp₂ : ∀ y x : H, ‖y‖ ≤ 1 → ‖x‖ ≤ 1 →
      ‖((T - diagSkew T) (y, x)).2‖ ≤ Real.sqrt (343 / 243) * numericalRadius T := by
    intro y x hy hx
    refine norm_le_of_inner_le hC fun w hw => ?_
    have hr := planar_reduction planarBound hdim (b22 T) (innerSL ℝ (b21 T y)) (row₂ y hy) hw hx
    rw [innerSL_apply_apply, real_inner_comm w (b21 T y)] at hr
    have hs := inner_sub_skewPart (b22 T) w x
    rw [sub_apply, inner_sub_right] at hs
    have he : ⟪w, ((T - diagSkew T) (y, x)).2⟫_ℝ =
        ⟪w, b22 T x⟫_ℝ - ⟪w, skewPart (b22 T) x⟫_ℝ + ⟪w, b21 T y⟫_ℝ := by
      rw [sub_apply, Prod.snd_sub, apply_snd, diagSkew_apply]
      show ⟪w, b21 T y + b22 T x - skewPart (b22 T) x⟫_ℝ = _
      rw [inner_sub_right, inner_add_right]
      ring
    rw [he, hs]
    exact (le_abs_self _).trans hr
  have hnorm : ‖T - diagSkew T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun z hz => ?_
    rw [Prod.norm_def]
    exact max_le (comp₁ z.1 z.2 (norm_fst_le_one hz) (norm_snd_le_one hz))
      (comp₂ z.1 z.2 (norm_fst_le_one hz) (norm_snd_le_one hz))
  exact (quotientNorm_le (numericalRadius_diagSkew T)).trans hnorm

end SupSum

/-! ### The sup-sum witness -/

namespace SupSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e₁ e₂ : H}

/-- The witness `(x, y) ↦ (s (S₀ x + B₀ y), 0)` with `s = √21/49`. -/
def witnessSup (e₁ e₂ : H) : H × H →L[ℝ] H × H :=
  witnessScale • (ContinuousLinearMap.inl ℝ H H).comp
    ((witnessS e₁ e₂).comp (ContinuousLinearMap.fst ℝ H H) +
      (witnessB e₂).comp (ContinuousLinearMap.snd ℝ H H))

theorem witnessSup_fst (e₁ e₂ : H) (z : H × H) :
    (witnessSup e₁ e₂ z).1 = witnessScale • (witnessS e₁ e₂ z.1 + witnessB e₂ z.2) := rfl

theorem witnessSup_snd (e₁ e₂ : H) (z : H × H) : (witnessSup e₁ e₂ z).2 = 0 := by
  simp [witnessSup]

theorem norm_witnessSup_le (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    ‖witnessSup e₁ e₂‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun z hz => ?_
  have hz₁ := norm_fst_le_one hz
  have hz₂ := norm_snd_le_one hz
  have hab : ⟪e₁, z.1⟫_ℝ ^ 2 + ⟪e₂, z.1⟫_ℝ ^ 2 ≤ 1 := by
    have h := inner_sq_add_le h₁ h₂ h₁₂ z.1
    nlinarith [norm_nonneg z.1]
  have hc : |⟪e₂, z.2⟫_ℝ| ≤ 1 := by
    have h := abs_real_inner_le_norm e₂ z.2
    rw [h₂, one_mul] at h
    linarith
  have hv : witnessS e₁ e₂ z.1 + witnessB e₂ z.2 =
      (7 * ⟪e₁, z.1⟫_ℝ) • e₁ + (8 * ⟪e₂, z.2⟫_ℝ - ⟪e₂, z.1⟫_ℝ) • e₂ := by
    rw [witnessS_apply, witnessB_apply, sub_smul]
    abel
  have hsq : ‖witnessS e₁ e₂ z.1 + witnessB e₂ z.2‖ ^ 2 ≤ 343 / 3 := by
    rw [hv, norm_sq_pair h₁ h₂ h₁₂]
    nlinarith [witness_sup_norm_scalar hab hc]
  have hs := witnessScale_nonneg
  rw [Prod.norm_def, witnessSup_fst, witnessSup_snd, norm_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs]
  refine max_le ?_ zero_le_one
  have h3 : (witnessScale * ‖witnessS e₁ e₂ z.1 + witnessB e₂ z.2‖) ^ 2 ≤ 1 := by
    rw [mul_pow, witnessScale_sq]
    linarith
  exact (pow_le_one_iff_of_nonneg (mul_nonneg hs (norm_nonneg _)) two_ne_zero).mp h3

variable [CompleteSpace H]

theorem numericalRadius_witnessSup_le (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    numericalRadius (witnessSup e₁ e₂) ≤ 9 * witnessScale := by
  have hs := witnessScale_nonneg
  refine numericalRadius_le_of (mul_nonneg (by norm_num) hs) fun x f h => ?_
  obtain ⟨g₁, g₂, hf, hg₁, -, hsum⟩ := normingPair_struct h
  have hF := witness_form_le h₁ h₂ h₁₂ (norm_fst_le_one h.1) (norm_snd_le_one h.1)
  have hg : ‖g₁‖ ≤ 1 := by linarith [norm_nonneg g₂]
  rw [hf, witnessSup_fst, witnessSup_snd, inner_zero_right, add_zero, hg₁, real_inner_smul_left,
    real_inner_smul_right, inner_add_right, inner_witnessB_comm e₂ x.1 x.2, abs_mul, abs_mul,
    abs_norm, abs_of_nonneg hs]
  calc ‖g₁‖ * (witnessScale * |⟪x.1, witnessS e₁ e₂ x.1⟫_ℝ + ⟪x.2, witnessB e₂ x.1⟫_ℝ|)
      ≤ 1 * (witnessScale * 9) :=
        mul_le_mul hg (mul_le_mul_of_nonneg_left hF hs) (mul_nonneg hs (abs_nonneg _))
          zero_le_one
    _ = 9 * witnessScale := by ring

omit [CompleteSpace H] in
theorem one_le_norm_witnessSup_sub (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    {K : H × H →L[ℝ] H × H} (hK : numericalRadius K = 0) :
    1 ≤ ‖witnessSup e₁ e₂ - K‖ := by
  have hrow : ∀ v y : H, ‖v‖ = 1 → ‖y‖ ≤ 1 → ⟪v, b11 K v⟫_ℝ + ⟪v, b12 K y⟫_ℝ = 0 := by
    intro v y hv hy
    have h := le_numericalRadius K (isNormingPair_fst hv hy)
    rw [hK, testFst_apply, apply_fst, inner_add_right] at h
    exact abs_nonpos_iff.mp h
  have hskew : ∀ v : H, ‖v‖ = 1 → ⟪v, b11 K v⟫_ℝ = 0 := by
    intro v hv
    have h := hrow v 0 hv (by rw [norm_zero]; exact zero_le_one)
    rwa [map_zero, inner_zero_right, add_zero] at h
  have hcross : ∀ v y : H, ‖v‖ = 1 → ‖y‖ ≤ 1 → ⟪v, b12 K y⟫_ℝ = 0 := by
    intro v y hv hy
    have h := hrow v y hv hy
    rwa [hskew v hv, zero_add] at h
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      1 - ⟪testU e₁ e₂ σ, b11 K (testZ e₁ e₂ σ)⟫_ℝ ≤ ‖witnessSup e₁ e₂ - K‖ := by
    intro σ hσ
    have hu := norm_testU h₁ h₂ h₁₂ hσ
    have hin : ‖((testZ e₁ e₂ σ, σ • e₂) : H × H)‖ = 1 := by
      rw [Prod.norm_mk, norm_testZ h₁ h₂ h₁₂ hσ, norm_smul_e_of_sq h₂ hσ, max_self]
    have hval : ⟪testU e₁ e₂ σ, ((witnessSup e₁ e₂ - K) (testZ e₁ e₂ σ, σ • e₂)).1⟫_ℝ =
        1 - ⟪testU e₁ e₂ σ, b11 K (testZ e₁ e₂ σ)⟫_ℝ := by
      rw [sub_apply, Prod.fst_sub, witnessSup_fst, apply_fst]
      show ⟪testU e₁ e₂ σ, witnessScale • (witnessS e₁ e₂ (testZ e₁ e₂ σ) +
          witnessB e₂ (σ • e₂)) - (b11 K (testZ e₁ e₂ σ) + b12 K (σ • e₂))⟫_ℝ = _
      rw [inner_sub_right, real_inner_smul_right, inner_add_right, inner_add_right,
        inner_testU_witnessS h₁ h₂ h₁₂ hσ, inner_testU_witnessB h₂ h₁₂ hσ,
        hcross _ _ hu (norm_smul_e_of_sq h₂ hσ).le]
      linear_combination witnessScale_identity
    rw [← hval]
    calc _ ≤ ‖testU e₁ e₂ σ‖ * ‖((witnessSup e₁ e₂ - K) (testZ e₁ e₂ σ, σ • e₂)).1‖ :=
          real_inner_le_norm _ _
      _ = ‖((witnessSup e₁ e₂ - K) (testZ e₁ e₂ σ, σ • e₂)).1‖ := by rw [hu, one_mul]
      _ ≤ ‖(witnessSup e₁ e₂ - K) (testZ e₁ e₂ σ, σ • e₂)‖ := norm_fst_le _
      _ ≤ ‖witnessSup e₁ e₂ - K‖ * ‖((testZ e₁ e₂ σ, σ • e₂) : H × H)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖witnessSup e₁ e₂ - K‖ := by rw [hin, mul_one]
  have hc := skew_testPair_cancel h₁ h₂ hskew
  have k₁ := key 1 (by norm_num)
  have k₂ := key (-1) (by norm_num)
  linarith

omit [CompleteSpace H] in
theorem quotientNorm_witnessSup (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    quotientNorm (witnessSup e₁ e₂) = 1 := by
  refine le_antisymm ?_ (le_quotientNorm fun K hK => one_le_norm_witnessSup_sub h₁ h₂ h₁₂ hK)
  calc quotientNorm (witnessSup e₁ e₂) ≤ ‖witnessSup e₁ e₂ - 0‖ :=
        quotientNorm_le numericalRadius_zero'
    _ ≤ 1 := by
        rw [sub_zero]
        exact norm_witnessSup_le h₁ h₂ h₁₂

end SupSum

open SupSum in
/-- **The sup sum.** For every real Hilbert space of dimension at least two,
`n′(H ⊕∞ H) = √(243/343)`. -/
theorem secondNumericalIndex_sup_pair' (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × H) = Real.sqrt (243 / 343) := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  have hq := quotientNorm_witnessSup h₁ h₂ h₁₂
  refine le_antisymm ?_ ?_
  · calc secondNumericalIndex (H × H) ≤ numericalRadius (witnessSup e₁ e₂) :=
          secondNumericalIndex_le hq
      _ ≤ 9 * witnessScale := numericalRadius_witnessSup_le h₁ h₂ h₁₂
      _ = Real.sqrt (243 / 343) := by
          rw [sqrt_index_eq, witnessScale]
          ring
  · rw [← sqrt_ratio_inv]
    exact inv_le_secondNumericalIndex sqrt_ratio_pos ⟨_, hq⟩ (quotientNorm_le_sup hdim)

end SecondNumericalIndexOfRealHilbertSupAndS
