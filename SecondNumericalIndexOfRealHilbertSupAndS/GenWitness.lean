/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.GenSumBlocks

/-!
# The witness on `H ⊕ W` (Lemma lem:witness)

Fix orthonormal `e₁, e₂ ∈ H`, a unit vector `w₁ ∈ W` and a norm-one functional
`φ` with `φ w₁ = 1`. With `A = 7 e₁e₁ᵀ − e₂e₂ᵀ` and `s = √21/49`, the operators

* `(x, w) ↦ (s (A x + 8 φ(w) e₂), 0)` on `H ⊕∞ W`, and
* `(x, w) ↦ (s A x, 8 s ⟪e₂, x⟫ w₁)` on `H ⊕₁ W`

have numerical radius at most `9 s = √(243/343)` and quotient norm `1`. Hence
`n′(H ⊕∞ W) ≤ √(243/343)` and `n′(H ⊕₁ W) ≤ √(243/343)` for every nonzero real
normed space `W`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

/-! ### The sup sum -/

namespace GenSup

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {e₁ e₂ : H} {φ : W →L[ℝ] ℝ}

/-- The cross block `w ↦ 8 φ(w) e₂`. -/
def witnessCross (e₂ : H) (φ : W →L[ℝ] ℝ) : W →L[ℝ] H := (8 : ℝ) • φ.smulRight e₂

theorem witnessCross_apply (e₂ : H) (φ : W →L[ℝ] ℝ) (w : W) :
    witnessCross e₂ φ w = (8 * φ w) • e₂ := by
  simp [witnessCross, smul_smul]

/-- The sup witness `(x, w) ↦ (s (A x + 8 φ(w) e₂), 0)`. -/
def witnessSupW (e₁ e₂ : H) (φ : W →L[ℝ] ℝ) : H × W →L[ℝ] H × W :=
  witnessScale • (ContinuousLinearMap.inl ℝ H W).comp
    ((witnessS e₁ e₂).comp (ContinuousLinearMap.fst ℝ H W) +
      (witnessCross e₂ φ).comp (ContinuousLinearMap.snd ℝ H W))

theorem witnessSupW_fst (e₁ e₂ : H) (φ : W →L[ℝ] ℝ) (z : H × W) :
    (witnessSupW e₁ e₂ φ z).1 = witnessScale • (witnessS e₁ e₂ z.1 + witnessCross e₂ φ z.2) :=
  rfl

theorem witnessSupW_snd (e₁ e₂ : H) (φ : W →L[ℝ] ℝ) (z : H × W) :
    (witnessSupW e₁ e₂ φ z).2 = 0 := by
  simp [witnessSupW]

theorem abs_apply_le_one {φ : W →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) {w : W} (hw : ‖w‖ ≤ 1) :
    |φ w| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  calc ‖φ w‖ ≤ ‖φ‖ * ‖w‖ := φ.le_opNorm w
    _ ≤ 1 * 1 := mul_le_mul hφ hw (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_witnessSupW_le (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (hφ : ‖φ‖ ≤ 1) : ‖witnessSupW e₁ e₂ φ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun z hz => ?_
  have hz₁ := norm_fst_le_one hz
  have hz₂ := norm_snd_le_one hz
  have hab : ⟪e₁, z.1⟫_ℝ ^ 2 + ⟪e₂, z.1⟫_ℝ ^ 2 ≤ 1 := by
    have h := inner_sq_add_le h₁ h₂ h₁₂ z.1
    nlinarith [norm_nonneg z.1]
  have hc := abs_apply_le_one hφ hz₂
  have hv : witnessS e₁ e₂ z.1 + witnessCross e₂ φ z.2 =
      (7 * ⟪e₁, z.1⟫_ℝ) • e₁ + (8 * φ z.2 - ⟪e₂, z.1⟫_ℝ) • e₂ := by
    rw [witnessS_apply, witnessCross_apply, sub_smul]
    abel
  have hsq : ‖witnessS e₁ e₂ z.1 + witnessCross e₂ φ z.2‖ ^ 2 ≤ 343 / 3 := by
    rw [hv, norm_sq_pair h₁ h₂ h₁₂]
    nlinarith [witness_sup_norm_scalar hab hc]
  have hs := witnessScale_nonneg
  rw [Prod.norm_def, witnessSupW_fst, witnessSupW_snd, norm_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs]
  refine max_le ?_ zero_le_one
  have h3 : (witnessScale * ‖witnessS e₁ e₂ z.1 + witnessCross e₂ φ z.2‖) ^ 2 ≤ 1 := by
    rw [mul_pow, witnessScale_sq]
    linarith
  exact (pow_le_one_iff_of_nonneg (mul_nonneg hs (norm_nonneg _)) two_ne_zero).mp h3

theorem numericalRadius_witnessSupW_le [CompleteSpace H] (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (hφ : ‖φ‖ ≤ 1) :
    numericalRadius (witnessSupW e₁ e₂ φ) ≤ 9 * witnessScale := by
  have hs := witnessScale_nonneg
  refine numericalRadius_le_of (mul_nonneg (by norm_num) hs) fun x f h => ?_
  obtain ⟨hsum, hf₁, -⟩ := normingPair_parts h
  have hx₁ := norm_fst_le_one h.1
  have hx₂ := norm_snd_le_one h.1
  have hrep := Gen.apply_eq_of_apply_eq_norm hx₁ hf₁
  have hg : ‖f.comp (ContinuousLinearMap.inl ℝ H W)‖ ≤ 1 := by
    linarith [norm_nonneg (f.comp (ContinuousLinearMap.inr ℝ H W))]
  have hab : ⟪e₁, x.1⟫_ℝ ^ 2 + ⟪e₂, x.1⟫_ℝ ^ 2 ≤ 1 := by
    have h := inner_sq_add_le h₁ h₂ h₁₂ x.1
    nlinarith [norm_nonneg x.1]
  have hc := abs_apply_le_one hφ hx₂
  have hval : f (witnessSupW e₁ e₂ φ x) = ‖f.comp (ContinuousLinearMap.inl ℝ H W)‖ *
      (witnessScale * (7 * ⟪e₁, x.1⟫_ℝ ^ 2 - ⟪e₂, x.1⟫_ℝ ^ 2 + 8 * ⟪e₂, x.1⟫_ℝ * φ x.2)) := by
    rw [apply_eq_add, witnessSupW_snd, map_zero, add_zero, witnessSupW_fst, hrep,
      real_inner_smul_right, inner_add_right, inner_witnessS, witnessCross_apply,
      real_inner_smul_right, real_inner_comm e₂ x.1]
    ring
  rw [hval, abs_mul, abs_mul, abs_norm, abs_of_nonneg hs]
  calc ‖f.comp (ContinuousLinearMap.inl ℝ H W)‖ *
        (witnessScale * |7 * ⟪e₁, x.1⟫_ℝ ^ 2 - ⟪e₂, x.1⟫_ℝ ^ 2 + 8 * ⟪e₂, x.1⟫_ℝ * φ x.2|)
      ≤ 1 * (witnessScale * 9) :=
        mul_le_mul hg (mul_le_mul_of_nonneg_left (witness_radius_scalar hab hc) hs)
          (mul_nonneg hs (abs_nonneg _)) zero_le_one
    _ = 9 * witnessScale := by ring

theorem one_le_norm_witnessSupW_sub (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    {w₁ : W} (hw₁ : ‖w₁‖ = 1) (hφw : φ w₁ = 1) {K : H × W →L[ℝ] H × W}
    (hK : numericalRadius K = 0) : 1 ≤ ‖witnessSupW e₁ e₂ φ - K‖ := by
  have hrow : ∀ (v : H) (y : W), ‖v‖ = 1 → ‖y‖ ≤ 1 →
      ⟪v, b11 K v⟫_ℝ + ⟪v, b12 K y⟫_ℝ = 0 := by
    intro v y hv hy
    have h := le_numericalRadius K (isNormingPair_liftFst (Gen.isNormingPair_inner hv) hy)
    rw [hK, liftFst_apply, apply_fst, innerSL_apply_apply, inner_add_right] at h
    exact abs_nonpos_iff.mp h
  have hskew : ∀ v : H, ‖v‖ = 1 → ⟪v, b11 K v⟫_ℝ = 0 := by
    intro v hv
    have h := hrow v 0 hv (by rw [norm_zero]; exact zero_le_one)
    rwa [map_zero, inner_zero_right, add_zero] at h
  have hcross : ∀ (v : H) (y : W), ‖v‖ = 1 → ‖y‖ ≤ 1 → ⟪v, b12 K y⟫_ℝ = 0 := by
    intro v y hv hy
    have h := hrow v y hv hy
    rwa [hskew v hv, zero_add] at h
  have hB : ∀ σ : ℝ, witnessCross e₂ φ (σ • w₁) = witnessB e₂ (σ • e₂) := by
    intro σ
    rw [witnessCross_apply, witnessB_apply, map_smul, hφw, smul_eq_mul, mul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, h₂, one_pow, mul_one]
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      1 - ⟪testU e₁ e₂ σ, b11 K (testZ e₁ e₂ σ)⟫_ℝ ≤ ‖witnessSupW e₁ e₂ φ - K‖ := by
    intro σ hσ
    have hu := norm_testU h₁ h₂ h₁₂ hσ
    have hσw : ‖σ • w₁‖ = 1 := by
      rw [norm_smul, hw₁, mul_one, Real.norm_eq_abs, abs_eq_one_of_sq hσ]
    have hin : ‖((testZ e₁ e₂ σ, σ • w₁) : H × W)‖ = 1 := by
      rw [Prod.norm_mk, norm_testZ h₁ h₂ h₁₂ hσ, hσw, max_self]
    have hval : ⟪testU e₁ e₂ σ, ((witnessSupW e₁ e₂ φ - K) (testZ e₁ e₂ σ, σ • w₁)).1⟫_ℝ =
        1 - ⟪testU e₁ e₂ σ, b11 K (testZ e₁ e₂ σ)⟫_ℝ := by
      rw [sub_apply, Prod.fst_sub, witnessSupW_fst, apply_fst]
      show ⟪testU e₁ e₂ σ, witnessScale • (witnessS e₁ e₂ (testZ e₁ e₂ σ) +
          witnessCross e₂ φ (σ • w₁)) - (b11 K (testZ e₁ e₂ σ) + b12 K (σ • w₁))⟫_ℝ = _
      rw [inner_sub_right, real_inner_smul_right, inner_add_right, inner_add_right, hB,
        inner_testU_witnessS h₁ h₂ h₁₂ hσ, inner_testU_witnessB h₂ h₁₂ hσ,
        hcross _ _ hu hσw.le]
      linear_combination witnessScale_identity
    rw [← hval]
    calc _ ≤ ‖testU e₁ e₂ σ‖ * ‖((witnessSupW e₁ e₂ φ - K) (testZ e₁ e₂ σ, σ • w₁)).1‖ :=
          real_inner_le_norm _ _
      _ = ‖((witnessSupW e₁ e₂ φ - K) (testZ e₁ e₂ σ, σ • w₁)).1‖ := by rw [hu, one_mul]
      _ ≤ ‖(witnessSupW e₁ e₂ φ - K) (testZ e₁ e₂ σ, σ • w₁)‖ := norm_fst_le _
      _ ≤ ‖witnessSupW e₁ e₂ φ - K‖ * ‖((testZ e₁ e₂ σ, σ • w₁) : H × W)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖witnessSupW e₁ e₂ φ - K‖ := by rw [hin, mul_one]
  have hc := skew_testPair_cancel h₁ h₂ hskew
  have k₁ := key 1 (by norm_num)
  have k₂ := key (-1) (by norm_num)
  linarith

theorem quotientNorm_witnessSupW (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    {w₁ : W} (hw₁ : ‖w₁‖ = 1) (hφ : ‖φ‖ = 1) (hφw : φ w₁ = 1) :
    quotientNorm (witnessSupW e₁ e₂ φ) = 1 := by
  refine le_antisymm ?_
    (le_quotientNorm fun K hK => one_le_norm_witnessSupW_sub h₁ h₂ h₁₂ hw₁ hφw hK)
  calc quotientNorm (witnessSupW e₁ e₂ φ) ≤ ‖witnessSupW e₁ e₂ φ - 0‖ :=
        quotientNorm_le numericalRadius_zero'
    _ ≤ 1 := by
        rw [sub_zero]
        exact norm_witnessSupW_le h₁ h₂ h₁₂ hφ.le

end GenSup

/-! ### The sum -/

namespace GenSum

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {e₁ e₂ : H} {w₁ : W}

/-- The cross block `u ↦ 8 ⟪e₂, u⟫ w₁`. -/
def witnessCol (e₂ : H) (w₁ : W) : H →L[ℝ] W := (8 : ℝ) • (innerSL ℝ e₂).smulRight w₁

theorem witnessCol_apply (e₂ : H) (w₁ : W) (u : H) :
    witnessCol e₂ w₁ u = (8 * ⟪e₂, u⟫_ℝ) • w₁ := by
  simp [witnessCol, smul_smul]

theorem norm_witnessCol (hw₁ : ‖w₁‖ = 1) (e₂ u : H) :
    ‖witnessCol e₂ w₁ u‖ = 8 * |⟪e₂, u⟫_ℝ| := by
  rw [witnessCol_apply, norm_smul, hw₁, mul_one, Real.norm_eq_abs, abs_mul]
  norm_num

/-- The sum witness `(x, w) ↦ (s A x, 8 s ⟪e₂, x⟫ w₁)`. -/
def witnessSumW (e₁ e₂ : H) (w₁ : W) : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W) :=
  eqvSymm.comp (((witnessScale • witnessS e₁ e₂).prod (witnessScale • witnessCol e₂ w₁)).comp
    ((ContinuousLinearMap.fst ℝ H W).comp eqv))

theorem witnessSumW_fst (e₁ e₂ : H) (w₁ : W) (z : WithLp 1 (H × W)) :
    (witnessSumW e₁ e₂ w₁ z).fst = witnessScale • witnessS e₁ e₂ z.fst := rfl

theorem witnessSumW_snd (e₁ e₂ : H) (w₁ : W) (z : WithLp 1 (H × W)) :
    (witnessSumW e₁ e₂ w₁ z).snd = witnessScale • witnessCol e₂ w₁ z.fst := rfl

theorem norm_witnessSumW_le (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (hw₁ : ‖w₁‖ = 1) : ‖witnessSumW e₁ e₂ w₁‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun z hz => ?_
  have hz₁ : ‖z.fst‖ ≤ 1 := by
    rw [norm1] at hz
    linarith [norm_nonneg z.snd]
  have hab : ⟪e₁, z.fst⟫_ℝ ^ 2 + ⟪e₂, z.fst⟫_ℝ ^ 2 ≤ 1 := by
    have h := inner_sq_add_le h₁ h₂ h₁₂ z.fst
    nlinarith [norm_nonneg z.fst]
  have hs := witnessScale_nonneg
  have hsc := witness_sum_norm_scalar ⟪e₁, z.fst⟫_ℝ ⟪e₂, z.fst⟫_ℝ
  rw [norm1, witnessSumW_fst, witnessSumW_snd, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs, norm_witnessS h₁ h₂ h₁₂, norm_witnessCol hw₁, ← mul_add]
  have h3 : (witnessScale * (Real.sqrt (49 * ⟪e₁, z.fst⟫_ℝ ^ 2 + ⟪e₂, z.fst⟫_ℝ ^ 2) +
      8 * |⟪e₂, z.fst⟫_ℝ|)) ^ 2 ≤ 1 := by
    rw [mul_pow, witnessScale_sq]
    nlinarith [hsc, hab]
  exact (pow_le_one_iff_of_nonneg (mul_nonneg hs (by positivity)) two_ne_zero).mp h3

theorem numericalRadius_witnessSumW_le [CompleteSpace H] (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (hw₁ : ‖w₁‖ = 1) :
    numericalRadius (witnessSumW e₁ e₂ w₁) ≤ 9 * witnessScale := by
  have hs := witnessScale_nonneg
  refine numericalRadius_le_of (mul_nonneg (by norm_num) hs) fun x f h => ?_
  obtain ⟨hb₁, hb₂, hf₁, -⟩ := normingPair_parts h
  obtain ⟨g, hg, hrep, hx⟩ := Gen.exists_rep_of_norm_le_one hb₁ hf₁
  have hn : ‖x.fst‖ ≤ 1 := by
    have h1 := h.1
    rw [norm1] at h1
    linarith [norm_nonneg x.snd]
  have hc : |f.comp inr1 w₁| ≤ 1 := by
    have h1 := GenSup.abs_apply_le_one hb₂ hw₁.le
    exact h1
  have hab : ⟪e₁, g⟫_ℝ ^ 2 + ⟪e₂, g⟫_ℝ ^ 2 ≤ 1 := by
    have h1 := inner_sq_add_le h₁ h₂ h₁₂ g
    nlinarith [norm_nonneg g]
  have hgen : ∀ (t : ℝ) (y : H), y = t • g →
      f.comp inl1 (witnessScale • witnessS e₁ e₂ y) +
        f.comp inr1 (witnessScale • witnessCol e₂ w₁ y) =
      witnessScale * t * (7 * ⟪e₁, g⟫_ℝ ^ 2 - ⟪e₂, g⟫_ℝ ^ 2 +
        8 * ⟪e₂, g⟫_ℝ * f.comp inr1 w₁) := by
    rintro t y rfl
    simp only [hrep, map_smul, smul_eq_mul, real_inner_smul_right, witnessCol_apply,
      inner_witnessS]
    ring
  have hval : f (witnessSumW e₁ e₂ w₁ x) = witnessScale * ‖x.fst‖ * (7 * ⟪e₁, g⟫_ℝ ^ 2 -
      ⟪e₂, g⟫_ℝ ^ 2 + 8 * ⟪e₂, g⟫_ℝ * f.comp inr1 w₁) := by
    rw [apply_eq_add, witnessSumW_fst, witnessSumW_snd]
    exact hgen _ _ hx
  rw [hval, abs_mul, abs_of_nonneg (mul_nonneg hs (norm_nonneg _))]
  calc witnessScale * ‖x.fst‖ *
        |7 * ⟪e₁, g⟫_ℝ ^ 2 - ⟪e₂, g⟫_ℝ ^ 2 + 8 * ⟪e₂, g⟫_ℝ * f.comp inr1 w₁|
      ≤ witnessScale * 1 * 9 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn hs) (witness_radius_scalar hab hc)
          (abs_nonneg _) (mul_nonneg hs zero_le_one)
    _ = 9 * witnessScale := by ring

theorem one_le_norm_witnessSumW_sub (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    {φ : W →L[ℝ] ℝ} (hφ : ‖φ‖ = 1) (hφw : φ w₁ = 1)
    {K : WithLp 1 (H × W) →L[ℝ] WithLp 1 (H × W)} (hK : numericalRadius K = 0) :
    1 ≤ ‖witnessSumW e₁ e₂ w₁ - K‖ := by
  have hcol : ∀ (v : H) (ψ : W →L[ℝ] ℝ), ‖v‖ = 1 → ‖ψ‖ ≤ 1 →
      ⟪v, a11 K v⟫_ℝ + ψ (a21 K v) = 0 := by
    intro v ψ hv hψ
    have h := le_numericalRadius K (isNormingPair_col (Gen.isNormingPair_inner hv) hψ)
    rw [hK, testCol_apply, inl1_fst, inl1_snd, innerSL_apply_apply] at h
    exact abs_nonpos_iff.mp h
  have hskew : ∀ v : H, ‖v‖ = 1 → ⟪v, a11 K v⟫_ℝ = 0 := by
    intro v hv
    have h := hcol v 0 hv (by rw [norm_zero]; exact zero_le_one)
    rwa [zero_apply, add_zero] at h
  have hcross : ∀ (v : H) (ψ : W →L[ℝ] ℝ), ‖v‖ = 1 → ‖ψ‖ ≤ 1 → ψ (a21 K v) = 0 := by
    intro v ψ hv hψ
    have h := hcol v ψ hv hψ
    rwa [hskew v hv, zero_add] at h
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      1 + ⟪testU e₁ e₂ σ, a11 K (testZ e₁ e₂ σ)⟫_ℝ ≤ ‖witnessSumW e₁ e₂ w₁ - K‖ := by
    intro σ hσ
    have hu := norm_testU h₁ h₂ h₁₂ hσ
    have hz := norm_testZ h₁ h₂ h₁₂ hσ
    have hσφ : ‖σ • φ‖ = 1 := by
      rw [norm_smul, hφ, mul_one, Real.norm_eq_abs, abs_eq_one_of_sq hσ]
    have hzn : ‖innerSL ℝ (testZ e₁ e₂ σ)‖ = 1 := by rw [innerSL_apply_norm, hz]
    have hval : testCol (innerSL ℝ (testZ e₁ e₂ σ)) (σ • φ)
        ((witnessSumW e₁ e₂ w₁ - K) (inl1 (testU e₁ e₂ σ))) =
        1 + ⟪testU e₁ e₂ σ, a11 K (testZ e₁ e₂ σ)⟫_ℝ := by
      rw [testCol_apply, sub_apply, WithLp.sub_fst, WithLp.sub_snd, witnessSumW_fst,
        witnessSumW_snd, inl1_fst, inl1_snd]
      show ⟪testZ e₁ e₂ σ, witnessScale • witnessS e₁ e₂ (testU e₁ e₂ σ) -
          a11 K (testU e₁ e₂ σ)⟫_ℝ + (σ • φ) (witnessScale • witnessCol e₂ w₁ (testU e₁ e₂ σ) -
          a21 K (testU e₁ e₂ σ)) = _
      rw [map_sub, hcross _ _ hu hσφ.le, sub_zero, inner_sub_right, real_inner_smul_right,
        inner_witnessS_comm, inner_testU_witnessS h₁ h₂ h₁₂ hσ,
        inner_antisymm_of_sphere hskew (testZ e₁ e₂ σ) (testU e₁ e₂ σ), smul_apply, map_smul,
        witnessCol_apply, map_smul, hφw, inner_e₂_testU h₂ h₁₂]
      simp only [smul_eq_mul]
      linear_combination witnessScale_identity + (witnessScale * 8 * (Real.sqrt 21 / 6)) * hσ
    rw [← hval]
    calc _ ≤ ‖(witnessSumW e₁ e₂ w₁ - K) (inl1 (testU e₁ e₂ σ))‖ :=
          (le_abs_self _).trans (abs_testCol_le hzn.le hσφ.le _)
      _ ≤ ‖witnessSumW e₁ e₂ w₁ - K‖ * ‖(inl1 (testU e₁ e₂ σ) : WithLp 1 (H × W))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖witnessSumW e₁ e₂ w₁ - K‖ := by rw [norm_inl1, hu, mul_one]
  have hc := skew_testPair_cancel h₁ h₂ hskew
  have k₁ := key 1 (by norm_num)
  have k₂ := key (-1) (by norm_num)
  linarith

theorem quotientNorm_witnessSumW (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (hw₁ : ‖w₁‖ = 1) {φ : W →L[ℝ] ℝ} (hφ : ‖φ‖ = 1) (hφw : φ w₁ = 1) :
    quotientNorm (witnessSumW e₁ e₂ w₁) = 1 := by
  refine le_antisymm ?_
    (le_quotientNorm fun K hK => one_le_norm_witnessSumW_sub h₁ h₂ h₁₂ hφ hφw hK)
  calc quotientNorm (witnessSumW e₁ e₂ w₁) ≤ ‖witnessSumW e₁ e₂ w₁ - 0‖ :=
        quotientNorm_le numericalRadius_zero'
    _ ≤ 1 := by
        rw [sub_zero]
        exact norm_witnessSumW_le h₁ h₂ h₁₂ hw₁

end GenSum

/-! ### The upper bounds -/

namespace Gen

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A unit vector with a norm-one functional attaining one at it. -/
theorem exists_unit_norming [Nontrivial W] :
    ∃ (w₁ : W) (φ : W →L[ℝ] ℝ), ‖w₁‖ = 1 ∧ ‖φ‖ = 1 ∧ φ w₁ = 1 := by
  obtain ⟨w₁, hw₁⟩ := exists_norm_eq W (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨φ, hφ, hφw⟩ := exists_dual_vector ℝ w₁ (by rw [hw₁]; exact one_ne_zero)
  exact ⟨w₁, φ, hw₁, hφ, by simp [hφw, hw₁]⟩

theorem witnessScale_nine : 9 * witnessScale = Real.sqrt (243 / 343) := by
  rw [sqrt_index_eq, witnessScale]
  ring

end Gen

open GenSup in
/-- Theorem thm:sup-upper: `n′(H ⊕∞ W) ≤ √(243/343)`. -/
theorem secondNumericalIndex_sup_le_gen (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Nontrivial W] (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (H × W) ≤ Real.sqrt (243 / 343) := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  obtain ⟨w₁, φ, hw₁, hφ, hφw⟩ := Gen.exists_unit_norming (W := W)
  calc secondNumericalIndex (H × W) ≤ numericalRadius (witnessSupW e₁ e₂ φ) :=
        secondNumericalIndex_le (quotientNorm_witnessSupW h₁ h₂ h₁₂ hw₁ hφ hφw)
    _ ≤ 9 * witnessScale := numericalRadius_witnessSupW_le h₁ h₂ h₁₂ hφ.le
    _ = Real.sqrt (243 / 343) := Gen.witnessScale_nine

open GenSum in
/-- Theorem thm:sum-upper: `n′(H ⊕₁ W) ≤ √(243/343)`. -/
theorem secondNumericalIndex_sum_le_gen (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Nontrivial W] (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × W)) ≤ Real.sqrt (243 / 343) := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  obtain ⟨w₁, φ, hw₁, hφ, hφw⟩ := Gen.exists_unit_norming (W := W)
  calc secondNumericalIndex (WithLp 1 (H × W)) ≤ numericalRadius (witnessSumW e₁ e₂ w₁) :=
        secondNumericalIndex_le (quotientNorm_witnessSumW h₁ h₂ h₁₂ hw₁ hφ hφw)
    _ ≤ 9 * witnessScale := numericalRadius_witnessSumW_le h₁ h₂ h₁₂ hw₁
    _ = Real.sqrt (243 / 343) := Gen.witnessScale_nine

end SecondNumericalIndexOfRealHilbertSupAndS
