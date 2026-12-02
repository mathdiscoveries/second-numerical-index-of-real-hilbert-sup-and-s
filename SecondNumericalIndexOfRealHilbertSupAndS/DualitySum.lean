/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.ReductionSup

/-!
# The sum-norm pair `WithLp 1 (H × H)`

The direct column argument, mirroring the sup sum and avoiding any duality
theorem for numerical radii. Each column of an operator on `H ⊕₁ H` gives a
quadratic-plus-linear form on the sphere of `H` through the test pairs
`(inl1 v, testCol v y)`, so `planar_reduction` bounds the operator minus the
skew parts of its diagonal blocks by `√(343/243)` times its numerical radius.
The witness `witnessSum` is the transpose of the sup-sum witness. Hence
`secondNumericalIndex (WithLp 1 (H × H)) = √(243/343)`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

namespace SumOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Coordinates on `WithLp 1 (H × H)` -/

/-- `WithLp.ofLp` as a continuous linear map. -/
def eqv : WithLp 1 (H × H) →L[ℝ] H × H :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ H H).toContinuousLinearMap

/-- `WithLp.toLp 1` as a continuous linear map. -/
def eqvSymm : H × H →L[ℝ] WithLp 1 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ H H).symm.toContinuousLinearMap

def inl1 : H →L[ℝ] WithLp 1 (H × H) := eqvSymm.comp (ContinuousLinearMap.inl ℝ H H)

def inr1 : H →L[ℝ] WithLp 1 (H × H) := eqvSymm.comp (ContinuousLinearMap.inr ℝ H H)

theorem inl1_apply (x : H) : inl1 x = WithLp.toLp 1 (x, 0) := rfl

theorem inr1_apply (y : H) : inr1 y = WithLp.toLp 1 (0, y) := rfl

omit [InnerProductSpace ℝ H] in
theorem norm1 (z : WithLp 1 (H × H)) : ‖z‖ = ‖z.fst‖ + ‖z.snd‖ :=
  WithLp.prod_norm_eq_of_L1 z

omit [InnerProductSpace ℝ H] in
theorem norm_toLp1 (x y : H) : ‖(WithLp.toLp 1 (x, y) : WithLp 1 (H × H))‖ = ‖x‖ + ‖y‖ :=
  WithLp.prod_norm_eq_of_L1 _

theorem norm_inl1 (x : H) : ‖inl1 x‖ = ‖x‖ := by
  rw [inl1_apply, norm_toLp1, norm_zero, add_zero]

theorem norm_inr1 (y : H) : ‖inr1 y‖ = ‖y‖ := by
  rw [inr1_apply, norm_toLp1, norm_zero, zero_add]

theorem toLp_pair (x y : H) :
    (WithLp.toLp 1 (x, y) : WithLp 1 (H × H)) = inl1 x + inr1 y := by
  rw [inl1_apply, inr1_apply, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]

theorem eq_inl1_add_inr1 (z : WithLp 1 (H × H)) : z = inl1 z.fst + inr1 z.snd :=
  calc z = WithLp.toLp 1 (z.fst, z.snd) := rfl
    _ = inl1 z.fst + inr1 z.snd := toLp_pair _ _

/-- The four blocks of an operator on `WithLp 1 (H × H)`. -/
def a11 (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) : H →L[ℝ] H :=
  (WithLp.fstL 1 ℝ H H).comp (T.comp inl1)

def a12 (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) : H →L[ℝ] H :=
  (WithLp.fstL 1 ℝ H H).comp (T.comp inr1)

def a21 (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) : H →L[ℝ] H :=
  (WithLp.sndL 1 ℝ H H).comp (T.comp inl1)

def a22 (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) : H →L[ℝ] H :=
  (WithLp.sndL 1 ℝ H H).comp (T.comp inr1)

/-- The functional `z ↦ ⟪v, z.fst⟫ + ⟪y, z.snd⟫`. -/
def testCol (v y : H) : WithLp 1 (H × H) →L[ℝ] ℝ :=
  (innerSL ℝ v).comp (WithLp.fstL 1 ℝ H H) + (innerSL ℝ y).comp (WithLp.sndL 1 ℝ H H)

theorem testCol_apply (v y : H) (z : WithLp 1 (H × H)) :
    testCol v y z = ⟪v, z.fst⟫_ℝ + ⟪y, z.snd⟫_ℝ := rfl

theorem abs_testCol_le {v y : H} (hv : ‖v‖ ≤ 1) (hy : ‖y‖ ≤ 1) (z : WithLp 1 (H × H)) :
    |testCol v y z| ≤ ‖z‖ := by
  rw [testCol_apply, norm1]
  have a₁ := abs_real_inner_le_norm v z.fst
  have a₂ := abs_real_inner_le_norm y z.snd
  have b₁ : ‖v‖ * ‖z.fst‖ ≤ ‖z.fst‖ := mul_le_of_le_one_left (norm_nonneg _) hv
  have b₂ : ‖y‖ * ‖z.snd‖ ≤ ‖z.snd‖ := mul_le_of_le_one_left (norm_nonneg _) hy
  calc |⟪v, z.fst⟫_ℝ + ⟪y, z.snd⟫_ℝ| ≤ |⟪v, z.fst⟫_ℝ| + |⟪y, z.snd⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖z.fst‖ + ‖z.snd‖ := by linarith

theorem isNormingPair_col {v y : H} (hv : ‖v‖ = 1) (hy : ‖y‖ ≤ 1) :
    IsNormingPair (inl1 v) (testCol v y) := by
  refine isNormingPair_of (by rw [norm_inl1, hv]) ?_ (abs_testCol_le hv.le hy)
  show ⟪v, v⟫_ℝ + ⟪y, (0 : H)⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq, hv, inner_zero_right]
  norm_num

theorem isNormingPair_col2 {v y : H} (hv : ‖v‖ = 1) (hy : ‖y‖ ≤ 1) :
    IsNormingPair (inr1 v) (testCol y v) := by
  refine isNormingPair_of (by rw [norm_inr1, hv]) ?_ (abs_testCol_le hy hv.le)
  show ⟪y, (0 : H)⟫_ℝ + ⟪v, v⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq, hv, inner_zero_right]
  norm_num

variable [CompleteSpace H]

/-- A norming pair of the sum norm: `f` pairs with vectors `gᵢ` of norm at most
one, and each coordinate of `x` is a nonnegative multiple of its `gᵢ`. -/
theorem normingPair_struct1 {x : WithLp 1 (H × H)} {f : WithLp 1 (H × H) →L[ℝ] ℝ}
    (h : IsNormingPair x f) :
    ∃ g₁ g₂ : H, (∀ z : WithLp 1 (H × H), f z = ⟪g₁, z.fst⟫_ℝ + ⟪g₂, z.snd⟫_ℝ) ∧
      ‖g₁‖ ≤ 1 ∧ ‖g₂‖ ≤ 1 ∧ x.fst = ‖x.fst‖ • g₁ ∧ x.snd = ‖x.snd‖ • g₂ := by
  obtain ⟨g₁, hg₁⟩ := exists_inner_eq (f.comp inl1)
  obtain ⟨g₂, hg₂⟩ := exists_inner_eq (f.comp inr1)
  have hf : ∀ z : WithLp 1 (H × H), f z = ⟪g₁, z.fst⟫_ℝ + ⟪g₂, z.snd⟫_ℝ := by
    intro z
    rw [hg₁, hg₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
      ← eq_inl1_add_inr1]
  have hb₁ : ‖g₁‖ ≤ 1 := by
    have h1 := f.le_opNorm (inl1 (‖g₁‖⁻¹ • g₁))
    have h2 : f (inl1 (‖g₁‖⁻¹ • g₁)) = ‖g₁‖ := by
      rw [hf]
      show ⟪g₁, ‖g₁‖⁻¹ • g₁⟫_ℝ + ⟪g₂, (0 : H)⟫_ℝ = ‖g₁‖
      rw [inner_self_normalize, inner_zero_right, add_zero]
    rw [h.2.1, one_mul, h2, norm_norm, norm_inl1] at h1
    exact h1.trans (norm_normalize_le g₁)
  have hb₂ : ‖g₂‖ ≤ 1 := by
    have h1 := f.le_opNorm (inr1 (‖g₂‖⁻¹ • g₂))
    have h2 : f (inr1 (‖g₂‖⁻¹ • g₂)) = ‖g₂‖ := by
      rw [hf]
      show ⟪g₁, (0 : H)⟫_ℝ + ⟪g₂, ‖g₂‖⁻¹ • g₂⟫_ℝ = ‖g₂‖
      rw [inner_self_normalize, inner_zero_right, zero_add]
    rw [h.2.1, one_mul, h2, norm_norm, norm_inr1] at h1
    exact h1.trans (norm_normalize_le g₂)
  have hx := h.1
  rw [norm1] at hx
  have hfx := h.2.2
  rw [hf, real_inner_comm x.fst g₁, real_inner_comm x.snd g₂] at hfx
  have c₁ : ⟪x.fst, g₁⟫_ℝ ≤ ‖x.fst‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb₁)
  have c₂ : ⟪x.snd, g₂⟫_ℝ ≤ ‖x.snd‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb₂)
  exact ⟨g₁, g₂, hf, hb₁, hb₂, eq_smul_of_inner_eq_norm hb₁ (by linarith),
    eq_smul_of_inner_eq_norm hb₂ (by linarith)⟩

/-! ### The upper bound on the quotient norm -/

/-- The skew parts of the two diagonal blocks. -/
def diagSkew1 (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) :
    WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H) :=
  eqvSymm.comp (((skewPart (a11 T)).prodMap (skewPart (a22 T))).comp eqv)

theorem diagSkew1_fst (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) (z : WithLp 1 (H × H)) :
    (diagSkew1 T z).fst = skewPart (a11 T) z.fst := rfl

theorem diagSkew1_snd (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) (z : WithLp 1 (H × H)) :
    (diagSkew1 T z).snd = skewPart (a22 T) z.snd := rfl

theorem numericalRadius_diagSkew1 (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) :
    numericalRadius (diagSkew1 T) = 0 := by
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f h => ?_) (numericalRadius_nonneg _)
  obtain ⟨g₁, g₂, hf, -, -, h₁, h₂⟩ := normingPair_struct1 h
  rw [hf, diagSkew1_fst, diagSkew1_snd, h₁, h₂, map_smul, map_smul, real_inner_smul_right,
    real_inner_smul_right, inner_skewPart_self, inner_skewPart_self]
  simp

theorem sub_inl1_fst (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) (u : H) :
    ((T - diagSkew1 T) (inl1 u)).fst = a11 T u - skewPart (a11 T) u := by
  rw [sub_apply, WithLp.sub_fst, diagSkew1_fst]
  rfl

theorem sub_inl1_snd (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) (u : H) :
    ((T - diagSkew1 T) (inl1 u)).snd = a21 T u := by
  rw [sub_apply, WithLp.sub_snd, diagSkew1_snd]
  show a21 T u - skewPart (a22 T) 0 = a21 T u
  rw [map_zero, sub_zero]

theorem sub_inr1_fst (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) (u : H) :
    ((T - diagSkew1 T) (inr1 u)).fst = a12 T u := by
  rw [sub_apply, WithLp.sub_fst, diagSkew1_fst]
  show a12 T u - skewPart (a11 T) 0 = a12 T u
  rw [map_zero, sub_zero]

theorem sub_inr1_snd (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) (u : H) :
    ((T - diagSkew1 T) (inr1 u)).snd = a22 T u - skewPart (a22 T) u := by
  rw [sub_apply, WithLp.sub_snd, diagSkew1_snd]
  rfl

/-- **Column bound.** A column whose quadratic-plus-linear forms are bounded by
`V` on the sphere has `‖A u − skew A u‖ + ‖B u‖ ≤ √(343/243) · V` at unit `u`. -/
theorem col_bound (hdim : 2 ≤ Module.rank ℝ H) (A B : H →L[ℝ] H) {V : ℝ}
    (hV : ∀ y : H, ‖y‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 → |⟪v, A v⟫_ℝ + ⟪y, B v⟫_ℝ| ≤ V)
    {u : H} (hu : ‖u‖ = 1) :
    ‖A u - skewPart A u‖ + ‖B u‖ ≤ Real.sqrt (343 / 243) * V := by
  have hr := planar_reduction planarBound hdim A ((innerSL ℝ (‖B u‖⁻¹ • B u)).comp B)
    (fun v hv => hV _ (norm_normalize_le (B u)) v hv) hu
    (norm_normalize_le (A u - skewPart A u))
  have e₂ : ((innerSL ℝ (‖B u‖⁻¹ • B u)).comp B) u = ‖B u‖ := inner_normalize_self (B u)
  rw [e₂] at hr
  have hs := inner_sub_skewPart A (‖A u - skewPart A u‖⁻¹ • (A u - skewPart A u)) u
  rw [sub_apply, inner_normalize_self] at hs
  linarith [(abs_le.mp hr).2]

theorem quotientNorm_le_sum (hdim : 2 ≤ Module.rank ℝ H)
    (T : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)) :
    quotientNorm T ≤ Real.sqrt (343 / 243) * numericalRadius T := by
  have hC : 0 ≤ Real.sqrt (343 / 243) * numericalRadius T :=
    mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg T)
  have col₁ : ∀ y : H, ‖y‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 →
      |⟪v, a11 T v⟫_ℝ + ⟪y, a21 T v⟫_ℝ| ≤ numericalRadius T := by
    intro y hy v hv
    have h := le_numericalRadius T (isNormingPair_col hv hy)
    rw [testCol_apply] at h
    exact h
  have col₂ : ∀ y : H, ‖y‖ ≤ 1 → ∀ v : H, ‖v‖ = 1 →
      |⟪v, a22 T v⟫_ℝ + ⟪y, a12 T v⟫_ℝ| ≤ numericalRadius T := by
    intro y hy v hv
    have h := le_numericalRadius T (isNormingPair_col2 hv hy)
    rw [testCol_apply, add_comm] at h
    exact h
  have hM₁ : ‖(T - diagSkew1 T).comp inl1‖ ≤ Real.sqrt (343 / 243) * numericalRadius T := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun u hu => ?_
    rw [ContinuousLinearMap.comp_apply, norm1, sub_inl1_fst, sub_inl1_snd]
    exact col_bound hdim (a11 T) (a21 T) col₁ hu
  have hM₂ : ‖(T - diagSkew1 T).comp inr1‖ ≤ Real.sqrt (343 / 243) * numericalRadius T := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun u hu => ?_
    rw [ContinuousLinearMap.comp_apply, norm1, sub_inr1_fst, sub_inr1_snd, add_comm]
    exact col_bound hdim (a22 T) (a12 T) col₂ hu
  have hnorm : ‖T - diagSkew1 T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
    have hsplit : (T - diagSkew1 T) z =
        ((T - diagSkew1 T).comp inl1) z.fst + ((T - diagSkew1 T).comp inr1) z.snd := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
        ← eq_inl1_add_inr1]
    rw [hsplit, norm1 z]
    calc _ ≤ ‖((T - diagSkew1 T).comp inl1) z.fst‖ + ‖((T - diagSkew1 T).comp inr1) z.snd‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt (343 / 243) * numericalRadius T * ‖z.fst‖ +
          Real.sqrt (343 / 243) * numericalRadius T * ‖z.snd‖ :=
          add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hM₁ (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hM₂ (norm_nonneg _)))
      _ = Real.sqrt (343 / 243) * numericalRadius T * (‖z.fst‖ + ‖z.snd‖) := by ring
  exact (quotientNorm_le (numericalRadius_diagSkew1 T)).trans hnorm

end SumOne

/-! ### The sum-norm witness -/

namespace SumOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e₁ e₂ : H}

/-- The witness `z ↦ (s S₀ z.fst, s B₀ z.fst)`, the transpose of `witnessSup`. -/
def witnessSum (e₁ e₂ : H) : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H) :=
  eqvSymm.comp (((witnessScale • witnessS e₁ e₂).prod (witnessScale • witnessB e₂)).comp
    ((ContinuousLinearMap.fst ℝ H H).comp eqv))

theorem witnessSum_fst (e₁ e₂ : H) (z : WithLp 1 (H × H)) :
    (witnessSum e₁ e₂ z).fst = witnessScale • witnessS e₁ e₂ z.fst := rfl

theorem witnessSum_snd (e₁ e₂ : H) (z : WithLp 1 (H × H)) :
    (witnessSum e₁ e₂ z).snd = witnessScale • witnessB e₂ z.fst := rfl

theorem norm_witnessSum_le (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    ‖witnessSum e₁ e₂‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun z hz => ?_
  have hz₁ : ‖z.fst‖ ≤ 1 := by
    rw [norm1] at hz
    linarith [norm_nonneg z.snd]
  have hab : ⟪e₁, z.fst⟫_ℝ ^ 2 + ⟪e₂, z.fst⟫_ℝ ^ 2 ≤ 1 := by
    have h := inner_sq_add_le h₁ h₂ h₁₂ z.fst
    nlinarith [norm_nonneg z.fst]
  have hs := witnessScale_nonneg
  have hsc := witness_sum_norm_scalar ⟪e₁, z.fst⟫_ℝ ⟪e₂, z.fst⟫_ℝ
  rw [norm1, witnessSum_fst, witnessSum_snd, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs, norm_witnessS h₁ h₂ h₁₂, norm_witnessB h₂, ← mul_add]
  have h3 : (witnessScale * (Real.sqrt (49 * ⟪e₁, z.fst⟫_ℝ ^ 2 + ⟪e₂, z.fst⟫_ℝ ^ 2) +
      8 * |⟪e₂, z.fst⟫_ℝ|)) ^ 2 ≤ 1 := by
    rw [mul_pow, witnessScale_sq]
    nlinarith [hsc, hab]
  exact (pow_le_one_iff_of_nonneg (mul_nonneg hs (by positivity)) two_ne_zero).mp h3

variable [CompleteSpace H]

theorem numericalRadius_witnessSum_le (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    numericalRadius (witnessSum e₁ e₂) ≤ 9 * witnessScale := by
  have hs := witnessScale_nonneg
  refine numericalRadius_le_of (mul_nonneg (by norm_num) hs) fun x f h => ?_
  obtain ⟨g₁, g₂, hf, hb₁, hb₂, hx₁, -⟩ := normingPair_struct1 h
  have hF := witness_form_le h₁ h₂ h₁₂ hb₁ hb₂
  have hn : ‖x.fst‖ ≤ 1 := by
    have hx := h.1
    rw [norm1] at hx
    linarith [norm_nonneg x.snd]
  rw [hf, witnessSum_fst, witnessSum_snd, hx₁, map_smul, map_smul]
  simp only [real_inner_smul_right]
  have key : witnessScale * (‖x.fst‖ * ⟪g₁, witnessS e₁ e₂ g₁⟫_ℝ) +
      witnessScale * (‖x.fst‖ * ⟪g₂, witnessB e₂ g₁⟫_ℝ) =
      (witnessScale * ‖x.fst‖) * (⟪g₁, witnessS e₁ e₂ g₁⟫_ℝ + ⟪g₂, witnessB e₂ g₁⟫_ℝ) := by
    ring
  rw [key, abs_mul, abs_of_nonneg (mul_nonneg hs (norm_nonneg _))]
  calc witnessScale * ‖x.fst‖ * |⟪g₁, witnessS e₁ e₂ g₁⟫_ℝ + ⟪g₂, witnessB e₂ g₁⟫_ℝ|
      ≤ witnessScale * 1 * 9 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn hs) hF (abs_nonneg _)
          (mul_nonneg hs zero_le_one)
    _ = 9 * witnessScale := by ring

omit [CompleteSpace H] in
theorem one_le_norm_witnessSum_sub (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    {K : WithLp 1 (H × H) →L[ℝ] WithLp 1 (H × H)} (hK : numericalRadius K = 0) :
    1 ≤ ‖witnessSum e₁ e₂ - K‖ := by
  have hcol : ∀ v y : H, ‖v‖ = 1 → ‖y‖ ≤ 1 → ⟪v, a11 K v⟫_ℝ + ⟪y, a21 K v⟫_ℝ = 0 := by
    intro v y hv hy
    have h := le_numericalRadius K (isNormingPair_col hv hy)
    rw [hK, testCol_apply] at h
    exact abs_nonpos_iff.mp h
  have hskew : ∀ v : H, ‖v‖ = 1 → ⟪v, a11 K v⟫_ℝ = 0 := by
    intro v hv
    have h := hcol v 0 hv (by rw [norm_zero]; exact zero_le_one)
    rwa [inner_zero_left, add_zero] at h
  have hcross : ∀ v y : H, ‖v‖ = 1 → ‖y‖ ≤ 1 → ⟪y, a21 K v⟫_ℝ = 0 := by
    intro v y hv hy
    have h := hcol v y hv hy
    rwa [hskew v hv, zero_add] at h
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      1 + ⟪testU e₁ e₂ σ, a11 K (testZ e₁ e₂ σ)⟫_ℝ ≤ ‖witnessSum e₁ e₂ - K‖ := by
    intro σ hσ
    have hu := norm_testU h₁ h₂ h₁₂ hσ
    have hz := norm_testZ h₁ h₂ h₁₂ hσ
    have hσe := norm_smul_e_of_sq h₂ hσ
    have hval : testCol (testZ e₁ e₂ σ) (σ • e₂)
        ((witnessSum e₁ e₂ - K) (inl1 (testU e₁ e₂ σ))) =
        1 + ⟪testU e₁ e₂ σ, a11 K (testZ e₁ e₂ σ)⟫_ℝ := by
      rw [testCol_apply, sub_apply, WithLp.sub_fst, WithLp.sub_snd,
        witnessSum_fst, witnessSum_snd]
      show ⟪testZ e₁ e₂ σ, witnessScale • witnessS e₁ e₂ (testU e₁ e₂ σ) -
          a11 K (testU e₁ e₂ σ)⟫_ℝ + ⟪σ • e₂, witnessScale • witnessB e₂ (testU e₁ e₂ σ) -
          a21 K (testU e₁ e₂ σ)⟫_ℝ = _
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        inner_witnessS_comm, inner_witnessB_comm, inner_testU_witnessS h₁ h₂ h₁₂ hσ,
        inner_testU_witnessB h₂ h₁₂ hσ, hcross _ _ hu hσe.le,
        inner_antisymm_of_sphere hskew (testZ e₁ e₂ σ) (testU e₁ e₂ σ)]
      linear_combination witnessScale_identity
    rw [← hval]
    calc _ ≤ ‖(witnessSum e₁ e₂ - K) (inl1 (testU e₁ e₂ σ))‖ :=
          (le_abs_self _).trans (abs_testCol_le hz.le hσe.le _)
      _ ≤ ‖witnessSum e₁ e₂ - K‖ * ‖inl1 (testU e₁ e₂ σ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖witnessSum e₁ e₂ - K‖ := by rw [norm_inl1, hu, mul_one]
  have hc := skew_testPair_cancel h₁ h₂ hskew
  have k₁ := key 1 (by norm_num)
  have k₂ := key (-1) (by norm_num)
  linarith

omit [CompleteSpace H] in
theorem quotientNorm_witnessSum (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    quotientNorm (witnessSum e₁ e₂) = 1 := by
  refine le_antisymm ?_ (le_quotientNorm fun K hK => one_le_norm_witnessSum_sub h₁ h₂ h₁₂ hK)
  calc quotientNorm (witnessSum e₁ e₂) ≤ ‖witnessSum e₁ e₂ - 0‖ :=
        quotientNorm_le numericalRadius_zero'
    _ ≤ 1 := by
        rw [sub_zero]
        exact norm_witnessSum_le h₁ h₂ h₁₂

end SumOne

open SumOne in
/-- **The sum-norm pair.** For every real Hilbert space of dimension at least
two, `n′(H ⊕₁ H) = √(243/343)`. -/
theorem secondNumericalIndex_sum_pair' (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) :
    secondNumericalIndex (WithLp 1 (H × H)) = Real.sqrt (243 / 343) := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  have hq := quotientNorm_witnessSum h₁ h₂ h₁₂
  refine le_antisymm ?_ ?_
  · calc secondNumericalIndex (WithLp 1 (H × H)) ≤ numericalRadius (witnessSum e₁ e₂) :=
          secondNumericalIndex_le hq
      _ ≤ 9 * witnessScale := numericalRadius_witnessSum_le h₁ h₂ h₁₂
      _ = Real.sqrt (243 / 343) := by
          rw [sqrt_index_eq, witnessScale]
          ring
  · rw [← sqrt_ratio_inv]
    exact inv_le_secondNumericalIndex sqrt_ratio_pos ⟨_, hq⟩ (quotientNorm_le_sum hdim)

end SecondNumericalIndexOfRealHilbertSupAndS
