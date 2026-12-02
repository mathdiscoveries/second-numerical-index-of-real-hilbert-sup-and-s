/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.Main
public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false

/-!
# Supporting Lemmas (Draft 2 Lemmas 14–22)

Faithful pure-kernel proofs of all nine supporting lemmas from Section 3 of the
paper:

* Lemma 14 (`supSum_rows`): rows of a sup sum `Y ⊕∞ W`;
* Lemma 15 (`oneSum_cols`): columns of a sum `Y ⊕₁ W`;
* Lemma 16 (`lieAlgebra_supSum_oneSum`): `Z(Y ⊕∞ W)` and `Z(Y ⊕₁ W)`;
* Lemma 17 (`numericalIndex_hilbert_sum_eq_zero`): `n(X) = n(X*) = 0` for
  `H ⊕∞ W` and `H ⊕₁ W` (arbitrary real Banach `W`, possibly `{0}`);
* Lemma 18 (`scalar_inequality`): exact rational gap identity and unique
  equality at `r = 1/3` for `G(r)`;
* Lemma 19 (`planar_inequality`): symmetric planar operator inequality on `S¹`;
* Lemma 20 (`hilbert_row_inequality`): Hilbert row inequality for any nonempty,
  symmetric, bounded family `Φ ⊆ H*`;
* Lemma 21 (`folding_supSum_oneSum`): sharper rank-one folding bounds `R_W` and
  `C_W` when `n(W) > 0`;
* Lemma 22 (`witness_supSum_oneSum`): exact numerical radius `9` and quotient
  norm `7√21/3 = 7√(7/3)` of the unscaled witnesses `T` and `T'`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

/-! ## Spec definitions for Lemmas 14–22 (pinned universe names matching `Spec.lean`) -/

section SpecDefs

universe u_3 u_4 u_5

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

/-! ## Private helpers -/

section Helpers

private lemma sInf_max_prod {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAb : BddBelow A) (hBb : BddBelow B) :
    sInf {c : ℝ | ∃ a ∈ A, ∃ b ∈ B, c = max a b} = max (sInf A) (sInf B) := by
  have hS : {c : ℝ | ∃ a ∈ A, ∃ b ∈ B, c = max a b}.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨max a b, a, ha, b, hb, rfl⟩
  have hSb : BddBelow {c : ℝ | ∃ a ∈ A, ∃ b ∈ B, c = max a b} := by
    obtain ⟨mA, hmA⟩ := hAb
    obtain ⟨mB, hmB⟩ := hBb
    refine ⟨max mA mB, ?_⟩
    rintro c ⟨a, ha, b, hb, rfl⟩
    exact max_le_max (hmA ha) (hmB hb)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, ha, hltA⟩ := exists_lt_of_csInf_lt hA (lt_add_of_pos_right (sInf A) hε)
    obtain ⟨b, hb, hltB⟩ := exists_lt_of_csInf_lt hB (lt_add_of_pos_right (sInf B) hε)
    have hmem : max a b ∈ {c : ℝ | ∃ a ∈ A, ∃ b ∈ B, c = max a b} := ⟨a, ha, b, hb, rfl⟩
    calc sInf {c : ℝ | ∃ a ∈ A, ∃ b ∈ B, c = max a b} ≤ max a b := csInf_le hSb hmem
      _ ≤ max (sInf A) (sInf B) + ε :=
          max_le (by linarith [le_max_left (sInf A) (sInf B)])
            (by linarith [le_max_right (sInf A) (sInf B)])
  · refine le_csInf hS ?_
    rintro c ⟨a, ha, b, hb, rfl⟩
    exact max_le_max (csInf_le hAb ha) (csInf_le hBb hb)

private lemma rowRadius_bddAbove {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] E) (C : F →L[ℝ] E) :
    BddAbove {a : ℝ | ∃ (x : E) (f : E →L[ℝ] ℝ), IsNormingPair x f ∧ a = |f (D x)| + ‖f.comp C‖} := by
  refine ⟨‖D‖ + ‖C‖, ?_⟩
  rintro a ⟨x, f, h, rfl⟩
  have h1 : |f (D x)| ≤ ‖D‖ := by
    have hf := f.le_opNorm (D x)
    have hx := D.le_opNorm x
    rw [Real.norm_eq_abs, h.2.1, one_mul] at hf
    rw [h.1, mul_one] at hx
    exact hf.trans hx
  have h2 : ‖f.comp C‖ ≤ ‖C‖ := by
    calc ‖f.comp C‖ ≤ ‖f‖ * ‖C‖ := ContinuousLinearMap.opNorm_comp_le f C
      _ = ‖C‖ := by rw [h.2.1, one_mul]
  exact add_le_add h1 h2

private lemma rowRadius_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] E) (C : F →L[ℝ] E) :
    0 ≤ rowRadius D C := by
  apply Real.sSup_nonneg
  rintro a ⟨x, f, -, rfl⟩
  exact add_nonneg (abs_nonneg _) (norm_nonneg _)

private lemma le_rowRadius {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] E) (C : F →L[ℝ] E)
    {x : E} {f : E →L[ℝ] ℝ} (h : IsNormingPair x f) :
    |f (D x)| + ‖f.comp C‖ ≤ rowRadius D C :=
  le_csSup (rowRadius_bddAbove D C) ⟨x, f, h, rfl⟩

private lemma colRadius_bddAbove {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] E) (C : E →L[ℝ] F) :
    BddAbove {a : ℝ | ∃ (x : E) (f : E →L[ℝ] ℝ), IsNormingPair x f ∧ a = |f (D x)| + ‖C x‖} := by
  refine ⟨‖D‖ + ‖C‖, ?_⟩
  rintro a ⟨x, f, h, rfl⟩
  have h1 : |f (D x)| ≤ ‖D‖ := by
    have hf := f.le_opNorm (D x)
    have hx := D.le_opNorm x
    rw [Real.norm_eq_abs, h.2.1, one_mul] at hf
    rw [h.1, mul_one] at hx
    exact hf.trans hx
  have h2 : ‖C x‖ ≤ ‖C‖ := by
    have hx := C.le_opNorm x
    rwa [h.1, mul_one] at hx
  exact add_le_add h1 h2

private lemma colRadius_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (D : E → E) (C : E → F) :
    0 ≤ colRadius D C := by
  apply Real.sSup_nonneg
  rintro a ⟨x, f, -, rfl⟩
  exact add_nonneg (abs_nonneg _) (norm_nonneg _)

private lemma le_colRadius {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] E) (C : E →L[ℝ] F)
    {x : E} {f : E →L[ℝ] ℝ} (h : IsNormingPair x f) :
    |f (D x)| + ‖C x‖ ≤ colRadius (fun e => D e) (fun e => C e) :=
  le_csSup (colRadius_bddAbove D C) ⟨x, f, h, rfl⟩

private lemma colNorm_bddAbove {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F) (Q : E →L[ℝ] G) :
    BddAbove {a : ℝ | ∃ x : E, ‖x‖ = 1 ∧ a = ‖P x‖ + ‖Q x‖} := by
  refine ⟨‖P‖ + ‖Q‖, ?_⟩
  rintro a ⟨x, hx, rfl⟩
  have h1 := P.le_opNorm x
  have h2 := Q.le_opNorm x
  rw [hx, mul_one] at h1 h2
  exact add_le_add h1 h2

private lemma colNorm_nonneg {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (P : E → F) (Q : E → G) :
    0 ≤ colNorm P Q := by
  apply Real.sSup_nonneg
  rintro a ⟨x, -, rfl⟩
  exact add_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma coprod_apply_fst {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : (Y × W) →L[ℝ] (Y × W)) (z : Y × W) :
    ((supBlock11 T).coprod (supBlock12 T)) z = (T z).1 := by
  change supBlock11 T z.1 + supBlock12 T z.2 = (T (z.1, z.2)).1
  exact (GenSup.apply_fst T z.1 z.2).symm

private lemma coprod_apply_snd {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : (Y × W) →L[ℝ] (Y × W)) (z : Y × W) :
    ((supBlock21 T).coprod (supBlock22 T)) z = (T z).2 := by
  change supBlock21 T z.1 + supBlock22 T z.2 = (T (z.1, z.2)).2
  exact (GenSup.apply_snd T z.1 z.2).symm

private lemma sup_row_eval_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {y : E} {w : F} {g : E →L[ℝ] ℝ}
    (hy : ‖y‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hgy : g y = ‖g‖) (D : E →L[ℝ] E) (C : F →L[ℝ] E) :
    |g (D y) + g (C w)| ≤ ‖g‖ * rowRadius D C := by
  by_cases hg : ‖g‖ = 0
  · have hg0 : g = 0 := norm_eq_zero.mp hg
    rw [hg0, zero_apply, zero_apply, add_zero, abs_zero,
      norm_zero, zero_mul]
  · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)
    have hy1 : ‖y‖ = 1 := by
      refine le_antisymm hy ?_
      have h := g.le_opNorm y
      rw [hgy, Real.norm_eq_abs, abs_of_pos hpos] at h
      nlinarith
    set f : E →L[ℝ] ℝ := ‖g‖⁻¹ • g with hf
    have hpair : IsNormingPair y f := by
      refine ⟨hy1, ?_, ?_⟩
      · rw [hf, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg]
      · rw [hf, smul_apply, hgy, smul_eq_mul, inv_mul_cancel₀ hg]
    have hr := le_rowRadius D C hpair
    have h1 : |g (D y)| = ‖g‖ * |f (D y)| := by
      rw [hf, smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hpos), ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
    have h2 : |g (C w)| ≤ ‖g‖ * ‖f.comp C‖ := by
      have hcomp : f.comp C = ‖g‖⁻¹ • (g.comp C) := by ext v; simp [hf]
      have hn : ‖f.comp C‖ = ‖g‖⁻¹ * ‖g.comp C‖ := by
        rw [hcomp, norm_smul, norm_inv, norm_norm]
      have hgc : |g (C w)| ≤ ‖g.comp C‖ := by
        have h := (g.comp C).le_opNorm w
        rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs] at h
        exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hw)
      calc |g (C w)| ≤ ‖g.comp C‖ := hgc
        _ = ‖g‖ * (‖g‖⁻¹ * ‖g.comp C‖) := by field_simp
        _ = ‖g‖ * ‖f.comp C‖ := by rw [hn]
    calc |g (D y) + g (C w)| ≤ |g (D y)| + |g (C w)| := abs_add_le _ _
      _ ≤ ‖g‖ * |f (D y)| + ‖g‖ * ‖f.comp C‖ := add_le_add h1.le h2
      _ = ‖g‖ * (|f (D y)| + ‖f.comp C‖) := by ring
      _ ≤ ‖g‖ * rowRadius D C := mul_le_mul_of_nonneg_left hr hpos.le

private lemma one_col_eval_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {y : E} {g₁ : E →L[ℝ] ℝ} {g₂ : F →L[ℝ] ℝ}
    (hg₁ : ‖g₁‖ ≤ 1) (hg₂ : ‖g₂‖ ≤ 1) (hgy : g₁ y = ‖y‖) (D : E →L[ℝ] E) (C : E →L[ℝ] F) :
    |g₁ (D y) + g₂ (C y)| ≤ ‖y‖ * colRadius (fun e => D e) (fun e => C e) := by
  by_cases hy : y = 0
  · rw [hy, map_zero, map_zero, map_zero, map_zero, add_zero, abs_zero, norm_zero, zero_mul]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set u : E := ‖y‖⁻¹ • y with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hgu : g₁ u = 1 := by rw [hu, map_smul, hgy, smul_eq_mul, inv_mul_cancel₀ hn]
    have hpair : IsNormingPair u g₁ := by
      refine ⟨hu1, le_antisymm hg₁ ?_, hgu⟩
      have h := g₁.le_opNorm u
      rwa [hgu, hu1, mul_one, norm_one] at h
    have hc := le_colRadius D C hpair
    have h1 : |g₁ (D y)| = ‖y‖ * |g₁ (D u)| := by
      rw [hu, map_smul, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
        ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    have h2 : |g₂ (C y)| ≤ ‖y‖ * ‖C u‖ := by
      have hcu : ‖C u‖ = ‖y‖⁻¹ * ‖C y‖ := by
        rw [hu, map_smul, norm_smul, norm_inv, norm_norm]
      have hval : |g₂ (C y)| ≤ ‖C y‖ := by
        have h := g₂.le_opNorm (C y)
        rw [Real.norm_eq_abs] at h
        exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hg₂)
      calc |g₂ (C y)| ≤ ‖C y‖ := hval
        _ = ‖y‖ * (‖y‖⁻¹ * ‖C y‖) := by field_simp
        _ = ‖y‖ * ‖C u‖ := by rw [hcu]
    calc |g₁ (D y) + g₂ (C y)| ≤ |g₁ (D y)| + |g₂ (C y)| := abs_add_le _ _
      _ ≤ ‖y‖ * |g₁ (D u)| + ‖y‖ * ‖C u‖ := add_le_add h1.le h2
      _ = ‖y‖ * (|g₁ (D u)| + ‖C u‖) := by ring
      _ ≤ ‖y‖ * colRadius (fun e => D e) (fun e => C e) := mul_le_mul_of_nonneg_left hc hpos.le

private lemma colNorm_eq_opNorm_inl1 {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) :
    colNorm (oneBlock11 T) (oneBlock21 T) = ‖T.comp GenSum.inl1‖ := by
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ (norm_nonneg _)
    rintro a ⟨y, hy, rfl⟩
    have h := (T.comp GenSum.inl1).le_opNorm y
    rw [hy, mul_one, ContinuousLinearMap.comp_apply, GenSum.norm1] at h
    exact h
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (colNorm_nonneg _ _) fun y hy => ?_
    rw [ContinuousLinearMap.comp_apply, GenSum.norm1]
    exact le_csSup (colNorm_bddAbove (GenSum.a11 T) (GenSum.a21 T)) ⟨y, hy, rfl⟩

private lemma colNorm_eq_opNorm_inr1 {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) :
    colNorm (oneBlock12 T) (oneBlock22 T) = ‖T.comp GenSum.inr1‖ := by
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ (norm_nonneg _)
    rintro a ⟨w, hw, rfl⟩
    have h := (T.comp GenSum.inr1).le_opNorm w
    rw [hw, mul_one, ContinuousLinearMap.comp_apply, GenSum.norm1] at h
    exact h
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (colNorm_nonneg _ _) fun w hw => ?_
    rw [ContinuousLinearMap.comp_apply, GenSum.norm1]
    exact le_csSup (colNorm_bddAbove (GenSum.a12 T) (GenSum.a22 T)) ⟨w, hw, rfl⟩

private lemma opNorm_oneSum_eq_max {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) :
    ‖T‖ = max (colNorm (oneBlock11 T) (oneBlock21 T))
      (colNorm (oneBlock12 T) (oneBlock22 T)) := by
  rw [colNorm_eq_opNorm_inl1, colNorm_eq_opNorm_inr1]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound T (le_max_of_le_left (norm_nonneg _)) fun z => ?_
    have hz : T z = (T.comp GenSum.inl1) z.fst + (T.comp GenSum.inr1) z.snd := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
        ← GenSum.eq_inl1_add_inr1]
    rw [hz, GenSum.norm1 z]
    calc ‖(T.comp GenSum.inl1) z.fst + (T.comp GenSum.inr1) z.snd‖
          ≤ ‖(T.comp GenSum.inl1) z.fst‖ + ‖(T.comp GenSum.inr1) z.snd‖ := norm_add_le _ _
      _ ≤ ‖T.comp GenSum.inl1‖ * ‖z.fst‖ + ‖T.comp GenSum.inr1‖ * ‖z.snd‖ :=
          add_le_add ((T.comp GenSum.inl1).le_opNorm _) ((T.comp GenSum.inr1).le_opNorm _)
      _ ≤ max ‖T.comp GenSum.inl1‖ ‖T.comp GenSum.inr1‖ * ‖z.fst‖ +
            max ‖T.comp GenSum.inl1‖ ‖T.comp GenSum.inr1‖ * ‖z.snd‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = max ‖T.comp GenSum.inl1‖ ‖T.comp GenSum.inr1‖ * (‖z.fst‖ + ‖z.snd‖) := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact (T.le_opNorm _).trans_eq (by rw [GenSum.norm_inl1])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun w => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact (T.le_opNorm _).trans_eq (by rw [GenSum.norm_inr1])

private lemma norm_sum_dual {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (φ : StrongDual ℝ (WithLp 1 (A × B))) :
    ‖φ‖ = max ‖φ.comp GenSum.inl1‖ ‖φ.comp GenSum.inr1‖ := by
  refine le_antisymm ?_ (max_le (GenSum.norm_comp_inl1_le φ) (GenSum.norm_comp_inr1_le φ))
  refine ContinuousLinearMap.opNorm_le_bound φ (le_max_of_le_left (norm_nonneg _)) fun z => ?_
  rw [GenSum.apply_eq_add φ z, GenSum.norm1 z, Real.norm_eq_abs]
  have h1 := (φ.comp GenSum.inl1).le_opNorm z.fst
  have h2 := (φ.comp GenSum.inr1).le_opNorm z.snd
  rw [Real.norm_eq_abs] at h1 h2
  calc |φ.comp GenSum.inl1 z.fst + φ.comp GenSum.inr1 z.snd|
        ≤ |φ.comp GenSum.inl1 z.fst| + |φ.comp GenSum.inr1 z.snd| := abs_add_le _ _
    _ ≤ ‖φ.comp GenSum.inl1‖ * ‖z.fst‖ + ‖φ.comp GenSum.inr1‖ * ‖z.snd‖ := add_le_add h1 h2
    _ ≤ max ‖φ.comp GenSum.inl1‖ ‖φ.comp GenSum.inr1‖ * ‖z.fst‖ +
          max ‖φ.comp GenSum.inl1‖ ‖φ.comp GenSum.inr1‖ * ‖z.snd‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = max ‖φ.comp GenSum.inl1‖ ‖φ.comp GenSum.inr1‖ * (‖z.fst‖ + ‖z.snd‖) := by ring

/-- The duality `(H ⊕₁ W)* ≃ H ⊕∞ W*` for a real Hilbert space `H` and any real
normed space `W`. -/
private def dualSumEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    StrongDual ℝ (WithLp 1 (H × W)) ≃ₗᵢ[ℝ] H × StrongDual ℝ W where
  toFun φ :=
    ((InnerProductSpace.toDual ℝ H).symm (φ.comp GenSum.inl1), φ.comp GenSum.inr1)
  invFun p := GenSum.testCol (innerSL ℝ p.1) p.2
  map_add' φ ψ := by
    ext <;> simp [ContinuousLinearMap.add_comp]
  map_smul' c φ := by
    ext <;> simp [ContinuousLinearMap.smul_comp]
  left_inv φ := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [GenSum.testCol_apply]
    dsimp only
    rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply, GenSum.apply_eq_add φ z]
  right_inv p := by
    have h1 : (GenSum.testCol (innerSL ℝ p.1) p.2).comp GenSum.inl1 =
        InnerProductSpace.toDual ℝ H p.1 := by
      refine ContinuousLinearMap.ext fun x => ?_
      change ⟪p.1, x⟫_ℝ + p.2 0 = ⟪p.1, x⟫_ℝ
      rw [map_zero, add_zero]
    have h2 : (GenSum.testCol (innerSL ℝ p.1) p.2).comp GenSum.inr1 = p.2 := by
      refine ContinuousLinearMap.ext fun w => ?_
      change ⟪p.1, 0⟫_ℝ + p.2 w = p.2 w
      rw [inner_zero_right, zero_add]
    apply Prod.ext
    · change ((InnerProductSpace.toDual ℝ H).symm ((GenSum.testCol (innerSL ℝ p.1) p.2).comp
        GenSum.inl1)) = p.1
      rw [h1, LinearIsometryEquiv.symm_apply_apply]
    · exact h2
  norm_map' φ := by
    change max ‖(InnerProductSpace.toDual ℝ H).symm (φ.comp GenSum.inl1)‖ ‖φ.comp GenSum.inr1‖ = ‖φ‖
    rw [LinearIsometryEquiv.norm_map, norm_sum_dual]

private lemma quotientNorm_smul_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} (hc : 0 < c) (T : X →L[ℝ] X) :
    quotientNorm (c • T) = c * quotientNorm T := by
  refine le_antisymm ?_ ?_
  · have hq : quotientNorm (c • T) / c ≤ quotientNorm T := by
      refine le_quotientNorm fun K hK => ?_
      rw [div_le_iff₀ hc, mul_comm]
      have hcK : numericalRadius (c • K) = 0 := by
        rw [Index.numericalRadius_smul, hK, mul_zero]
      calc quotientNorm (c • T) ≤ ‖c • T - c • K‖ := quotientNorm_le hcK
        _ = ‖c • (T - K)‖ := by rw [smul_sub]
        _ = c * ‖T - K‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact (div_le_iff₀ hc).mp hq |> fun h => by linarith
  · refine le_quotientNorm fun K hK => ?_
    have hcK : numericalRadius (c⁻¹ • K) = 0 := by
      rw [Index.numericalRadius_smul, hK, mul_zero]
    have hq := quotientNorm_le (T := T) hcK
    have hnorm : ‖c • T - K‖ = c * ‖T - c⁻¹ • K‖ := by
      have he : c • T - K = c • (T - c⁻¹ • K) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hq hc.le

end Helpers

/-! ## The 9 Supporting Lemmas (matching `Spec.lean` exactly) -/

section SupportingLemmas

universe u_2 u_3 u_4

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
  have hnorm : ∀ U : (Y × W) →L[ℝ] (Y × W),
      ‖U‖ = max ‖(supBlock11 U).coprod (supBlock12 U)‖
        ‖(supBlock21 U).coprod (supBlock22 U)‖ := by
    intro U
    refine le_antisymm ?_ (max_le ?_ ?_)
    · refine ContinuousLinearMap.opNorm_le_bound U (le_max_of_le_left (norm_nonneg _)) fun z => ?_
      rw [Prod.norm_def, ← coprod_apply_fst U z, ← coprod_apply_snd U z]
      exact max_le
        (((supBlock11 U).coprod (supBlock12 U)).le_opNorm z |>.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)))
        (((supBlock21 U).coprod (supBlock22 U)).le_opNorm z |>.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun z => ?_
      rw [coprod_apply_fst]
      exact (norm_fst_le (U z)).trans (U.le_opNorm z)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun z => ?_
      rw [coprod_apply_snd]
      exact (norm_snd_le (U z)).trans (U.le_opNorm z)
  refine ⟨?_, hnorm T, ?_⟩
  · refine le_antisymm ?_ (max_le ?_ ?_)
    · refine numericalRadius_le_of (le_max_of_le_left (rowRadius_nonneg _ _)) fun x f h => ?_
      obtain ⟨hsum, h₁, h₂⟩ := GenSup.normingPair_parts h
      set f₁ := f.comp (ContinuousLinearMap.inl ℝ Y W)
      set f₂ := f.comp (ContinuousLinearMap.inr ℝ Y W)
      have he : f (T x) =
          (f₁ (supBlock11 T x.1) + f₁ (supBlock12 T x.2)) +
          (f₂ (supBlock22 T x.2) + f₂ (supBlock21 T x.1)) := by
        rw [GenSup.apply_eq_add f (T x)]
        change f₁ (T (x.1, x.2)).1 + f₂ (T (x.1, x.2)).2 = _
        rw [GenSup.apply_fst, GenSup.apply_snd, map_add, map_add]
        show (f₁ (supBlock11 T x.1) + f₁ (supBlock12 T x.2)) +
            (f₂ (supBlock21 T x.1) + f₂ (supBlock22 T x.2)) = _
        ring
      rw [he]
      have b₁ := sup_row_eval_bound (GenSup.norm_fst_le_one h.1) (GenSup.norm_snd_le_one h.1) h₁
        (supBlock11 T) (supBlock12 T)
      have b₂ := sup_row_eval_bound (GenSup.norm_snd_le_one h.1) (GenSup.norm_fst_le_one h.1) h₂
        (supBlock22 T) (supBlock21 T)
      have hM : 0 ≤ max (rowRadius (supBlock11 T) (supBlock12 T))
          (rowRadius (supBlock22 T) (supBlock21 T)) := le_max_of_le_left (rowRadius_nonneg _ _)
      calc _ ≤ |f₁ (supBlock11 T x.1) + f₁ (supBlock12 T x.2)| +
            |f₂ (supBlock22 T x.2) + f₂ (supBlock21 T x.1)| := abs_add_le _ _
        _ ≤ ‖f₁‖ * rowRadius (supBlock11 T) (supBlock12 T) +
            ‖f₂‖ * rowRadius (supBlock22 T) (supBlock21 T) := add_le_add b₁ b₂
        _ ≤ (‖f₁‖ + ‖f₂‖) * max (rowRadius (supBlock11 T) (supBlock12 T))
              (rowRadius (supBlock22 T) (supBlock21 T)) := by
            have m₁ := mul_le_mul_of_nonneg_left
              (le_max_left (rowRadius (supBlock11 T) (supBlock12 T))
                (rowRadius (supBlock22 T) (supBlock21 T))) (norm_nonneg f₁)
            have m₂ := mul_le_mul_of_nonneg_left
              (le_max_right (rowRadius (supBlock11 T) (supBlock12 T))
                (rowRadius (supBlock22 T) (supBlock21 T))) (norm_nonneg f₂)
            linarith
        _ ≤ 1 * max (rowRadius (supBlock11 T) (supBlock12 T))
              (rowRadius (supBlock22 T) (supBlock21 T)) := mul_le_mul_of_nonneg_right hsum hM
        _ = _ := one_mul _
    · refine Real.sSup_le ?_ (numericalRadius_nonneg T)
      rintro a ⟨y, φ, h, rfl⟩
      have h0 : |φ (supBlock11 T y)| ≤ numericalRadius T := by
        have hv := le_numericalRadius T
          (GenSup.isNormingPair_liftFst h (by rw [norm_zero]; exact zero_le_one))
        rw [GenSup.liftFst_apply, GenSup.apply_fst, map_zero, add_zero] at hv
        exact hv
      have hcomp : ‖φ.comp (supBlock12 T)‖ ≤ numericalRadius T - |φ (supBlock11 T y)| := by
        refine Gen.opNorm_le_of_apply_le (sub_nonneg.mpr h0) fun w hw => ?_
        rw [ContinuousLinearMap.comp_apply]
        have hp := le_numericalRadius T (GenSup.isNormingPair_liftFst h hw.le)
        have hm := le_numericalRadius T
          (GenSup.isNormingPair_liftFst h (by rw [norm_neg]; exact hw.le))
        rw [GenSup.liftFst_apply, GenSup.apply_fst, map_add] at hp hm
        rw [map_neg, map_neg] at hm
        obtain ⟨hpl, hpr⟩ := abs_le.mp hp
        obtain ⟨hml, hmr⟩ := abs_le.mp hm
        rcases abs_cases (φ (supBlock11 T y)) with ⟨hs, -⟩ | ⟨hs, -⟩
        · change φ (supBlock12 T w) ≤ numericalRadius T - |φ (supBlock11 T y)|
          rw [hs]
          change -(numericalRadius T) ≤ φ (supBlock11 T y) + φ (supBlock12 T w) at hpl
          change φ (supBlock11 T y) + φ (supBlock12 T w) ≤ numericalRadius T at hpr
          linarith
        · change φ (supBlock12 T w) ≤ numericalRadius T - |φ (supBlock11 T y)|
          rw [hs]; change φ (supBlock12 T w) ≤ numericalRadius T - -φ (supBlock11 T y)
          change -(numericalRadius T) ≤ φ (supBlock11 T y) + -φ (supBlock12 T w) at hml
          linarith
      linarith
    · refine Real.sSup_le ?_ (numericalRadius_nonneg T)
      rintro a ⟨w, ψ, h, rfl⟩
      have h0 : |ψ (supBlock22 T w)| ≤ numericalRadius T := by
        have hv := le_numericalRadius T
          (GenSup.isNormingPair_liftSnd h (by rw [norm_zero]; exact zero_le_one))
        rw [GenSup.liftSnd_apply, GenSup.apply_snd, map_zero, zero_add] at hv
        exact hv
      have hcomp : ‖ψ.comp (supBlock21 T)‖ ≤ numericalRadius T - |ψ (supBlock22 T w)| := by
        refine Gen.opNorm_le_of_apply_le (sub_nonneg.mpr h0) fun y hy => ?_
        rw [ContinuousLinearMap.comp_apply]
        have hp := le_numericalRadius T (GenSup.isNormingPair_liftSnd h hy.le)
        have hm := le_numericalRadius T
          (GenSup.isNormingPair_liftSnd h (by rw [norm_neg]; exact hy.le))
        rw [GenSup.liftSnd_apply, GenSup.apply_snd, map_add] at hp hm
        rw [map_neg, map_neg] at hm
        obtain ⟨hpl, hpr⟩ := abs_le.mp hp
        obtain ⟨hml, hmr⟩ := abs_le.mp hm
        rcases abs_cases (ψ (supBlock22 T w)) with ⟨hs, -⟩ | ⟨hs, -⟩
        · change ψ (supBlock21 T y) ≤ numericalRadius T - |ψ (supBlock22 T w)|
          rw [hs]
          change ψ (supBlock21 T y) + ψ (supBlock22 T w) ≤ numericalRadius T at hpr
          linarith
        · change ψ (supBlock21 T y) ≤ numericalRadius T - |ψ (supBlock22 T w)|
          rw [hs]
          change -(numericalRadius T) ≤ -ψ (supBlock21 T y) + ψ (supBlock22 T w) at hml
          linarith
      linarith
  · intro hZ
    have hdiag_norm : ∀ (S : Y →L[ℝ] Y) (R : W →L[ℝ] W),
        ‖T - GenSup.diag S R‖ =
          max ‖(supBlock11 T - S).coprod (supBlock12 T)‖
            ‖(supBlock21 T).coprod (supBlock22 T - R)‖ := by
      intro S R
      rw [hnorm (T - GenSup.diag S R)]
      congr 1
      · congr 1
        refine ContinuousLinearMap.ext fun z => ?_
        rw [coprod_apply_fst]
        change (T z).1 - S z.1 = (supBlock11 T z.1 - S z.1) + supBlock12 T z.2
        rw [← coprod_apply_fst T z]
        change supBlock11 T z.1 + supBlock12 T z.2 - S z.1 = _
        abel
      · congr 1
        refine ContinuousLinearMap.ext fun z => ?_
        rw [coprod_apply_snd]
        change (T z).2 - R z.2 = supBlock21 T z.1 + (supBlock22 T z.2 - R z.2)
        rw [← coprod_apply_snd T z]
        change supBlock21 T z.1 + supBlock22 T z.2 - R z.2 = _
        abel
    let A : Set ℝ := {a : ℝ | ∃ S : Y →L[ℝ] Y, numericalRadius S = 0 ∧
      a = ‖(supBlock11 T - S).coprod (supBlock12 T)‖}
    let B : Set ℝ := {a : ℝ | ∃ R : W →L[ℝ] W, numericalRadius R = 0 ∧
      a = ‖(supBlock21 T).coprod (supBlock22 T - R)‖}
    have hA : A.Nonempty := ⟨_, 0, numericalRadius_zero', rfl⟩
    have hB : B.Nonempty := ⟨_, 0, numericalRadius_zero', rfl⟩
    have hAb : BddBelow A := ⟨0, by rintro a ⟨_, -, rfl⟩; exact norm_nonneg _⟩
    have hBb : BddBelow B := ⟨0, by rintro b ⟨_, -, rfl⟩; exact norm_nonneg _⟩
    have hset : {a : ℝ | ∃ K : (Y × W) →L[ℝ] (Y × W), numericalRadius K = 0 ∧ a = ‖T - K‖} =
        {c : ℝ | ∃ a ∈ A, ∃ b ∈ B, c = max a b} := by
      ext c
      constructor
      · rintro ⟨K, hK, rfl⟩
        have hmem : K ∈ {K : (Y × W) →L[ℝ] (Y × W) | numericalRadius K = 0} := hK
        rw [hZ] at hmem
        obtain ⟨S, R, hS, hR, hdiag⟩ := hmem
        have hKeq : K = GenSup.diag S R := ContinuousLinearMap.ext fun z => hdiag z.1 z.2
        refine ⟨_, ⟨S, hS, rfl⟩, _, ⟨R, hR, rfl⟩, ?_⟩
        rw [hKeq, hdiag_norm]
      · rintro ⟨a, ⟨S, hS, rfl⟩, b, ⟨R, hR, rfl⟩, rfl⟩
        have hmem : GenSup.diag S R ∈ {K : (Y × W) →L[ℝ] (Y × W) |
            ∃ (S : Y →L[ℝ] Y) (R : W →L[ℝ] W),
              numericalRadius S = 0 ∧ numericalRadius R = 0 ∧ IsSupDiag K S R} :=
          ⟨S, R, hS, hR, fun _ _ => rfl⟩
        rw [← hZ] at hmem
        exact ⟨GenSup.diag S R, hmem, (hdiag_norm S R).symm⟩
    unfold quotientNorm
    rw [hset]
    exact sInf_max_prod hA hB hAb hBb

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
  refine ⟨?_, opNorm_oneSum_eq_max T, ?_⟩
  · refine le_antisymm ?_ (max_le ?_ ?_)
    · refine numericalRadius_le_of (le_max_of_le_left (colRadius_nonneg _ _)) fun x f h => ?_
      obtain ⟨hb₁, hb₂, h₁, h₂⟩ := GenSum.normingPair_parts h
      set f₁ := f.comp GenSum.inl1
      set f₂ := f.comp GenSum.inr1
      have he : f (T x) =
          (f₁ (GenSum.a11 T x.fst) + f₂ (GenSum.a21 T x.fst)) +
          (f₂ (GenSum.a22 T x.snd) + f₁ (GenSum.a12 T x.snd)) := by
        have hTx : T x = T (GenSum.inl1 x.fst) + T (GenSum.inr1 x.snd) := by
          rw [← map_add, ← GenSum.eq_inl1_add_inr1]
        rw [hTx, map_add, GenSum.apply_eq_add f (T (GenSum.inl1 x.fst)),
          GenSum.apply_eq_add f (T (GenSum.inr1 x.snd))]
        change (f₁ (GenSum.a11 T x.fst) + f₂ (GenSum.a21 T x.fst)) +
          (f₁ (GenSum.a12 T x.snd) + f₂ (GenSum.a22 T x.snd)) = _
        ring
      rw [he]
      have b₁ := one_col_eval_bound hb₁ hb₂ h₁ (GenSum.a11 T) (GenSum.a21 T)
      have b₂ := one_col_eval_bound hb₂ hb₁ h₂ (GenSum.a22 T) (GenSum.a12 T)
      have hx : ‖x.fst‖ + ‖x.snd‖ = 1 := by rw [← GenSum.norm1]; exact h.1
      calc _ ≤ |f₁ (GenSum.a11 T x.fst) + f₂ (GenSum.a21 T x.fst)| +
            |f₂ (GenSum.a22 T x.snd) + f₁ (GenSum.a12 T x.snd)| := abs_add_le _ _
        _ ≤ ‖x.fst‖ * colRadius (oneBlock11 T) (oneBlock21 T) +
            ‖x.snd‖ * colRadius (oneBlock22 T) (oneBlock12 T) := add_le_add b₁ b₂
        _ ≤ (‖x.fst‖ + ‖x.snd‖) * max (colRadius (oneBlock11 T) (oneBlock21 T))
              (colRadius (oneBlock22 T) (oneBlock12 T)) := by
            have m₁ := mul_le_mul_of_nonneg_left
              (le_max_left (colRadius (oneBlock11 T) (oneBlock21 T))
                (colRadius (oneBlock22 T) (oneBlock12 T))) (norm_nonneg x.fst)
            have m₂ := mul_le_mul_of_nonneg_left
              (le_max_right (colRadius (oneBlock11 T) (oneBlock21 T))
                (colRadius (oneBlock22 T) (oneBlock12 T))) (norm_nonneg x.snd)
            linarith
        _ = _ := by rw [hx, one_mul]
    · refine Real.sSup_le ?_ (numericalRadius_nonneg T)
      rintro a ⟨y, φ, h, rfl⟩
      obtain ⟨ψ, hψ, hψy⟩ := exists_dual_vector'' ℝ (oneBlock21 T y)
      have hψy' : ψ (oneBlock21 T y) = ‖oneBlock21 T y‖ := by simpa using hψy
      have hp := le_numericalRadius T (GenSum.isNormingPair_col h hψ)
      have hm := le_numericalRadius T (GenSum.isNormingPair_col h (by rwa [norm_neg]))
      rw [GenSum.testCol_apply, GenSum.inl1_fst, GenSum.inl1_snd] at hp hm
      change |φ (oneBlock11 T y) + ψ (oneBlock21 T y)| ≤ numericalRadius T at hp
      change |φ (oneBlock11 T y) + (-ψ) (oneBlock21 T y)| ≤ numericalRadius T at hm
      rw [hψy'] at hp
      rw [neg_apply, hψy'] at hm
      obtain ⟨-, hpr⟩ := abs_le.mp hp
      obtain ⟨hml, -⟩ := abs_le.mp hm
      rcases abs_cases (φ (oneBlock11 T y)) with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> linarith
    · refine Real.sSup_le ?_ (numericalRadius_nonneg T)
      rintro a ⟨w, ψ, h, rfl⟩
      obtain ⟨φ, hφ, hφw⟩ := exists_dual_vector'' ℝ (oneBlock12 T w)
      have hφw' : φ (oneBlock12 T w) = ‖oneBlock12 T w‖ := by simpa using hφw
      have hp := le_numericalRadius T (GenSum.isNormingPair_col2 h hφ)
      have hm := le_numericalRadius T (GenSum.isNormingPair_col2 h (by rwa [norm_neg]))
      rw [GenSum.testCol_apply, GenSum.inr1_fst, GenSum.inr1_snd] at hp hm
      change |φ (oneBlock12 T w) + ψ (oneBlock22 T w)| ≤ numericalRadius T at hp
      change |(-φ) (oneBlock12 T w) + ψ (oneBlock22 T w)| ≤ numericalRadius T at hm
      rw [hφw'] at hp
      rw [neg_apply, hφw'] at hm
      obtain ⟨-, hpr⟩ := abs_le.mp hp
      obtain ⟨hml, -⟩ := abs_le.mp hm
      rcases abs_cases (ψ (oneBlock22 T w)) with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> linarith
  · intro hZ
    have hdiag_norm : ∀ (S : Y →L[ℝ] Y) (R : W →L[ℝ] W),
        ‖T - GenSum.diag1 S R‖ =
          max (colNorm (fun y : Y => oneBlock11 T y - S y) (oneBlock21 T))
            (colNorm (oneBlock12 T) (fun w : W => oneBlock22 T w - R w)) := by
      intro S R
      have h11 : oneBlock11 (T - GenSum.diag1 S R) = fun y : Y => oneBlock11 T y - S y := by
        funext y; rfl
      have h21 : oneBlock21 (T - GenSum.diag1 S R) = oneBlock21 T := by
        funext y
        change oneBlock21 T y - R 0 = oneBlock21 T y
        rw [map_zero, sub_zero]
      have h12 : oneBlock12 (T - GenSum.diag1 S R) = oneBlock12 T := by
        funext w
        change oneBlock12 T w - S 0 = oneBlock12 T w
        rw [map_zero, sub_zero]
      have h22 : oneBlock22 (T - GenSum.diag1 S R) = fun w : W => oneBlock22 T w - R w := by
        funext w; rfl
      rw [opNorm_oneSum_eq_max (T - GenSum.diag1 S R), h11, h21, h12, h22]
    let A : Set ℝ := {a : ℝ | ∃ S : Y →L[ℝ] Y, numericalRadius S = 0 ∧
      a = colNorm (fun y : Y => oneBlock11 T y - S y) (oneBlock21 T)}
    let B : Set ℝ := {a : ℝ | ∃ R : W →L[ℝ] W, numericalRadius R = 0 ∧
      a = colNorm (oneBlock12 T) (fun w : W => oneBlock22 T w - R w)}
    have hA : A.Nonempty := ⟨_, 0, numericalRadius_zero', rfl⟩
    have hB : B.Nonempty := ⟨_, 0, numericalRadius_zero', rfl⟩
    have hAb : BddBelow A := ⟨0, by rintro a ⟨_, -, rfl⟩; exact colNorm_nonneg _ _⟩
    have hBb : BddBelow B := ⟨0, by rintro b ⟨_, -, rfl⟩; exact colNorm_nonneg _ _⟩
    have hset : {a : ℝ | ∃ K : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W),
          numericalRadius K = 0 ∧ a = ‖T - K‖} =
        {c : ℝ | ∃ a ∈ A, ∃ b ∈ B, c = max a b} := by
      ext c
      constructor
      · rintro ⟨K, hK, rfl⟩
        have hmem : K ∈ {K : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W) | numericalRadius K = 0} := hK
        rw [hZ] at hmem
        obtain ⟨S, R, hS, hR, hdiag⟩ := hmem
        have hKeq : K = GenSum.diag1 S R := ContinuousLinearMap.ext fun z => hdiag z.fst z.snd
        refine ⟨_, ⟨S, hS, rfl⟩, _, ⟨R, hR, rfl⟩, ?_⟩
        rw [hKeq, hdiag_norm]
      · rintro ⟨a, ⟨S, hS, rfl⟩, b, ⟨R, hR, rfl⟩, rfl⟩
        have hmem : GenSum.diag1 S R ∈ {K : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W) |
            ∃ (S : Y →L[ℝ] Y) (R : W →L[ℝ] W),
              numericalRadius S = 0 ∧ numericalRadius R = 0 ∧ IsOneDiag K S R} :=
          ⟨S, R, hS, hR, fun _ _ => rfl⟩
        rw [← hZ] at hmem
        exact ⟨GenSum.diag1 S R, hmem, (hdiag_norm S R).symm⟩
    unfold quotientNorm
    rw [hset]
    exact sInf_max_prod hA hB hAb hBb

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
  constructor
  · ext K
    constructor
    · intro hK
      have hr := (supSum_rows Y W K).1
      rw [hK] at hr
      have hRY : rowRadius (supBlock11 K) (supBlock12 K) ≤ 0 := by
        linarith [le_max_left (rowRadius (supBlock11 K) (supBlock12 K))
          (rowRadius (supBlock22 K) (supBlock21 K))]
      have hRW : rowRadius (supBlock22 K) (supBlock21 K) ≤ 0 := by
        linarith [le_max_right (rowRadius (supBlock11 K) (supBlock12 K))
          (rowRadius (supBlock22 K) (supBlock21 K))]
      have h11 : numericalRadius (supBlock11 K) = 0 := by
        refine le_antisymm (numericalRadius_le_of le_rfl fun y φ h => ?_) (numericalRadius_nonneg _)
        have hle := (le_rowRadius (supBlock11 K) (supBlock12 K) h).trans hRY
        linarith [norm_nonneg (φ.comp (supBlock12 K))]
      have h22 : numericalRadius (supBlock22 K) = 0 := by
        refine le_antisymm (numericalRadius_le_of le_rfl fun w ψ h => ?_) (numericalRadius_nonneg _)
        have hle := (le_rowRadius (supBlock22 K) (supBlock21 K) h).trans hRW
        linarith [norm_nonneg (ψ.comp (supBlock21 K))]
      have h12 : ∀ w : W, supBlock12 K w = 0 := by
        intro w
        by_contra hne
        have hn : ‖supBlock12 K w‖ ≠ 0 := norm_ne_zero_iff.mpr hne
        set y : Y := ‖supBlock12 K w‖⁻¹ • supBlock12 K w
        have hy : ‖y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
        obtain ⟨φ, hφ, hφy⟩ := exists_dual_vector ℝ y (by rw [hy]; exact one_ne_zero)
        have hpair : IsNormingPair y φ := ⟨hy, hφ, by simp [hφy, hy]⟩
        have hle := (le_rowRadius (supBlock11 K) (supBlock12 K) hpair).trans hRY
        have h0 : ‖φ.comp (supBlock12 K)‖ = 0 :=
          le_antisymm (by linarith [abs_nonneg (φ (supBlock11 K y))]) (norm_nonneg _)
        have hval : φ (supBlock12 K w) = 0 := by
          have := norm_eq_zero.mp h0
          exact DFunLike.congr_fun this w
        have h1 : φ y = 0 := by rw [map_smul, hval, smul_zero]
        linarith [hpair.2.2]
      have h21 : ∀ y : Y, supBlock21 K y = 0 := by
        intro y
        by_contra hne
        have hn : ‖supBlock21 K y‖ ≠ 0 := norm_ne_zero_iff.mpr hne
        set w : W := ‖supBlock21 K y‖⁻¹ • supBlock21 K y
        have hw : ‖w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
        obtain ⟨ψ, hψ, hψw⟩ := exists_dual_vector ℝ w (by rw [hw]; exact one_ne_zero)
        have hpair : IsNormingPair w ψ := ⟨hw, hψ, by simp [hψw, hw]⟩
        have hle := (le_rowRadius (supBlock22 K) (supBlock21 K) hpair).trans hRW
        have h0 : ‖ψ.comp (supBlock21 K)‖ = 0 :=
          le_antisymm (by linarith [abs_nonneg (ψ (supBlock22 K w))]) (norm_nonneg _)
        have hval : ψ (supBlock21 K y) = 0 := by
          have := norm_eq_zero.mp h0
          exact DFunLike.congr_fun this y
        have h1 : ψ w = 0 := by rw [map_smul, hval, smul_zero]
        linarith [hpair.2.2]
      refine ⟨supBlock11 K, supBlock22 K, h11, h22, fun y w => ?_⟩
      apply Prod.ext
      · rw [GenSup.apply_fst]
        change supBlock11 K y + supBlock12 K w = supBlock11 K y
        rw [h12 w, add_zero]
      · rw [GenSup.apply_snd]
        change supBlock21 K y + supBlock22 K w = supBlock22 K w
        rw [h21 y, zero_add]
    · rintro ⟨S, R, hS, hR, hdiag⟩
      have hKeq : K = GenSup.diag S R := ContinuousLinearMap.ext fun z => hdiag z.1 z.2
      rw [hKeq]
      exact GenSup.numericalRadius_diag_eq_zero hS hR
  · ext K
    constructor
    · intro hK
      have hc := (oneSum_cols Y W K).1
      rw [hK] at hc
      have hCY : colRadius (oneBlock11 K) (oneBlock21 K) ≤ 0 := by
        linarith [le_max_left (colRadius (oneBlock11 K) (oneBlock21 K))
          (colRadius (oneBlock22 K) (oneBlock12 K))]
      have hCW : colRadius (oneBlock22 K) (oneBlock12 K) ≤ 0 := by
        linarith [le_max_right (colRadius (oneBlock11 K) (oneBlock21 K))
          (colRadius (oneBlock22 K) (oneBlock12 K))]
      have h11 : numericalRadius (GenSum.a11 K) = 0 := by
        refine le_antisymm (numericalRadius_le_of le_rfl fun y φ h => ?_) (numericalRadius_nonneg _)
        have hle := (le_colRadius (GenSum.a11 K) (GenSum.a21 K) h).trans hCY
        linarith [norm_nonneg (GenSum.a21 K y)]
      have h22 : numericalRadius (GenSum.a22 K) = 0 := by
        refine le_antisymm (numericalRadius_le_of le_rfl fun w ψ h => ?_) (numericalRadius_nonneg _)
        have hle := (le_colRadius (GenSum.a22 K) (GenSum.a12 K) h).trans hCW
        linarith [norm_nonneg (GenSum.a12 K w)]
      have h21 : ∀ y : Y, GenSum.a21 K y = 0 := by
        intro y
        by_cases hy0 : y = 0
        · rw [hy0, map_zero]
        · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
          set u : Y := ‖y‖⁻¹ • y
          have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
          obtain ⟨φ, hφ, hφu⟩ := exists_dual_vector ℝ u (by rw [hu]; exact one_ne_zero)
          have hpair : IsNormingPair u φ := ⟨hu, hφ, by simp [hφu, hu]⟩
          have hle := (le_colRadius (GenSum.a11 K) (GenSum.a21 K) hpair).trans hCY
          have hu0 : GenSum.a21 K u = 0 :=
            norm_le_zero_iff.mp (by linarith [abs_nonneg (φ (GenSum.a11 K u))])
          have hy' : y = ‖y‖ • u := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
          rw [hy', map_smul, hu0, smul_zero]
      have h12 : ∀ w : W, GenSum.a12 K w = 0 := by
        intro w
        by_cases hw0 : w = 0
        · rw [hw0, map_zero]
        · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
          set u : W := ‖w‖⁻¹ • w
          have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
          obtain ⟨ψ, hψ, hψu⟩ := exists_dual_vector ℝ u (by rw [hu]; exact one_ne_zero)
          have hpair : IsNormingPair u ψ := ⟨hu, hψ, by simp [hψu, hu]⟩
          have hle := (le_colRadius (GenSum.a22 K) (GenSum.a12 K) hpair).trans hCW
          have hu0 : GenSum.a12 K u = 0 :=
            norm_le_zero_iff.mp (by linarith [abs_nonneg (ψ (GenSum.a22 K u))])
          have hw' : w = ‖w‖ • u := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
          rw [hw', map_smul, hu0, smul_zero]
      refine ⟨GenSum.a11 K, GenSum.a22 K, h11, h22, fun y w => ?_⟩
      have hKpair : K (WithLp.toLp (p := 1) ((y, w) : Y × W)) =
          K (GenSum.inl1 y) + K (GenSum.inr1 w) := by
        rw [← map_add, ← GenSum.toLp_pair]
      rw [hKpair]
      apply WithLp.ofLp_injective
      ext
      · change GenSum.a11 K y + GenSum.a12 K w = GenSum.a11 K y
        rw [h12 w, add_zero]
      · change GenSum.a21 K y + GenSum.a22 K w = GenSum.a22 K w
        rw [h21 y, zero_add]
    · rintro ⟨S, R, hS, hR, hdiag⟩
      have hKeq : K = GenSum.diag1 S R := ContinuousLinearMap.ext fun z => hdiag z.fst z.snd
      rw [hKeq]
      exact GenSum.numericalRadius_diag1_eq_zero hS hR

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
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := horth
  have hsup : ∀ (V : Type u_4) [NormedAddCommGroup V] [NormedSpace ℝ V],
      numericalIndex (H × V) = 0 := fun V _ _ => by
    have hle := Index.numericalIndex_le (X := H × V) (T := Index.rotationSup V e₁ e₂)
      (Index.norm_rotationSup h₁ h₂ h₁₂)
    rw [Index.numericalRadius_rotationSup h₁ h₂ h₁₂] at hle
    exact le_antisymm hle (Index.numericalIndex_nonneg _)
  have hsum : ∀ (V : Type u_4) [NormedAddCommGroup V] [NormedSpace ℝ V],
      numericalIndex (WithLp 1 (H × V)) = 0 := fun V _ _ => by
    have hle := Index.numericalIndex_le (X := WithLp 1 (H × V)) (T := Index.rotationSum V e₁ e₂)
      (Index.norm_rotationSum h₁ h₂ h₁₂)
    rw [Index.numericalRadius_rotationSum h₁ h₂ h₁₂] at hle
    exact le_antisymm hle (Index.numericalIndex_nonneg _)
  refine ⟨hsup W, ?_, hsum W, ?_⟩
  · rw [Index.numericalIndex_congr (Index.dualSupEquiv H W)]
    exact hsum (StrongDual ℝ W)
  · rw [Index.numericalIndex_congr (dualSumEquiv H W)]
    exact hsup (StrongDual ℝ W)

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
  have hden : (0 : ℝ) < 3 * r + 1 := by linarith
  have hcinv : (Real.sqrt (243 / 343))⁻¹ ^ 2 = (343 : ℝ) / 243 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hid : 343 / 243 - scalarG r =
      (3 * r - 1) ^ 2 * (27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157) / (972 * (3 * r + 1)) := by
    unfold scalarG
    field_simp [hden.ne']
    ring
  have hcub : 0 < 27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157 := axial_cubic_pos hr0 hr1
  refine ⟨hid, hcub, ?_, ?_⟩
  · rw [hcinv]
    exact axial_envelope_le hr0 hr1
  · intro heq
    rw [hcinv] at heq
    have hz : (3 * r - 1) ^ 2 * (27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157) /
        (972 * (3 * r + 1)) = 0 := by linarith
    have hmul : (3 * r - 1) ^ 2 * (27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157) = 0 :=
      (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    have hsq : (3 * r - 1) ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_right hcub.ne'
    nlinarith [hsq]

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
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    have h := norm_eq_one_of_sq (v := e₀)
    apply h
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [e₀, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ = 1 := by
    have h := norm_eq_one_of_sq (v := e₁)
    apply h
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [e₁, Fin.sum_univ_two]
  have hdecomp : ∀ v : EuclideanSpace ℝ (Fin 2), v = v.ofLp 0 • e₀ + v.ofLp 1 • e₁ := by
    intro v
    apply WithLp.ofLp_injective
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
      (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 = 1 := by
    intro v hv
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  have htoVec : ∀ p : ContactSplit.Point, ‖(WithLp.toLp 2 ![p.x, p.y] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    intro p
    apply norm_eq_one_of_sq
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact p.unit_sq
  let R : Row := ⟨⟪S e₀, e₀⟫_ℝ, ⟪S e₀, e₁⟫_ℝ, ⟪S e₁, e₁⟫_ℝ, ⟪b, e₀⟫_ℝ, ⟪b, e₁⟫_ℝ⟩
  have hsupport : ∀ (u w : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1),
      R.support ⟨u.ofLp 0, u.ofLp 1, hnorm_sq u hu⟩ ⟨w.ofLp 0, w.ofLp 1, hnorm_sq w hw⟩ =
        ⟪S u, w⟫_ℝ + ⟪b, u⟫_ℝ := by
    intro u w hu hw
    have hu' := hdecomp u
    have hw' := hdecomp w
    have hsym : ⟪S e₁, e₀⟫_ℝ = ⟪S e₀, e₁⟫_ℝ := by
      rw [hS e₁ e₀, real_inner_comm]
    have hSuw : ⟪S u, w⟫_ℝ =
        (R.xx * u.ofLp 0 + R.xy * u.ofLp 1) * w.ofLp 0 +
        (R.xy * u.ofLp 0 + R.yy * u.ofLp 1) * w.ofLp 1 := by
      conv_lhs => rw [hu', hw']
      rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hsym]
      dsimp only [R]
      ring
    have hbu : ⟪b, u⟫_ℝ = R.bx * u.ofLp 0 + R.byCoeff * u.ofLp 1 := by
      conv_lhs => rw [hu']
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      dsimp only [R]
      ring
    rw [hSuw, hbu]
    dsimp only [Row.support]
    ring
  let V : ℝ := sSup {a : ℝ | ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧
    a = |⟪S v, v⟫_ℝ + ⟪b, v⟫_ℝ|}
  have hV_nonneg : 0 ≤ V := Real.sSup_nonneg fun _ ⟨_, _, ha⟩ => ha ▸ abs_nonneg _
  have hV_bdd : BddAbove {a : ℝ | ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧
      a = |⟪S v, v⟫_ℝ + ⟪b, v⟫_ℝ|} := by
    refine ⟨‖S e₀‖ + ‖S e₁‖ + ‖b‖, ?_⟩
    rintro a ⟨v, hv, rfl⟩
    have hvsq := hnorm_sq v hv
    have hv0 : |v.ofLp 0| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v.ofLp 0 - 1), sq_nonneg (v.ofLp 0 + 1), sq_nonneg (v.ofLp 1)]
    have hv1 : |v.ofLp 1| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v.ofLp 1 - 1), sq_nonneg (v.ofLp 1 + 1), sq_nonneg (v.ofLp 0)]
    have hSv : ‖S v‖ ≤ ‖S e₀‖ + ‖S e₁‖ := by
      conv_lhs => rw [hdecomp v]
      rw [map_add, map_smul, map_smul]
      calc ‖v.ofLp 0 • S e₀ + v.ofLp 1 • S e₁‖
            ≤ ‖v.ofLp 0 • S e₀‖ + ‖v.ofLp 1 • S e₁‖ := norm_add_le _ _
        _ = |v.ofLp 0| * ‖S e₀‖ + |v.ofLp 1| * ‖S e₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖S e₀‖ + 1 * ‖S e₁‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hv0 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _))
        _ = ‖S e₀‖ + ‖S e₁‖ := by ring
    have h1 : |⟪S v, v⟫_ℝ| ≤ ‖S e₀‖ + ‖S e₁‖ :=
      (abs_real_inner_le_norm (S v) v).trans (by rw [hv, mul_one]; exact hSv)
    have h2 : |⟪b, v⟫_ℝ| ≤ ‖b‖ :=
      (abs_real_inner_le_norm b v).trans (by rw [hv, mul_one])
    calc |⟪S v, v⟫_ℝ + ⟪b, v⟫_ℝ| ≤ |⟪S v, v⟫_ℝ| + |⟪b, v⟫_ℝ| := abs_add_le _ _
      _ ≤ (‖S e₀‖ + ‖S e₁‖) + ‖b‖ := add_le_add h1 h2
  have hR_eval : ∀ p : ContactSplit.Point, |R.eval p| ≤ V := by
    intro p
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.x, p.y]
    have hv : ‖v‖ = 1 := htoVec p
    have heq : R.eval p = ⟪S v, v⟫_ℝ + ⟪b, v⟫_ℝ := by
      have hs := hsupport v v hv hv
      simpa [Row.eval, v] using hs
    rw [heq]
    exact le_csSup hV_bdd ⟨v, hv, rfl⟩
  have hscale : (Real.sqrt (243 / 343))⁻¹ = Real.sqrt (343 / 243) := by
    rw [← sqrt_ratio_inv, inv_inv]
  rw [hscale]
  refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) hV_nonneg)
  rintro a ⟨u, hu, rfl⟩
  let ε : ℝ := if 0 ≤ ⟪b, u⟫_ℝ then 1 else -1
  have hε_abs : |ε| = 1 := by
    dsimp [ε]; split_ifs <;> norm_num
  have hεb : ⟪b, ε • u⟫_ℝ = |⟪b, u⟫_ℝ| := by
    rw [real_inner_smul_right]
    dsimp [ε]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let u' : EuclideanSpace ℝ (Fin 2) := ε • u
  have hu' : ‖u'‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hε_abs, hu, mul_one]
  have hSu' : ‖S u'‖ = ‖S u‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, hε_abs, one_mul]
  obtain ⟨w, hw, hSuw⟩ : ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧ ⟪S u', w⟫_ℝ = ‖S u'‖ := by
    by_cases hz : S u' = 0
    · exact ⟨e₀, he₀_norm, by rw [hz, inner_zero_left, norm_zero]⟩
    · have hn : ‖S u'‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      refine ⟨‖S u'‖⁻¹ • S u', ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hn, one_mul]
  have hs := hsupport u' w hu' hw
  have hbound := Row.abs_support_le R V hR_eval
    ⟨u'.ofLp 0, u'.ofLp 1, hnorm_sq u' hu'⟩ ⟨w.ofLp 0, w.ofLp 1, hnorm_sq w hw⟩
  rw [hs, hSuw, hSu', hεb] at hbound
  exact (le_abs_self _).trans hbound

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
  have hS_eq : ∀ u : H, S u = A u - skewPart A u := by
    intro u
    rw [hS, skewPart]
    simp only [smul_apply, add_apply, sub_apply]
    module
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : H →L[ℝ] ℝ)
  have hMnorm : ∀ φ ∈ Φ, ‖φ‖ ≤ M := fun φ hφ => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM hφ
  obtain ⟨φ₀, hφ₀⟩ := hne
  have hM0 : 0 ≤ M := (norm_nonneg φ₀).trans (hMnorm φ₀ hφ₀)
  have hq_bdd : ∀ u : H, BddAbove {a : ℝ | ∃ φ ∈ Φ, a = φ u} := fun u => by
    refine ⟨M * ‖u‖, ?_⟩
    rintro a ⟨φ, hφ, rfl⟩
    calc φ u ≤ |φ u| := le_abs_self _
      _ ≤ ‖φ‖ * ‖u‖ := by rw [← Real.norm_eq_abs]; exact φ.le_opNorm u
      _ ≤ M * ‖u‖ := mul_le_mul_of_nonneg_right (hMnorm φ hφ) (norm_nonneg u)
  have habs_le_q : ∀ {φ : H →L[ℝ] ℝ}, φ ∈ Φ → ∀ u : H, |φ u| ≤ dualSetSup Φ u := by
    intro φ hφ u
    rw [abs_le]
    constructor
    · have hneg : -φ u ≤ dualSetSup Φ u :=
        le_csSup (hq_bdd u) ⟨-φ, hsymm φ hφ, rfl⟩
      linarith
    · exact le_csSup (hq_bdd u) ⟨φ, hφ, rfl⟩
  have hq_nonneg : ∀ u : H, 0 ≤ dualSetSup Φ u := fun u =>
    (abs_nonneg (φ₀ u)).trans (habs_le_q hφ₀ u)
  have hq_le : ∀ u : H, dualSetSup Φ u ≤ M * ‖u‖ := fun u =>
    csSup_le ⟨φ₀ u, φ₀, hφ₀, rfl⟩ fun _ ⟨φ, hφ, ha⟩ => ha ▸
      ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact φ.le_opNorm u)).trans
        (mul_le_mul_of_nonneg_right (hMnorm φ hφ) (norm_nonneg u))
  let V : ℝ := sSup {a : ℝ | ∃ u : H, ‖u‖ = 1 ∧ a = |⟪A u, u⟫_ℝ| + dualSetSup Φ u}
  have hV_nonneg : 0 ≤ V := Real.sSup_nonneg fun _ ⟨u, _, ha⟩ =>
    ha ▸ add_nonneg (abs_nonneg _) (hq_nonneg u)
  have hV_bdd : BddAbove {a : ℝ | ∃ u : H, ‖u‖ = 1 ∧ a = |⟪A u, u⟫_ℝ| + dualSetSup Φ u} := by
    refine ⟨‖A‖ + M, ?_⟩
    rintro a ⟨u, hu, rfl⟩
    have h1 : |⟪A u, u⟫_ℝ| ≤ ‖A‖ :=
      (abs_real_inner_le_norm (A u) u).trans
        (by rw [hu, mul_one]; exact (A.le_opNorm u).trans_eq (by rw [hu, mul_one]))
    have h2 : dualSetSup Φ u ≤ M := (hq_le u).trans_eq (by rw [hu, mul_one])
    exact add_le_add h1 h2
  have hscale : (Real.sqrt (243 / 343))⁻¹ = Real.sqrt (343 / 243) := by
    rw [← sqrt_ratio_inv, inv_inv]
  rw [hscale]
  refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) hV_nonneg)
  rintro a ⟨u, hu, rfl⟩
  have hφ_le : ∀ φ ∈ Φ, ‖S u‖ + φ u ≤ Real.sqrt (343 / 243) * V := by
    intro φ hφ
    have hVφ : ∀ v : H, ‖v‖ = 1 → |⟪v, A v⟫_ℝ + φ v| ≤ V := by
      intro v hv
      calc |⟪v, A v⟫_ℝ + φ v| ≤ |⟪v, A v⟫_ℝ| + |φ v| := abs_add_le _ _
        _ = |⟪A v, v⟫_ℝ| + |φ v| := by rw [real_inner_comm]
        _ ≤ |⟪A v, v⟫_ℝ| + dualSetSup Φ v := add_le_add le_rfl (habs_le_q hφ v)
        _ ≤ V := le_csSup hV_bdd ⟨v, hv, rfl⟩
    have hr := planar_reduction planarBound hdim A φ hVφ hu (norm_normalize_le (A u - skewPart A u))
    have hs := inner_sub_skewPart A (‖A u - skewPart A u‖⁻¹ • (A u - skewPart A u)) u
    rw [sub_apply, inner_normalize_self] at hs
    rw [hS_eq u]
    linarith [(abs_le.mp hr).2]
  have hq_bound : dualSetSup Φ u ≤ Real.sqrt (343 / 243) * V - ‖S u‖ :=
    csSup_le ⟨φ₀ u, φ₀, hφ₀, rfl⟩ fun _ ⟨φ, hφ, ha⟩ => ha ▸ by linarith [hφ_le φ hφ]
  linarith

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
  have : Nontrivial W := Index.nontrivial_of_numericalIndex_pos hW
  constructor
  · intro T
    have hfold_unit : ∀ (x : Y) (y : W), ‖x‖ ≤ 1 → ‖y‖ = 1 →
        numericalIndex W * ‖supBlock21 T x + supBlock22 T y‖ ≤
          rowRadius (supBlock22 T) (supBlock21 T) := by
      intro x y hx hy
      obtain ⟨φ, hφ, hφy⟩ := exists_dual_vector ℝ y (by rw [hy]; exact one_ne_zero)
      have hφy' : φ y = 1 := by simp [hφy, hy]
      set U : W →L[ℝ] W := supBlock22 T + φ.smulRight (supBlock21 T x) with hU
      have hUy : U y = supBlock21 T x + supBlock22 T y := by
        rw [hU, add_apply, ContinuousLinearMap.smulRight_apply, hφy',
          one_smul, add_comm]
      have hvU : numericalRadius U ≤ rowRadius (supBlock22 T) (supBlock21 T) := by
        refine numericalRadius_le_of (rowRadius_nonneg _ _) fun w ψ h => ?_
        have hval : ψ (U w) = ψ (supBlock22 T w) + φ w * (ψ.comp (supBlock21 T)) x := by
          rw [hU, add_apply, ContinuousLinearMap.smulRight_apply, map_add,
            map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
        have hφw : |φ w| ≤ 1 := GenSup.abs_apply_le_one hφ.le h.1.le
        have hcomp : |(ψ.comp (supBlock21 T)) x| ≤ ‖ψ.comp (supBlock21 T)‖ := by
          have h1 := (ψ.comp (supBlock21 T)).le_opNorm x
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) hx)
        rw [hval]
        calc |ψ (supBlock22 T w) + φ w * (ψ.comp (supBlock21 T)) x|
              ≤ |ψ (supBlock22 T w)| + |φ w| * |(ψ.comp (supBlock21 T)) x| := by
                rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |ψ (supBlock22 T w)| + 1 * ‖ψ.comp (supBlock21 T)‖ :=
              add_le_add le_rfl (mul_le_mul hφw hcomp (abs_nonneg _) zero_le_one)
          _ = |ψ (supBlock22 T w)| + ‖ψ.comp (supBlock21 T)‖ := by rw [one_mul]
          _ ≤ rowRadius (supBlock22 T) (supBlock21 T) := le_rowRadius _ _ h
      calc numericalIndex W * ‖supBlock21 T x + supBlock22 T y‖
            = numericalIndex W * ‖U y‖ := by rw [hUy]
        _ ≤ numericalIndex W * ‖U‖ :=
            mul_le_mul_of_nonneg_left ((U.le_opNorm y).trans_eq (by rw [hy, mul_one])) hW.le
        _ ≤ numericalRadius U := Gen.numericalIndex_mul_norm_le U
        _ ≤ rowRadius (supBlock22 T) (supBlock21 T) := hvU
    have hfold_ball : ∀ (x : Y) (y : W), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        numericalIndex W * ‖supBlock21 T x + supBlock22 T y‖ ≤
          rowRadius (supBlock22 T) (supBlock21 T) := by
      intro x y hx hy
      obtain ⟨t, u, ht0, ht1, hu, rfl⟩ :
          ∃ (t : ℝ) (u : W), 0 ≤ t ∧ t ≤ 1 ∧ ‖u‖ = 1 ∧ y = t • u := by
        by_cases hy0 : y = 0
        · obtain ⟨u, hu⟩ := exists_norm_eq W (show (0 : ℝ) ≤ 1 by norm_num)
          exact ⟨0, u, le_rfl, zero_le_one, hu, by rw [hy0, zero_smul]⟩
        · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
          refine ⟨‖y‖, ‖y‖⁻¹ • y, norm_nonneg y, hy, ?_, ?_⟩
          · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
          · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      have h₁ := hfold_unit x u hx hu
      have h₂ := hfold_unit x (-u) hx (by rw [norm_neg, hu])
      have a : 0 ≤ (1 + t) / 2 := by linarith
      have b : 0 ≤ (1 - t) / 2 := by linarith
      have hsplit : supBlock21 T x + supBlock22 T (t • u) =
          ((1 + t) / 2) • (supBlock21 T x + supBlock22 T u) +
          ((1 - t) / 2) • (supBlock21 T x + supBlock22 T (-u)) := by
        rw [map_smul, map_neg]
        module
      have hn := norm_add_le (((1 + t) / 2) • (supBlock21 T x + supBlock22 T u))
        (((1 - t) / 2) • (supBlock21 T x + supBlock22 T (-u)))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg a,
        abs_of_nonneg b] at hn
      rw [hsplit]
      calc numericalIndex W * ‖((1 + t) / 2) • (supBlock21 T x + supBlock22 T u) +
              ((1 - t) / 2) • (supBlock21 T x + supBlock22 T (-u))‖
            ≤ numericalIndex W * ((1 + t) / 2 * ‖supBlock21 T x + supBlock22 T u‖ +
              (1 - t) / 2 * ‖supBlock21 T x + supBlock22 T (-u)‖) :=
              mul_le_mul_of_nonneg_left hn hW.le
        _ = (1 + t) / 2 * (numericalIndex W * ‖supBlock21 T x + supBlock22 T u‖) +
            (1 - t) / 2 * (numericalIndex W * ‖supBlock21 T x + supBlock22 T (-u)‖) := by ring
        _ ≤ (1 + t) / 2 * rowRadius (supBlock22 T) (supBlock21 T) +
            (1 - t) / 2 * rowRadius (supBlock22 T) (supBlock21 T) :=
            add_le_add (mul_le_mul_of_nonneg_left h₁ a) (mul_le_mul_of_nonneg_left h₂ b)
        _ = rowRadius (supBlock22 T) (supBlock21 T) := by ring
    have hnorm : ‖(supBlock21 T).coprod (supBlock22 T)‖ ≤
        rowRadius (supBlock22 T) (supBlock21 T) / numericalIndex W := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm
        (div_nonneg (rowRadius_nonneg _ _) hW.le) fun z hz => ?_
      rw [le_div_iff₀ hW, mul_comm]
      change numericalIndex W * ‖supBlock21 T z.1 + supBlock22 T z.2‖ ≤ _
      exact hfold_ball z.1 z.2 (GenSup.norm_fst_le_one hz) (GenSup.norm_snd_le_one hz)
    exact (le_div_iff₀ hW).mp hnorm |> fun h => by linarith
  · intro T
    have hfold_col : ∀ w : W, ‖w‖ = 1 →
        numericalIndex W * (‖oneBlock12 T w‖ + ‖oneBlock22 T w‖) ≤
          colRadius (oneBlock22 T) (oneBlock12 T) := by
      intro w hw
      obtain ⟨φ, hφ, hφw⟩ := exists_dual_vector'' ℝ (GenSum.a12 T w)
      have hφw' : φ (GenSum.a12 T w) = ‖GenSum.a12 T w‖ := by simpa using hφw
      obtain ⟨z, hz, hzw⟩ : ∃ z : W, ‖z‖ = 1 ∧ GenSum.a22 T w = ‖GenSum.a22 T w‖ • z := by
        by_cases h0 : GenSum.a22 T w = 0
        · exact ⟨w, hw, by rw [h0, norm_zero, zero_smul]⟩
        · have hn : ‖GenSum.a22 T w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
          refine ⟨‖GenSum.a22 T w‖⁻¹ • GenSum.a22 T w, ?_, ?_⟩
          · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
          · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      set U : W →L[ℝ] W := GenSum.a22 T + (φ.comp (GenSum.a12 T)).smulRight z with hU
      have hUw : U w = (‖GenSum.a22 T w‖ + ‖GenSum.a12 T w‖) • z := by
        rw [hU, add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, hφw', add_smul, ← hzw]
      have hnorm : ‖U w‖ = ‖oneBlock12 T w‖ + ‖oneBlock22 T w‖ := by
        rw [hUw, norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_comm]
        rfl
      have hvU : numericalRadius U ≤ colRadius (oneBlock22 T) (oneBlock12 T) := by
        refine numericalRadius_le_of (colRadius_nonneg _ _) fun u ψ h => ?_
        have hval : ψ (U u) = ψ (GenSum.a22 T u) + φ (GenSum.a12 T u) * ψ z := by
          rw [hU, add_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul]
        have hψz : |ψ z| ≤ 1 := GenSup.abs_apply_le_one h.2.1.le hz.le
        have hφu : |φ (GenSum.a12 T u)| ≤ ‖GenSum.a12 T u‖ := by
          have h1 := φ.le_opNorm (GenSum.a12 T u)
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
        rw [hval]
        calc |ψ (GenSum.a22 T u) + φ (GenSum.a12 T u) * ψ z|
              ≤ |ψ (GenSum.a22 T u)| + |φ (GenSum.a12 T u)| * |ψ z| := by
                rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |ψ (GenSum.a22 T u)| + ‖GenSum.a12 T u‖ * 1 :=
              add_le_add le_rfl (mul_le_mul hφu hψz (abs_nonneg _) (norm_nonneg _))
          _ = |ψ (GenSum.a22 T u)| + ‖GenSum.a12 T u‖ := by rw [mul_one]
          _ ≤ colRadius (oneBlock22 T) (oneBlock12 T) :=
              le_colRadius (GenSum.a22 T) (GenSum.a12 T) h
      calc numericalIndex W * (‖oneBlock12 T w‖ + ‖oneBlock22 T w‖)
            = numericalIndex W * ‖U w‖ := by rw [hnorm]
        _ ≤ numericalIndex W * ‖U‖ :=
            mul_le_mul_of_nonneg_left ((U.le_opNorm w).trans_eq (by rw [hw, mul_one])) hW.le
        _ ≤ numericalRadius U := Gen.numericalIndex_mul_norm_le U
        _ ≤ colRadius (oneBlock22 T) (oneBlock12 T) := hvU
    have hcol : colNorm (oneBlock12 T) (oneBlock22 T) ≤
        colRadius (oneBlock22 T) (oneBlock12 T) / numericalIndex W := by
      refine Real.sSup_le ?_ (div_nonneg (colRadius_nonneg _ _) hW.le)
      rintro a ⟨w, hw, rfl⟩
      rw [le_div_iff₀ hW, mul_comm]
      exact hfold_col w hw
    exact (le_div_iff₀ hW).mp hcol |> fun h => by linarith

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
  have hs_pos : 0 < witnessScale := by
    unfold witnessScale
    positivity
  have hinv_eq : witnessScale⁻¹ = 7 * Real.sqrt 21 / 3 := by
    unfold witnessScale
    have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
    have h21p : Real.sqrt 21 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h21p]
    nlinarith [h21]
  have hsqrt_eq : 7 * Real.sqrt 21 / 3 = 7 * Real.sqrt (7 / 3) := by
    have h1 : 0 ≤ 7 * Real.sqrt 21 / 3 := by positivity
    have h2 : 0 ≤ 7 * Real.sqrt (7 / 3) := by positivity
    have hsq : (7 * Real.sqrt 21 / 3) ^ 2 = (7 * Real.sqrt (7 / 3)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hSup_eq : GenSup.witnessSupW e₁ e₂ w₁' = witnessScale • T := by
    refine ContinuousLinearMap.ext fun z => ?_
    ext
    · rw [GenSup.witnessSupW_fst, smul_apply, Prod.smul_fst,
        show z = (z.1, z.2) from rfl, hT z.1 z.2, witnessS_apply, GenSup.witnessCross_apply,
        real_inner_comm z.1 e₁, real_inner_comm z.1 e₂]
    · rw [GenSup.witnessSupW_snd, smul_apply, Prod.smul_snd,
        show z = (z.1, z.2) from rfl, hT z.1 z.2, smul_zero]
  have hSum_eq : GenSum.witnessSumW e₁ e₂ w₁ = witnessScale • T' := by
    refine ContinuousLinearMap.ext fun z => ?_
    have hz : z = WithLp.toLp (p := 1) ((z.fst, z.snd) : H × W) := rfl
    apply WithLp.ofLp_injective
    ext
    · change (GenSum.witnessSumW e₁ e₂ w₁ z).fst = witnessScale • (T' z).fst
      rw [GenSum.witnessSumW_fst, witnessS_apply, real_inner_comm z.fst e₁, real_inner_comm z.fst e₂]
      conv_rhs => rw [hz, hT' z.fst z.snd]
      rfl
    · change (GenSum.witnessSumW e₁ e₂ w₁ z).snd = witnessScale • (T' z).snd
      rw [GenSum.witnessSumW_snd, GenSum.witnessCol_apply, real_inner_comm z.fst e₂]
      conv_rhs => rw [hz, hT' z.fst z.snd]
      rfl
  have hqSup_s : quotientNorm (GenSup.witnessSupW e₁ e₂ w₁') = 1 :=
    GenSup.quotientNorm_witnessSupW he₁ he₂ he₁₂ hw.1 hw.2.1 hw.2.2
  have hqSum_s : quotientNorm (GenSum.witnessSumW e₁ e₂ w₁) = 1 :=
    GenSum.quotientNorm_witnessSumW he₁ he₂ he₁₂ hw.1 hw.2.1 hw.2.2
  have hvSup_le_s : numericalRadius (GenSup.witnessSupW e₁ e₂ w₁') ≤ 9 * witnessScale :=
    GenSup.numericalRadius_witnessSupW_le he₁ he₂ he₁₂ hw.2.1.le
  have hvSum_le_s : numericalRadius (GenSum.witnessSumW e₁ e₂ w₁) ≤ 9 * witnessScale :=
    GenSum.numericalRadius_witnessSumW_le he₁ he₂ he₁₂ hw.1
  have hvSup : numericalRadius T = 9 := by
    refine le_antisymm ?_ ?_
    · rw [hSup_eq, Index.numericalRadius_smul, abs_of_pos hs_pos] at hvSup_le_s
      nlinarith
    · have hp := le_numericalRadius T
        (GenSup.isNormingPair_liftFst (Gen.isNormingPair_inner he₂) (by rw [norm_neg, hw.1]))
      rw [GenSup.liftFst_apply, hT e₂ (-w₁), innerSL_apply_apply, map_neg, hw.2.2] at hp
      dsimp only at hp
      rw [real_inner_comm e₁ e₂, he₁₂, real_inner_self_eq_norm_sq, he₂] at hp
      simp only [mul_zero, zero_smul, one_pow, one_smul, zero_sub, mul_neg, mul_one,
        inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he₂] at hp
      norm_num at hp
      exact hp
  have hvSum : numericalRadius T' = 9 := by
    refine le_antisymm ?_ ?_
    · rw [hSum_eq, Index.numericalRadius_smul, abs_of_pos hs_pos] at hvSum_le_s
      nlinarith
    · have hp := le_numericalRadius T'
        (GenSum.isNormingPair_col (Gen.isNormingPair_inner he₂) (by rw [norm_neg, hw.2.1]))
      rw [GenSum.testCol_apply, GenSum.inl1_apply, hT' e₂ 0] at hp
      change |⟪e₂, (7 * ⟪e₂, e₁⟫_ℝ) • e₁ - ⟪e₂, e₂⟫_ℝ • e₂⟫_ℝ +
        (-w₁') ((8 * ⟪e₂, e₂⟫_ℝ) • w₁)| ≤ numericalRadius T' at hp
      rw [real_inner_comm e₁ e₂, he₁₂, real_inner_self_eq_norm_sq, he₂,
        neg_apply, map_smul, hw.2.2] at hp
      simp only [mul_zero, zero_smul, one_pow, one_smul, zero_sub, inner_neg_right,
        real_inner_self_eq_norm_sq, he₂, smul_eq_mul, mul_one] at hp
      norm_num at hp
      exact hp
  have hqSup : quotientNorm T = 7 * Real.sqrt 21 / 3 := by
    rw [hSup_eq, quotientNorm_smul_pos hs_pos] at hqSup_s
    calc quotientNorm T = witnessScale⁻¹ * (witnessScale * quotientNorm T) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      _ = witnessScale⁻¹ := by rw [hqSup_s, mul_one]
      _ = 7 * Real.sqrt 21 / 3 := hinv_eq
  have hqSum : quotientNorm T' = 7 * Real.sqrt 21 / 3 := by
    rw [hSum_eq, quotientNorm_smul_pos hs_pos] at hqSum_s
    calc quotientNorm T' = witnessScale⁻¹ * (witnessScale * quotientNorm T') := by
          rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      _ = witnessScale⁻¹ := by rw [hqSum_s, mul_one]
      _ = 7 * Real.sqrt 21 / 3 := hinv_eq
  refine ⟨hvSup, hvSum, hqSup, hqSum, hsqrt_eq, ?_, ?_⟩
  · calc secondNumericalIndex (H × W) ≤ numericalRadius (GenSup.witnessSupW e₁ e₂ w₁') :=
          secondNumericalIndex_le hqSup_s
      _ ≤ 9 * witnessScale := hvSup_le_s
      _ = Real.sqrt (243 / 343) := Gen.witnessScale_nine
  · calc secondNumericalIndex (WithLp 1 (H × W)) ≤ numericalRadius (GenSum.witnessSumW e₁ e₂ w₁) :=
          secondNumericalIndex_le hqSum_s
      _ ≤ 9 * witnessScale := hvSum_le_s
      _ = Real.sqrt (243 / 343) := Gen.witnessScale_nine

end SupportingLemmas

end SecondNumericalIndexOfRealHilbertSupAndS
