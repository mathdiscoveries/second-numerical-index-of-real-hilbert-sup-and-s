/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.IndexZero
public import SecondNumericalIndexOfRealHilbertSupAndS.IndexIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Every `t ∈ [0, 1]` is the numerical index of a real plane

This proves the cited hypothesis `TwoDimNumericalIndexValues` (Duncan, McGregor,
Pryce and White 1970, Theorem 3.6, restricted to `(0, c]`), and the theorem for
every `t ∈ [0, 1]`.

The route is connectedness and continuity.

1. In every real normed space, for `α ≥ 0`, with `M(α, T) = max ‖I + αT‖ ‖I − αT‖`,
   `1 + α v(T) ≤ M(α, T)` and `‖I + αT‖ ≤ 1 + α v(T) + 2α² ‖T‖²`. The first is the
   value of a norming pair `(x, f)` at `(I ± αT) x`. For the second, put
   `y = x + αTx` and let `g` norm `y`; then `(y/‖y‖, g)` is a norming pair, so
   `g(Ty) ≤ ‖y‖ v(T)`, and `g(Tx) = g(Ty) − α g(T²x)`.
2. Transfer. If `e : X ≅ Y` has `‖e x‖ ≤ a‖x‖` and `‖e⁻¹ y‖ ≤ b‖y‖` with
   `λ = ab ≥ 1`, then `n(Y) ≥ n(X)/λ² − (λ − 1)/α − 2α` for every `α > 0`: for
   `‖S‖ = 1` and `T = e⁻¹Se`, chain `1 + α n(X)/λ ≤ 1 + α v(T) ≤ M(α, T) ≤
   λ M(α, S) ≤ λ(1 + α v(S) + 2α²)`.
3. The plane `Plane s` is `ℝ²` with the norm `max (|1 − s| ‖x‖₂) (|s| ‖x‖∞)`. For
   `s, s' ∈ [0, 1]` the identity has distortion `(1 + 3|s − s'|)²`, so
   `s ↦ n(Plane s)` is continuous on `[0, 1]`.
4. `Plane 0` is the Euclidean plane, with `n = 0` (a rotation has `v = 0`), and
   `Plane 1` is `ℓ∞²`, with `n = 1` (the norming pairs `(e_i ± e_j, e_i*)` give
   `v(T) ≥ ‖T‖`).
5. The intermediate value theorem on `[0, 1]`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

namespace TwoDim

open Index

/-! ### Two-sided bounds for the numerical radius -/

section Bounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `‖I + α T‖ ≤ 1 + α v(T) + 2 α² ‖T‖²` for `α ≥ 0`. -/
theorem norm_one_add_smul_le (T : X →L[ℝ] X) {α : ℝ} (hα : 0 ≤ α) :
    ‖(1 : X →L[ℝ] X) + α • T‖ ≤ 1 + α * numericalRadius T + 2 * α ^ 2 * ‖T‖ ^ 2 := by
  have hv0 := numericalRadius_nonneg T
  have hvT := numericalRadius_le_norm T
  have hT0 := norm_nonneg T
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have happ : ((1 : X →L[ℝ] X) + α • T) x = x + α • T x := by simp
  rw [happ]
  set y := x + α • T x with hy_def
  rcases eq_or_ne ‖y‖ 0 with hy | hy
  · rw [hy]
    have := norm_nonneg x
    positivity
  have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
  obtain ⟨g, hg, hgy⟩ := exists_dual_vector ℝ y hy
  have hgy' : g y = ‖y‖ := hgy
  have hpair : IsNormingPair (‖y‖⁻¹ • y) g := by
    refine ⟨?_, hg, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy]
    · rw [map_smul, smul_eq_mul, hgy', inv_mul_cancel₀ hy]
  have h1 : |g (T (‖y‖⁻¹ • y))| ≤ numericalRadius T := le_numericalRadius T hpair
  rw [map_smul, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h1
  have h2 : g (T y) ≤ ‖y‖ * numericalRadius T :=
    (le_abs_self _).trans ((inv_mul_le_iff₀ hpos).mp h1)
  have hgx : g x ≤ ‖x‖ := by
    have := g.le_opNorm x
    rw [hg, one_mul] at this
    exact (le_abs_self _).trans this
  have hgTT : -g (T (T x)) ≤ ‖T‖ ^ 2 * ‖x‖ := by
    have h3 := g.le_opNorm (T (T x))
    have h4 := T.le_opNorm (T x)
    have h5 := T.le_opNorm x
    rw [hg, one_mul, Real.norm_eq_abs] at h3
    have := neg_le_abs (g (T (T x)))
    nlinarith
  have hy_le : ‖y‖ ≤ (1 + α * ‖T‖) * ‖x‖ := by
    calc ‖y‖ ≤ ‖x‖ + ‖α • T x‖ := norm_add_le _ _
      _ = ‖x‖ + α * ‖T x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
      _ ≤ ‖x‖ + α * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
      _ = (1 + α * ‖T‖) * ‖x‖ := by ring
  have hsplit : ‖y‖ = g x + α * (g (T y) - α * g (T (T x))) := by
    rw [← hgy', hy_def]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hA : α * g (T y) ≤ α * ((1 + α * ‖T‖) * ‖x‖ * numericalRadius T) :=
    mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right hy_le hv0)) hα
  have hB : α ^ 2 * -g (T (T x)) ≤ α ^ 2 * (‖T‖ ^ 2 * ‖x‖) :=
    mul_le_mul_of_nonneg_left hgTT (sq_nonneg α)
  have hC : α ^ 2 * ‖T‖ * ‖x‖ * numericalRadius T ≤ α ^ 2 * ‖T‖ * ‖x‖ * ‖T‖ :=
    mul_le_mul_of_nonneg_left hvT (by positivity)
  nlinarith

/-- `1 + α v(T) ≤ max ‖I + α T‖ ‖I − α T‖` for `α ≥ 0`. -/
theorem one_add_mul_numericalRadius_le [Nontrivial X] (T : X →L[ℝ] X) {α : ℝ} (hα : 0 ≤ α) :
    1 + α * numericalRadius T ≤
      max ‖(1 : X →L[ℝ] X) + α • T‖ ‖(1 : X →L[ℝ] X) - α • T‖ := by
  set M := max ‖(1 : X →L[ℝ] X) + α • T‖ ‖(1 : X →L[ℝ] X) - α • T‖ with hM_def
  have hpair : ∀ (x : X) (f : X →L[ℝ] ℝ), IsNormingPair x f → 1 + α * |f (T x)| ≤ M := by
    intro x f h
    have hle : ∀ A : X →L[ℝ] X, f (A x) ≤ ‖A‖ := fun A =>
      (le_abs_self _).trans (normingPair_apply_le A h)
    have h1 := hle ((1 : X →L[ℝ] X) + α • T)
    have h2 := hle ((1 : X →L[ℝ] X) - α • T)
    simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, map_add, map_sub,
      map_smul, smul_eq_mul, h.2.2] at h1 h2
    rcases abs_cases (f (T x)) with ⟨h3, -⟩ | ⟨h3, -⟩
    · rw [h3]
      exact h1.trans (le_max_left _ _)
    · rw [h3]
      linarith [le_max_right ‖(1 : X →L[ℝ] X) + α • T‖ ‖(1 : X →L[ℝ] X) - α • T‖]
  obtain ⟨x₀, f₀, h₀⟩ := exists_normingPair (X := X)
  have hM1 : 1 ≤ M := by
    have := hpair x₀ f₀ h₀
    nlinarith [abs_nonneg (f₀ (T x₀))]
  rcases hα.eq_or_lt with rfl | hpos
  · simpa using hM1
  · have hv : numericalRadius T ≤ (M - 1) / α :=
      numericalRadius_le_of (div_nonneg (by linarith) hpos.le) fun x f h => by
        rw [le_div_iff₀ hpos]
        linarith [hpair x f h]
    rw [le_div_iff₀ hpos] at hv
    linarith

end Bounds

/-! ### Transfer along an isomorphism -/

section Transfer

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Conjugation by `e` multiplies operator norms by at most `a b`. -/
theorem norm_conj_le (e : X ≃L[ℝ] Y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ x, ‖e x‖ ≤ a * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ b * ‖y‖) (A : Y →L[ℝ] Y) :
    ‖(e.symm : Y →L[ℝ] X).comp (A.comp (e : X →L[ℝ] Y))‖ ≤ a * b * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 := he' (A (e x))
  have h2 := A.le_opNorm (e x)
  have h3 := he x
  have hA := norm_nonneg A
  calc ‖e.symm (A (e x))‖ ≤ b * ‖A (e x)‖ := h1
    _ ≤ b * (‖A‖ * (a * ‖x‖)) := by gcongr; exact h2.trans (by gcongr)
    _ = a * b * ‖A‖ * ‖x‖ := by ring

/-- Transfer of the numerical index along an isomorphism of distortion `λ = a b`:
`n(Y) ≥ n(X)/λ² − (λ − 1)/α − 2α` for every `α > 0`. -/
theorem numericalIndex_transfer [Nontrivial X] [Nontrivial Y] (e : X ≃L[ℝ] Y) {a b α : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ∀ x, ‖e x‖ ≤ a * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ b * ‖y‖)
    (hab : 1 ≤ a * b) (hα : 0 < α) :
    numericalIndex X / (a * b) ^ 2 - (a * b - 1) / α - 2 * α ≤ numericalIndex Y := by
  set l := a * b with hl
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hab
  unfold numericalIndex
  refine le_csInf ⟨_, ContinuousLinearMap.id ℝ Y, ContinuousLinearMap.norm_id, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  set T : X →L[ℝ] X := (e.symm : Y →L[ℝ] X).comp (S.comp (e : X →L[ℝ] Y)) with hT
  have hST : (e.symm.symm : X →L[ℝ] Y).comp (T.comp (e.symm : Y →L[ℝ] X)) = S := by
    ext y
    simp [T]
  have hT1 : 1 ≤ l * ‖T‖ := by
    have h := norm_conj_le e.symm hb ha he' (by simpa using he) T
    rw [hST, hS] at h
    linarith [mul_comm a b]
  have hplus : (1 : X →L[ℝ] X) + α • T =
      (e.symm : Y →L[ℝ] X).comp (((1 : Y →L[ℝ] Y) + α • S).comp (e : X →L[ℝ] Y)) := by
    ext x
    simp [T]
  have hminus : (1 : X →L[ℝ] X) - α • T =
      (e.symm : Y →L[ℝ] X).comp (((1 : Y →L[ℝ] Y) - α • S).comp (e : X →L[ℝ] Y)) := by
    ext x
    simp [T]
  have hMX : max ‖(1 : X →L[ℝ] X) + α • T‖ ‖(1 : X →L[ℝ] X) - α • T‖ ≤
      l * max ‖(1 : Y →L[ℝ] Y) + α • S‖ ‖(1 : Y →L[ℝ] Y) - α • S‖ := by
    rw [hplus, hminus]
    refine max_le ((norm_conj_le e ha hb he he' _).trans ?_)
      ((norm_conj_le e ha hb he he' _).trans ?_)
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hl0.le
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hl0.le
  have hMY : max ‖(1 : Y →L[ℝ] Y) + α • S‖ ‖(1 : Y →L[ℝ] Y) - α • S‖ ≤
      1 + α * numericalRadius S + 2 * α ^ 2 := by
    have h1 := norm_one_add_smul_le S hα.le
    have h2 := norm_one_add_smul_le (-S) hα.le
    rw [hS] at h1
    rw [norm_neg, hS, numericalRadius_neg, smul_neg, ← sub_eq_add_neg] at h2
    exact max_le (by linarith) (by linarith)
  have hB := one_add_mul_numericalRadius_le T hα.le
  have hn := numericalIndex_mul_norm_le T
  have hn0 := numericalIndex_nonneg X
  set n := numericalIndex X
  set v := numericalRadius S
  -- `n / λ ≤ n ‖T‖` since `λ ‖T‖ ≥ 1`
  have hu : n / l ≤ n * ‖T‖ := by
    rw [div_le_iff₀ hl0]
    nlinarith
  have hchain : 1 + α * (n / l) ≤ l * (1 + α * v + 2 * α ^ 2) := by
    have h1 : α * (n / l) ≤ α * (n * ‖T‖) := mul_le_mul_of_nonneg_left hu hα.le
    have h2 : α * (n * ‖T‖) ≤ α * numericalRadius T := mul_le_mul_of_nonneg_left hn hα.le
    have h3 := mul_le_mul_of_nonneg_left hMY hl0.le
    linarith
  have hkey : (α * (n / l) - l * (l - 1) - 2 * l * α ^ 2) / (l * α) ≤ v := by
    rw [div_le_iff₀ (mul_pos hl0 hα)]
    nlinarith [sq_nonneg (l - 1)]
  calc n / l ^ 2 - (l - 1) / α - 2 * α
      = (α * (n / l) - l * (l - 1) - 2 * l * α ^ 2) / (l * α) := by
        have := hl0.ne'
        have := hα.ne'
        field_simp
    _ ≤ v := hkey

end Transfer

/-! ### The path of planes -/

/-- `ℝ²` with the norm `max (|1 - s| ‖x‖₂) (|s| ‖x‖∞)`. -/
def Plane (_s : ℝ) : Type := Fin 2 → ℝ

instance (s : ℝ) : AddCommGroup (Plane s) := inferInstanceAs (AddCommGroup (Fin 2 → ℝ))

instance (s : ℝ) : Module ℝ (Plane s) := inferInstanceAs (Module ℝ (Fin 2 → ℝ))

/-- The coordinates of a point of `Plane s`. -/
def toVec (s : ℝ) : Plane s ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.refl ℝ (Fin 2 → ℝ)

/-- The embedding `x ↦ ((1 - s) x, s x)` into `ℓ₂² × ℓ∞²`. -/
def embed (s : ℝ) : Plane s →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) :=
  LinearMap.prod
    ((1 - s) • ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ (toVec s).toLinearMap))
    (s • (toVec s).toLinearMap)

theorem embed_apply (s : ℝ) (x : Plane s) :
    embed s x = ((1 - s) • WithLp.toLp 2 (toVec s x), s • toVec s x) := rfl

theorem embed_injective (s : ℝ) : Function.Injective (embed s) := by
  intro x y h
  rw [embed_apply, embed_apply, Prod.mk.injEq] at h
  apply (toVec s).injective
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using h.1
  · exact smul_right_injective _ hs h.2

instance (s : ℝ) : NormedAddCommGroup (Plane s) :=
  NormedAddCommGroup.induced (Plane s) _ (embed s) (embed_injective s)

instance (s : ℝ) : NormedSpace ℝ (Plane s) := NormedSpace.induced ℝ (Plane s) _ (embed s)

theorem norm_plane (s : ℝ) (x : Plane s) :
    ‖x‖ = max (|1 - s| * ‖WithLp.toLp 2 (toVec s x)‖) (|s| * ‖toVec s x‖) := by
  change ‖embed s x‖ = _
  rw [embed_apply, Prod.norm_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem finrank_plane (s : ℝ) : Module.finrank ℝ (Plane s) = 2 :=
  (toVec s).finrank_eq.trans (Module.finrank_fin_fun ℝ)

instance (s : ℝ) : Nontrivial (Plane s) := (toVec s).symm.injective.nontrivial

/-- The squared Euclidean norm in coordinates. -/
theorem euclid_sq (v : Fin 2 → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem sup_le_euclid (v : Fin 2 → ℝ) : ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => (WithLp.toLp 2 v) j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem euclid_le_two_sup (v : Fin 2 → ℝ) : ‖WithLp.toLp 2 v‖ ≤ 2 * ‖v‖ := by
  have h0 : |v 0| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v 1
  have h0' : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1' : v 1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), euclid_sq]
  nlinarith [norm_nonneg v]

/-- The identity of `ℝ²`, from `Plane s` to `Plane s'`. -/
def reparam (s s' : ℝ) : Plane s ≃ₗ[ℝ] Plane s' := (toVec s).trans (toVec s').symm

theorem toVec_reparam (s s' : ℝ) (x : Plane s) : toVec s' (reparam s s' x) = toVec s x :=
  (toVec s').apply_symm_apply _

theorem reparam_symm (s s' : ℝ) : (reparam s s').symm = reparam s' s :=
  LinearEquiv.ext fun _ => rfl

/-- For `s, s' ∈ [0, 1]` the identity `Plane s → Plane s'` has norm at most
`1 + 3 |s − s'|`. -/
theorem norm_reparam_le {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (x : Plane s) : ‖reparam s s' x‖ ≤ (1 + 3 * |s - s'|) * ‖x‖ := by
  rw [norm_plane, norm_plane, toVec_reparam]
  have hIE := sup_le_euclid (toVec s x)
  have hE2 := euclid_le_two_sup (toVec s x)
  have hI0 := norm_nonneg (toVec s x)
  set E := ‖WithLp.toLp 2 (toVec s x)‖
  set I := ‖toVec s x‖
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1,
    abs_of_nonneg (sub_nonneg.mpr hs'.2), abs_of_nonneg hs'.1]
  have hd1 := le_abs_self (s - s')
  have hd2 := neg_abs_le (s - s')
  have hd0 := abs_nonneg (s - s')
  set d := |s - s'|
  set N := max ((1 - s) * E) (s * I)
  have hN1 : (1 - s) * E ≤ N := le_max_left _ _
  have hN2 : s * I ≤ N := le_max_right _ _
  have hEN : E ≤ 3 * N := by
    rcases le_or_gt s (2 / 3) with h | h
    · nlinarith
    · nlinarith
  refine max_le ?_ ?_
  · nlinarith
  · nlinarith

/-- The identity `Plane s → Plane s'` as a continuous linear equivalence. -/
def reparamL {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) :
    Plane s ≃L[ℝ] Plane s' :=
  (reparam s s').toContinuousLinearEquivOfBounds (1 + 3 * |s - s'|) (1 + 3 * |s' - s|)
    (norm_reparam_le hs hs') fun y => by
      rw [reparam_symm]
      exact norm_reparam_le hs' hs y

/-- A modulus of continuity for `s ↦ n(Plane s)` on `[0, 1]`. -/
theorem numericalIndex_plane_sub_le {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hs' : s' ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    numericalIndex (Plane s) - numericalIndex (Plane s') ≤
      255 * |s - s'| + 15 * |s - s'| / α + 2 * α := by
  have hd0 := abs_nonneg (s - s')
  have hd1 : |s - s'| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  have hcomm : |s' - s| = |s - s'| := abs_sub_comm _ _
  set d := |s - s'|
  have ht := numericalIndex_transfer (reparamL hs hs') (a := 1 + 3 * d) (b := 1 + 3 * d)
    (by positivity) (by positivity) (norm_reparam_le hs hs')
    (fun y => by
      change ‖(reparam s s').symm y‖ ≤ _
      rw [reparam_symm, ← hcomm]
      exact norm_reparam_le hs' hs y)
    (by nlinarith) hα
  set n := numericalIndex (Plane s)
  have hn0 : 0 ≤ n := numericalIndex_nonneg _
  have hn1 : n ≤ 1 := by
    have h := numericalIndex_le (T := ContinuousLinearMap.id ℝ (Plane s))
      ContinuousLinearMap.norm_id
    exact h.trans ((numericalRadius_le_norm _).trans_eq ContinuousLinearMap.norm_id)
  set L := ((1 + 3 * d) * (1 + 3 * d)) ^ 2
  have hL1 : 1 ≤ L := by
    have : 1 ≤ (1 + 3 * d) * (1 + 3 * d) := by nlinarith
    nlinarith
  have hL : L ≤ 1 + 255 * d := by
    have h2 : d ^ 2 ≤ d := pow_le_of_le_one hd0 hd1 (by norm_num)
    have h3 : d ^ 3 ≤ d := pow_le_of_le_one hd0 hd1 (by norm_num)
    have h4 : d ^ 4 ≤ d := pow_le_of_le_one hd0 hd1 (by norm_num)
    calc L = 1 + 12 * d + 54 * d ^ 2 + 108 * d ^ 3 + 81 * d ^ 4 := by ring
      _ ≤ 1 + 255 * d := by nlinarith
  have hnL : n - (L - 1) ≤ n / L := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hl : (1 + 3 * d) * (1 + 3 * d) - 1 ≤ 15 * d := by nlinarith
  have hq : ((1 + 3 * d) * (1 + 3 * d) - 1) / α ≤ 15 * d / α :=
    div_le_div_of_nonneg_right hl hα.le
  linarith

/-- `s ↦ n(Plane s)` is continuous on `[0, 1]`. -/
theorem continuousOn_numericalIndex_plane :
    ContinuousOn (fun s : ℝ => numericalIndex (Plane s)) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  have key : ∀ {p q : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
      |p - q| < min (ε / 1020) (ε ^ 2 / 480) →
        numericalIndex (Plane p) - numericalIndex (Plane q) < ε := by
    intro p q hp hq hpq
    have h := numericalIndex_plane_sub_le hp hq (α := ε / 8) (by positivity)
    have h1 : |p - q| < ε / 1020 := hpq.trans_le (min_le_left _ _)
    have h2 : |p - q| < ε ^ 2 / 480 := hpq.trans_le (min_le_right _ _)
    have h3 : 15 * |p - q| / (ε / 8) < ε / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨min (ε / 1020) (ε ^ 2 / 480), by positivity, fun s' hs' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rw [abs_sub_lt_iff]
  exact ⟨key hs' hs hd, key hs hs' (by rwa [abs_sub_comm])⟩

/-! ### The endpoints -/

/-- A real inner product space of dimension at least two has numerical index zero. -/
theorem numericalIndex_hilbert_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hdim : 2 ≤ Module.rank ℝ H) : numericalIndex H = 0 := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthonormal_pair hdim
  have hJ : ‖planeRotation e₁ e₂‖ = 1 := by
    refine le_antisymm ((planeRotation e₁ e₂).opNorm_le_bound zero_le_one fun x => ?_) ?_
    · rw [one_mul]
      exact norm_planeRotation_apply_le h₁ h₂ h₁₂ x
    · have h := (planeRotation e₁ e₂).le_opNorm e₁
      rwa [planeRotation_first h₁ h₁₂, h₂, h₁, mul_one] at h
  have hv : numericalRadius (planeRotation e₁ e₂) = 0 := by
    refine le_antisymm (numericalRadius_le_of le_rfl fun x f h => ?_) (numericalRadius_nonneg _)
    have h0 : f (planeRotation e₁ e₂ x) = 0 :=
      normingPair_apply_eq_zero_of_perturb h fun s => by
        have := norm_add_smul_planeRotation_le h₁ h₂ h₁₂ h.1.le s
        rwa [h.1] at this
    rw [h0, abs_zero]
  have hle := numericalIndex_le hJ
  rw [hv] at hle
  exact le_antisymm hle (numericalIndex_nonneg _)

/-- The coordinate functionals of `ℓ∞²` have norm one. -/
theorem norm_proj_sup (i : Fin 2) :
    ‖(ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_) ?_
  · rw [one_mul]
    exact norm_le_pi_norm x i
  · have h := (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).le_opNorm (Pi.single i 1)
    simpa [Pi.norm_single] using h

/-- In `ℓ∞²`, a vector with a unit `i`-th coordinate and all coordinates in `[-1, 1]`
is normed by the `i`-th coordinate functional. -/
theorem isNormingPair_sup {u : Fin 2 → ℝ} (i : Fin 2) (hu : ∀ k, |u k| ≤ 1) (hi : u i = 1) :
    IsNormingPair u (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ) := by
  refine ⟨le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_) ?_,
    norm_proj_sup i, hi⟩
  · rw [Real.norm_eq_abs]
    exact hu k
  · have h := norm_le_pi_norm u i
    rwa [hi, norm_one] at h

theorem abs_row_le {a b v x y r : ℝ} (h1 : |a + b| ≤ v) (h2 : |a - b| ≤ v) (hx : |x| ≤ r)
    (hy : |y| ≤ r) : |x * a + y * b| ≤ v * r := by
  have hab : |a| + |b| ≤ v := by
    rcases abs_cases a with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases abs_cases b with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
      rw [ha, hb] <;>
      linarith [le_abs_self (a + b), neg_abs_le (a + b), le_abs_self (a - b), neg_abs_le (a - b)]
  have hr : 0 ≤ r := (abs_nonneg x).trans hx
  calc |x * a + y * b| ≤ |x| * |a| + |y| * |b| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ r * |a| + r * |b| := by gcongr
    _ = r * (|a| + |b|) := by ring
    _ ≤ r * v := by gcongr
    _ = v * r := mul_comm _ _

/-- In `ℓ∞²` every operator has `v(T) = ‖T‖`; here the inequality `‖T‖ ≤ v(T)`. -/
theorem norm_le_numericalRadius_sup (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    ‖T‖ ≤ numericalRadius T := by
  set v := numericalRadius T
  have hv0 : 0 ≤ v := numericalRadius_nonneg T
  -- the entries of `T`, by columns
  have hcol : ∀ (u : Fin 2 → ℝ) (i : Fin 2),
      T u i = u 0 * T ![1, 0] i + u 1 * T ![0, 1] i := by
    intro u i
    have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
      ext k
      fin_cases k <;> simp
    conv_lhs => rw [hu, map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hpair : ∀ (i : Fin 2) (u : Fin 2 → ℝ), (∀ k, |u k| ≤ 1) → u i = 1 → |T u i| ≤ v :=
    fun i u hu hi => le_numericalRadius T (isNormingPair_sup i hu hi)
  -- the four norming pairs `(e_i ± e_j, e_i*)`
  have h00 := hpair 0 ![1, 1] (by intro k; fin_cases k <;> simp) (by simp)
  have h01 := hpair 0 ![1, -1] (by intro k; fin_cases k <;> simp) (by simp)
  have h10 := hpair 1 ![1, 1] (by intro k; fin_cases k <;> simp) (by simp)
  have h11 := hpair 1 ![-1, 1] (by intro k; fin_cases k <;> simp) (by simp)
  rw [hcol] at h00 h01 h10 h11
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  have e00 : (1 : ℝ) * T ![1, 0] 0 + 1 * T ![0, 1] 0 = T ![1, 0] 0 + T ![0, 1] 0 := by ring
  have e01 : (1 : ℝ) * T ![1, 0] 0 + -1 * T ![0, 1] 0 = T ![1, 0] 0 - T ![0, 1] 0 := by ring
  have e10 : (1 : ℝ) * T ![1, 0] 1 + 1 * T ![0, 1] 1 = T ![1, 0] 1 + T ![0, 1] 1 := by ring
  have e11 : (-1 : ℝ) * T ![1, 0] 1 + 1 * T ![0, 1] 1 = -(T ![1, 0] 1 - T ![0, 1] 1) := by ring
  rw [e00] at h00
  rw [e01] at h01
  rw [e10] at h10
  rw [e11, abs_neg] at h11
  have hrow : ∀ (x : Fin 2 → ℝ) (i : Fin 2), |T x i| ≤ v * ‖x‖ := by
    intro x i
    have hx0 : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 0
    have hx1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 1
    rw [hcol]
    fin_cases i
    · exact abs_row_le h00 h01 hx0 hx1
    · exact abs_row_le h10 h11 hx0 hx1
  refine ContinuousLinearMap.opNorm_le_bound _ hv0 fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact hrow x i

/-- `n(ℓ∞²) = 1`. -/
theorem numericalIndex_sup_plane : numericalIndex (Fin 2 → ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · have h := numericalIndex_le (T := ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
      ContinuousLinearMap.norm_id
    exact h.trans ((numericalRadius_le_norm _).trans_eq ContinuousLinearMap.norm_id)
  · unfold numericalIndex
    refine le_csInf ⟨_, ContinuousLinearMap.id ℝ _, ContinuousLinearMap.norm_id, rfl⟩ ?_
    rintro _ ⟨T, hT, rfl⟩
    rw [← hT]
    exact norm_le_numericalRadius_sup T

/-- `Plane 0` is the Euclidean plane. -/
def planeZeroIso : Plane 0 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { (toVec 0).trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm with
    norm_map' := fun x => by
      rw [norm_plane 0 x, sub_zero, abs_one, one_mul, abs_zero, zero_mul,
        max_eq_left (norm_nonneg _)]
      rfl }

/-- `Plane 1` is `ℓ∞²`. -/
def planeOneIso : Plane 1 ≃ₗᵢ[ℝ] (Fin 2 → ℝ) :=
  { toVec 1 with
    norm_map' := fun x => by
      rw [norm_plane 1 x, sub_self, abs_zero, zero_mul, abs_one, one_mul,
        max_eq_right (norm_nonneg _)] }

theorem numericalIndex_plane_zero : numericalIndex (Plane 0) = 0 := by
  rw [numericalIndex_congr planeZeroIso]
  refine numericalIndex_hilbert_eq_zero ?_
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact le_rfl

theorem numericalIndex_plane_one : numericalIndex (Plane 1) = 1 := by
  rw [numericalIndex_congr planeOneIso, numericalIndex_sup_plane]

/-! ### The intermediate value theorem -/

theorem exists_plane_numericalIndex_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, numericalIndex (Plane s) = t := by
  have h : Set.Icc (numericalIndex (Plane 0)) (numericalIndex (Plane 1)) ⊆
      (fun s : ℝ => numericalIndex (Plane s)) '' Set.Icc 0 1 :=
    intermediate_value_Icc zero_le_one continuousOn_numericalIndex_plane
  rw [numericalIndex_plane_zero, numericalIndex_plane_one] at h
  exact h ⟨ht0, ht1⟩

end TwoDim

open TwoDim

/-- Duncan, McGregor, Pryce and White 1970, Theorem 3.6: every `t ∈ [0, 1]` is the
numerical index of a two-dimensional real normed space. -/
theorem twoDimNumericalIndex_of_mem_Icc (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W),
      Module.finrank ℝ W = 2 ∧ numericalIndex W = t := by
  obtain ⟨s, -, hs⟩ := exists_plane_numericalIndex_eq ht0 ht1
  exact ⟨Plane s, inferInstance, inferInstance, finrank_plane s, hs⟩

/-- The cited hypothesis `TwoDimNumericalIndexValues` of cor:range, proved. -/
theorem twoDimNumericalIndexValues : TwoDimNumericalIndexValues := fun t ht htc =>
  twoDimNumericalIndex_of_mem_Icc t ht.le
    (htc.trans (Real.sqrt_le_one.mpr (by norm_num)))

end SecondNumericalIndexOfRealHilbertSupAndS
