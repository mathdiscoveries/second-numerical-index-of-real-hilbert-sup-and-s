# Lean-facing claims: FA01, second numerical index of H ⊕∞ H and H ⊕₁ H

Target `SecondNumericalIndexOfRealHilbertSupAndS`; frozen statements in
`SecondNumericalIndexOfRealHilbertSupAndS/Spec.lean` (sha256
`baf6760ac90b38deb00fff0dd08305359abc4ef9276387bc93f0f9e893fd707f`), which is the
first Spec with a section dated 2026-11-30 that adds C4 and C5.

Scope: this settles the plus_inf and plus_1 instances printed in KLMM16
Problem 10.7 and makes Example 5.8 exact. It does not address the other
absolute sums named in Problem 10.7.

## Sources

The informal statements below are quoted verbatim from the pod's written
object, `object/theorem.md` (sha256
`1566342ed549bc03ffc8228c5a4a34323c1573b3334279eec04f27078273c46b` at
commit `f8a128d`; see the ledger note below). The paper ledger
`paper/claims.md` holds only an empty table header, and the paper source
`paper/hughes-second-numerical-index-of-real-hilbert-sup-and-s.tex` is still
the unfilled template, with no definitions or theorem section. So
`object/theorem.md` is the only written source of claims today. When the
paper ledger is filled, each of its rows must map to an id here or be added
to the uncovered list.

The definitions the Spec formalizes are those of `object/theorem.md`,
"Definitions": Π(X), v(T), Z(X), ‖T + Z(X)‖ and n′(X), after Kim, Lee,
Martín and Merí, arXiv:1604.06198, pp. 1–2.

## Claims with a Spec theorem

| claim_id | is_main | informal_statement (verbatim) | Spec theorem |
|---|---|---|---|
| C1 | true | "Let H be a real Hilbert space with dim H ≥ 2 (any cardinality of dimension). Then n′(H ⊕∞ H) = n′(H ⊕₁ H) = √(243/343) = 9√21/49 ≈ 0.8416975766." (the H ⊕∞ H equality) | `SecondNumericalIndexOfRealHilbertSupAndS.secondNumericalIndex_sup_pair` |
| C2 | true | "Let H be a real Hilbert space with dim H ≥ 2 (any cardinality of dimension). Then n′(H ⊕∞ H) = n′(H ⊕₁ H) = √(243/343) = 9√21/49 ≈ 0.8416975766." (the H ⊕₁ H equality) | `SecondNumericalIndexOfRealHilbertSupAndS.secondNumericalIndex_sum_pair` |
| C3 | false | "Scope. With H = ℝ², (ℂ ⊕∞ ℂ)_ℝ = H ⊕∞ H and (ℂ ⊕₁ ℂ)_ℝ = H ⊕₁ H, so the theorem settles the ⊕∞ and ⊕₁ instances printed in KLMM16 Problem 10.7 and makes Example 5.8 (1/2 ≤ n′ ≤ √3/2 for both sums) exact." (the H = ℝ² instance of C1 and C2) | `SecondNumericalIndexOfRealHilbertSupAndS.secondNumericalIndex_plane_pair` |
| C4 | false | "= 9√21/49" (the closed form of the constant, in the sentence of C1 and C2) | `SecondNumericalIndexOfRealHilbertSupAndS.index_constant_closed_form` |
| C5 | false | "the theorem settles the ⊕∞ and ⊕₁ instances printed in KLMM16 Problem 10.7" (the two complex sums ℂ ⊕∞ ℂ and ℂ ⊕₁ ℂ, as real spaces) | `SecondNumericalIndexOfRealHilbertSupAndS.secondNumericalIndex_complex_pair` |

In the source a paragraph break falls between "Then" and the displayed
equality; the C1 and C2 quotes replace it with one space. The parenthetical
after each quote is this file's gloss, not source text. The written theorem is one sentence; C1 and C2 are its two equalities,
`n′(H ⊕∞ H) = √(243/343)` and `n′(H ⊕₁ H) = √(243/343)`. Their equality
with each other ("In particular the two indices are equal") follows from
C1 and C2 and needs no separate Spec theorem.

### How the Spec reads each claim

These record what the frozen Spec states, so the fidelity audit can grade it.
They are not fidelity grades.

- **C1.** `∀ H` with `[NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]` and `2 ≤ Module.rank ℝ H` (cardinal rank, so infinite
  dimension is included), `secondNumericalIndex (H × H) = Real.sqrt (243 / 343)`.
  Mathlib's `H × H` carries the max norm, which is ⊕∞.
- **C2.** The same hypotheses, `secondNumericalIndex (WithLp 1 (H × H)) =
  Real.sqrt (243 / 343)`. `WithLp 1 (H × H)` carries `‖x₁‖ + ‖x₂‖`, which is ⊕₁.
- **C3.** With `E := EuclideanSpace ℝ (Fin 2)` standing for ℝ², both
  `secondNumericalIndex (E × E)` and `secondNumericalIndex (WithLp 1 (E × E))`
  equal `Real.sqrt (243 / 343)`. The identification of ℝ² with ℂ is item U3.
- **C4.** `Real.sqrt (243 / 343) = 9 * Real.sqrt 21 / 49`. The decimal value
  is item U1.
- **C5.** `secondNumericalIndex (ℂ × ℂ)` and `secondNumericalIndex (WithLp 1
  (ℂ × ℂ))` both equal `Real.sqrt (243 / 343)`, where ℂ is a real normed
  space with its modulus and the definitions range over real-linear operators.
  No isometry between ℂ and ℝ² is stated; that is item U3.
- **Definitions.** `IsNormingPair x f` is `‖x‖ = 1 ∧ ‖f‖ = 1 ∧ f x = 1` with
  `f : X →L[ℝ] ℝ` (Π(X)); `numericalRadius T` is the real `sSup` of
  `|f (T x)|` over norming pairs (v); `quotientNorm T` is the real `sInf` of
  `‖T - K‖` over `K` with `numericalRadius K = 0` (‖T + Z(X)‖);
  `secondNumericalIndex X` is the real `sInf` of `numericalRadius T` over `T`
  with `quotientNorm T = 1` (the first form of n′).

## Written claims with no Spec theorem (uncovered)

None of these has a Spec theorem. No mapping is claimed for any of them.

| id | written claim (verbatim or quoted fragment) | kind |
|---|---|---|
| U1 | "≈ 0.8416975766" (decimal value of √(243/343), in the theorem sentence; the closed form is C4) | numerical approximation of the headline value |
| U2 | "n′(X) = inf{ v(T) : T ∈ L(X), ‖T + Z(X)‖ = 1 } = max{ k ≥ 0 : k‖T + Z(X)‖ ≤ v(T) for all T ∈ L(X) }" (agreement of the two forms; the Spec defines only the inf form) | definitional identity |
| U3 | "With H = ℝ², (ℂ ⊕∞ ℂ)_ℝ = H ⊕∞ H and (ℂ ⊕₁ ℂ)_ℝ = H ⊕₁ H" (the identification itself; the values for the complex sums are C5) | isometric identification |
| U4 | "makes Example 5.8 (1/2 ≤ n′ ≤ √3/2 for both sums) exact" (the cited bounds bracket the value) | scope statement about a cited result |
| L1 | "Lemma 1 (sup sum)", parts (a)–(d): v(T) = max_i V(A_i, B_i); ‖T‖ = max_i N(A_i, B_i); Z(X) = { diag(K₁, K₂) : K_i* = −K_i }; ‖T + Z(X)‖ = max_i Q(A_i, B_i) | proof-internal lemma |
| L2 | "Lemma 2 (sum)", parts (a)–(d): v(T) = max_j V(A_j*, C_j*); ‖T‖ = max_j N(A_j*, C_j*); Z(Y) = { diag(K₁, K₂) : K_j* = −K_j }; ‖T + Z(Y)‖ = max_j Q(A_j*, C_j*) | proof-internal lemma |
| L3 | "Corollary 3. For X ∈ {H ⊕∞ H, H ⊕₁ H}, n′(X) = inf{ V(A, B) / Q(A, B) : A, B ∈ L(H), Q(A, B) > 0 }." | proof-internal corollary |
| L4 | "N(S, B) ≤ c⁻¹ V(S, B). (★)" for every symmetric S and every B, with the plane reduction to (★★) | proof-internal inequality |
| L5 | "F(S, b) := max_{u ∈ ℝ², ‖u‖=1} ( ‖Su‖ + \|⟨b, u⟩\| ) ≤ c⁻¹ ‖P‖∞ … (★★)" with the extreme-point, contact and shape reductions | proof-internal planar inequality |
| L6 | "343/243 − G(r) = (3r − 1)²(27r³ − 225r² + 441r + 157) / (972(3r + 1))" and positivity of the cubic on [0, 1] | proof-internal scalar bound |
| L7 | Upper-bound witness S = diag(7, −1), B = diag(0, 8) on E: "V(S, B) = 9" and "Q(S, B) = 7√(7/3)", so "(V/Q)² = 81·3/(49·7) = 243/343" | proof-internal witness |

U1 to U4 are statements of the written theorem's sentence or scope paragraph
that the five Spec theorems do not state. L1 to L7 are the proof's own
lemmas; they become Lean coverage only through the proof modules, not
through the Spec.

## Ledger note

`object/theorem.md` sha256 above is the file at lab main when this list was
written; any later edit to it must be re-read against this list.
