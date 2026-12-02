# FA01 object, revision 2 (2026-12-01)

Source document for the Lean fidelity audit of Spec v2, which adds the Draft 1 results on the sums H ⊕ W. Part 1 is the original object statement, byte-identical to theorem.md. Parts 2 to 4 are excerpts of the Draft 1 LaTeX source of the paper (papers/second-numerical-index-of-real-hilbert-sup-and-s/draft1/src, commit dd0f49b), copied verbatim.

## Part 1: the original object statement (theorem.md)

# The second numerical index of H ⊕∞ H and H ⊕₁ H

## Definitions

All spaces are real. For a real Banach space X, L(X) is the algebra of bounded linear operators on X and

- Π(X) = {(x, x*) ∈ S_X × S_{X*} : x*(x) = 1},
- v(T) = sup{ |x*(Tx)| : (x, x*) ∈ Π(X) } (numerical radius),
- Z(X) = { T ∈ L(X) : v(T) = 0 } (Lie algebra),
- ‖T + Z(X)‖ = inf{ ‖T − K‖ : K ∈ Z(X) },
- n′(X) = inf{ v(T) : T ∈ L(X), ‖T + Z(X)‖ = 1 } = max{ k ≥ 0 : k‖T + Z(X)‖ ≤ v(T) for all T ∈ L(X) }.

These are the definitions of Kim, Lee, Martín and Merí, *On a second numerical index for Banach spaces*, arXiv:1604.06198, pp. 1–2 (Π(X) and v on p. 1; Z(X), the quotient norm and n′ on p. 2). For a real Hilbert space H, H ⊕∞ H is H × H with ‖(x₁, x₂)‖ = max(‖x₁‖, ‖x₂‖), and H ⊕₁ H is H × H with ‖(x₁, x₂)‖ = ‖x₁‖ + ‖x₂‖.

## Theorem

Let H be a real Hilbert space with dim H ≥ 2 (any cardinality of dimension). Then

n′(H ⊕∞ H) = n′(H ⊕₁ H) = √(243/343) = 9√21/49 ≈ 0.8416975766.

Scope. With H = ℝ², (ℂ ⊕∞ ℂ)_ℝ = H ⊕∞ H and (ℂ ⊕₁ ℂ)_ℝ = H ⊕₁ H, so the theorem settles the ⊕∞ and ⊕₁ instances printed in KLMM16 Problem 10.7 and makes Example 5.8 (1/2 ≤ n′ ≤ √3/2 for both sums) exact. Problem 10.7 also asks about every other absolute sum; those cases are not addressed here.

Write c = √(243/343), so c⁻¹ = √(343/243).

## 1. Block formulas

Write an operator T on H × H as a block matrix (T_{ij}), i, j ∈ {1, 2}, with (Tx)_i = T_{i1}x₁ + T_{i2}x₂. For bounded A, B on H define

- V(A, B) = sup_{‖u‖=1} ( |⟨Au, u⟩| + ‖B*u‖ ),
- N(A, B) = sup_{‖u‖=1} ( ‖A*u‖ + ‖B*u‖ ),
- Q(A, B) = inf{ N(A − K, B) : K ∈ L(H), K* = −K }.

**Lemma 1 (sup sum).** On X = H ⊕∞ H, with row i having diagonal block A_i = T_{ii} and cross block B_i = T_{ii′} (i′ the other index):

(a) v(T) = max_i V(A_i, B_i);
(b) ‖T‖ = max_i N(A_i, B_i);
(c) Z(X) = { diag(K₁, K₂) : K_i* = −K_i };
(d) ‖T + Z(X)‖ = max_i Q(A_i, B_i).

*Proof.* X* = H ⊕₁ H isometrically. If (x, x*) ∈ Π(X) with x = (x₁, x₂), x* = (y₁, y₂), then max‖x_i‖ = 1, ‖y₁‖ + ‖y₂‖ = 1 and ⟨y₁, x₁⟩ + ⟨y₂, x₂⟩ = 1, which forces y_i = λ_i x_i with λ_i ≥ 0, λ₁ + λ₂ = 1, and λ_i = 0 unless ‖x_i‖ = 1. Hence x*(Tx) = Σ_i λ_i ⟨x_i, A_i x_i + B_i x_{i′}⟩, a convex combination of row evaluations with ‖x_i‖ = 1 and ‖x_{i′}‖ ≤ 1, and |⟨u, Au + Bw⟩| ≤ |⟨Au, u⟩| + ‖B*u‖ for unit u and ‖w‖ ≤ 1. Conversely λ_i = 1, x_i = u, x_{i′} = ±B_i*u/‖B_i*u‖ (any unit vector if B_i*u = 0) gives |⟨A_iu, u⟩| + ‖B_i*u‖. This is (a). For (b), ‖(Tx)_i‖ = sup_{‖u‖=1} ⟨u, A_ix_i + B_ix_{i′}⟩; for each fixed output direction u, the supremum over ‖x₁‖, ‖x₂‖ ≤ 1 is ‖A_i*u‖ + ‖B_i*u‖, since the two input balls are maximized independently, and then the supremum is taken over u. For (c), V(A, B) = 0 forces ⟨Au, u⟩ = 0 and B*u = 0 for every unit u, i.e. A skew and B = 0; conversely such operators have v = 0 by (a). For (d), K = diag(K₁, K₂) changes only the diagonal blocks, row i by K_i alone, so by (b) the infimum of max_i N(A_i − K_i, B_i) over (K₁, K₂) is max_i of the separate infima. ∎

**Lemma 2 (sum).** On Y = H ⊕₁ H, with column j having diagonal block A_j = T_{jj} and cross block C_j = T_{j′j}:

(a) v(T) = max_j V(A_j*, C_j*);
(b) ‖T‖ = max_j N(A_j*, C_j*);
(c) Z(Y) = { diag(K₁, K₂) : K_j* = −K_j };
(d) ‖T + Z(Y)‖ = max_j Q(A_j*, C_j*).

*Proof.* Y* = H ⊕∞ H. If (x, x*) ∈ Π(Y), write x_j = μ_j u_j with μ_j ≥ 0, μ₁ + μ₂ = 1, ‖u_j‖ = 1; then max‖y_i‖ = 1 and Σ μ_j⟨y_j, u_j⟩ = 1 force y_j = u_j whenever μ_j > 0. So x*(Tx) = Σ_j μ_j ( ⟨A_ju_j, u_j⟩ + ⟨y_{j′}, C_ju_j⟩ ) with ‖y_{j′}‖ ≤ 1, a convex combination of column evaluations, each at most |⟨A_ju, u⟩| + ‖C_ju‖ = |⟨A_j*u, u⟩| + ‖(C_j*)*u‖. Conversely μ_j = 1, x_{j′} = 0, y_j = u, y_{j′} = ±C_ju/‖C_ju‖ (y_{j′} = 0 if C_ju = 0; the active block y_j already has norm one) attains it. This is (a). For (b), the sum-norm operator norm is the maximum over j of sup_{‖u‖=1} ‖T(u e_j)‖ = ‖A_ju‖ + ‖C_ju‖ = ‖(A_j*)*u‖ + ‖(C_j*)*u‖. (c) is as in Lemma 1. For (d), K = diag(K₁, K₂) changes column j's diagonal block by K_j alone, and A_j − K_j has adjoint A_j* + K_j, with K_j ranging over all skew operators. ∎

**Corollary 3.** For X ∈ {H ⊕∞ H, H ⊕₁ H},

n′(X) = inf{ V(A, B) / Q(A, B) : A, B ∈ L(H), Q(A, B) > 0 }.

*Proof.* For the sup sum, Lemma 1 gives v(T) ≥ k ‖T + Z(X)‖ for all T iff V(A, B) ≥ k Q(A, B) for every pair (A, B): the "if" direction because max_i V_i ≥ k max_i Q_i, and the "only if" direction by the operator with first row (A, B) and second row zero. For the sum, Lemma 2 gives the same with (A_j*, C_j*), and (A, B) ↦ (A*, B*) is a bijection of L(H)², so the same set of pairs occurs. ∎

In particular the two indices are equal; no duality theorem for reflexive spaces is used.

Only the symmetric part of A matters: V(A, B) depends on A through S = (A + A*)/2, and Q(A, B) = Q(S, B) since A − S is skew. Also Q(S, B) ≤ N(S, B) = sup_u (‖Su‖ + ‖B*u‖).

## 2. Lower bound: n′ ≥ c

By Corollary 3 it suffices to prove, for every symmetric S and every B on H,

N(S, B) ≤ c⁻¹ V(S, B). (★)

**Plane reduction.** Fix a unit u. Choose a two-dimensional subspace E containing u and Su (dim H ≥ 2). Choose a unit y with ⟨By, u⟩ = ‖B*u‖ (any unit y if B*u = 0), and set b = proj_E(By). Let S_E = proj_E S|_E. Then ‖S_Eu‖ = ‖Su‖ and ⟨b, u⟩ = ‖B*u‖. For each unit v ∈ E, P(v) := ⟨S_Ev, v⟩ + ⟨b, v⟩ = ⟨Sv, v⟩ + ⟨By, v⟩, so |P(v)| ≤ |⟨Sv, v⟩| + ‖B*v‖ ≤ V(S, B). Hence (★) follows from the planar inequality

F(S, b) := max_{u ∈ ℝ², ‖u‖=1} ( ‖Su‖ + |⟨b, u⟩| ) ≤ c⁻¹ ‖P‖∞, P(θ) = ⟨Sv_θ, v_θ⟩ + ⟨b, v_θ⟩, v_θ = (cos θ, sin θ), (★★)

for every symmetric 2×2 real S and every b ∈ ℝ².

**Reduction to extreme points.** (S, b) ↦ P is a linear bijection from the five-dimensional space of pairs onto the real trigonometric polynomials of degree at most 2 (constant and first and second harmonics). F is a convex, positively homogeneous continuous function of the coefficients, so it suffices to prove F ≤ c⁻¹ on the extreme points of the compact convex set {‖P‖∞ ≤ 1}.

**Contacts of an extreme point.** The constants ±1 give F = 1. Let P be a nonconstant extreme point. A contact is a point where |P| = 1; its multiplicity is the order of the zero of 1 − P or 1 + P there, which is positive and even. For each sign, z²(1 ∓ P(z)) with z = e^{iθ} is a nonzero polynomial of degree at most 4, so each sign has total multiplicity at most 4, and the contact set is finite. If the total multiplicity were at most 4, there would be a nonzero real trigonometric polynomial Q of degree at most 2 vanishing at every contact to at least its order (at most 4 homogeneous linear conditions on 5 coefficients); |Q|/(1 − |P|) is bounded near each contact and on the complementary closed arcs, so P ± εQ lie in the ball for small ε > 0, contradicting extremality. The same argument excludes no contacts. So the total multiplicity is at least 6, one sign has multiplicity 4 and the other sign is attained.

**Shape.** Replacing P by −P (which preserves F, via (S, b) ↦ (−S, −b)), let 1 − P have total multiplicity 4: two double zeros or one quadruple zero. Rotate (preserving F) so that the zeros are symmetric about θ = 0, and reflect if needed, so that they are the zeros of t − c with t = cos θ and 0 ≤ c ≤ 1. z²(1 − P) and z²(t − c)² are polynomials of degree at most 4 with the same four roots counted with multiplicity, so 1 − P = k(t − c)², k > 0. Since −1 is attained and max_{t ∈ [−1,1]} (t − c)² = (1 + c)², k = 2/(1 + c)².

**Scalar bound.** Put r = (1 − c)/(1 + c) ∈ [0, 1]. Expanding P = 1 − k(cos θ − c)² as a quadratic form plus a linear form on the unit circle, S = diag(−r², A) and b = (1 − r², 0), where A = (1 + 2r − r²)/2, and A − r² = (1 − r)(1 + 3r)/2 ≥ 0. For u = (t, s) on the unit circle, ‖Su‖ + |⟨b, u⟩| = √(A² − (A² − r⁴)t²) + (1 − r²)|t|. If r = 1 then F = 1. If r < 1, then A² − r⁴ > 0 and Cauchy–Schwarz gives

(‖Su‖ + |⟨b, u⟩|)² ≤ A²(1 + (1 − r²)²/(A² − r⁴)) = G(r) = (5 − r)(r² − 2r − 1)² / (4(3r + 1)),

and the polynomial identity

343/243 − G(r) = (3r − 1)²(27r³ − 225r² + 441r + 157) / (972(3r + 1))

holds. The cubic is positive on [0, 1] because 441r − 225r² ≥ 216r ≥ 0 there. So F² ≤ 343/243 = c⁻², proving (★★), (★), and n′ ≥ c.

## 3. Upper bound: n′ ≤ c

Fix an orthonormal pair e₁, e₂ in H, let E = span{e₁, e₂}, and define S and B to be zero on E^⊥ and, on E in this basis, S = diag(7, −1), B = diag(0, 8).

**Radius.** For unit u, write u = Πu + (1 − Π)u with ‖Πu‖ = ρ ≤ 1 (Π the projection onto E). Then |⟨Su, u⟩| + ‖B*u‖ = ρ²|⟨Sw, w⟩| + ρ‖Bw‖ for a unit w ∈ E, so the supremum is attained in E (if ρ = 0 both terms vanish and any unit w ∈ E serves). With w = (√(1 − t²), t), |⟨Sw, w⟩| + ‖Bw‖ = |7 − 8t²| + 8|t|, whose maximum over [0, 1] is 9 (at t = 1/2 and t = 1). So V(S, B) = 9.

**Quotient norm.** For any skew K on H, and unit u ∈ E, ‖(S − K)*u‖ = ‖(S + K)u‖ ≥ ‖Π(S + K)u‖ = ‖(S + K_E)u‖ with K_E = ΠK|_E skew on E. So Q(S, B) ≥ min_s N_E(S + sJ, B), where J is the rotation by π/2 in E and N_E takes the supremum over unit u ∈ E. The function s ↦ N_E(S + sJ, B) is convex (a supremum of convex functions) and even (conjugation by diag(1, −1) fixes S and B and sends J to −J), so its minimum is at s = 0. At s = 0, ‖Su‖ + ‖Bu‖ = √(49 − 48t²) + 8t for u = (√(1 − t²), t), t ∈ [0, 1], with maximum 7√(7/3) at t² = 7/12. Since Q(S, B) ≤ N(S, B) = 7√(7/3), Q(S, B) = 7√(7/3).

So V/Q = 9 / (7√(7/3)) and (V/Q)² = 81·3/(49·7) = 243/343. By Corollary 3, n′ ≤ c for both sums. ∎

## Part 2: the statements section of the Draft 1 source, body-1.tex lines 1-125

```latex
\begin{document}
\maketitle

% =============================================================================
\section{Introduction and Main Results}\label{sec:intro}
% =============================================================================

The numerical radius of an operator measures its size only against norming
functionals. On a real Hilbert space every skew-adjoint operator has
numerical radius zero, so the classical numerical index of the space is
zero and says nothing more. Kim, Lee, Mart\'in and
Mer\'i~\cite{klmm2016} removed this obstruction by measuring an operator
modulo the operators of numerical radius zero. Their second numerical index
$\np(X)$ is the largest constant $k$ with
$v(T) \ge k\,\qn{T}$ for every bounded operator $T$ on $X$, where $v$ is the
numerical radius and $Z(X)$ is the set of operators with $v = 0$. It equals
$1$ for every Hilbert space~\cite[Theorem~3.3]{klmm2016}, and it can drop
below $1$ once a Hilbert space is joined to another space.

For a real Hilbert space $H$ of dimension at least two and a nonzero real
Banach space $W$, Kim, Lee, Mart\'in and Mer\'i proved
$\np(H\sinf W) \le \sqrt{3}/2$ and $\np(H\sone W) \le \sqrt{3}/2$
\cite[Example~5.6]{klmm2016}, and, for $W = H$, the bracket
$1/2 \le \np \le \sqrt{3}/2$ for both sums
\cite[Example~5.8]{klmm2016}. Their Problem~10.7 asks for $\np$ of
$(\C\oplus_a\C)_{\R}$ for every absolute sum and prints this bracket for
$\oplus_a = \sinf$ and $\oplus_a = \sone$. We compute these second numerical
indices exactly. Throughout,
\[
c = \val{cClosed} = \sqrt{\val{cSq}} = \val{cDecimal}\ldots,
\]
with the decimal truncated (rounded down). Numbers of results in
\cite{klmm2016} are those of its arXiv version; the authors' revision of
2017 renumbers them, and we give both numberings in
Section~\ref{sec:prior}.

\emph{Standing hypotheses.} In Theorems~\ref{thm:sup-upper}
to~\ref{thm:sum-hilb}, $H$ is a real Hilbert space that contains two
orthonormal vectors (its dimension may be infinite), and $W$ is a real
Banach space with $W \ne \{0\}$.

\begin{highlightbox}
\begin{theorem}[Upper bound, sup sum]\label{thm:sup-upper}
$\np(H\sinf W) \le c$.
\end{theorem}
\begin{theorem}[Upper bound, sum]\label{thm:sum-upper}
$\np(H\sone W) \le c$.
\end{theorem}
\begin{theorem}[Exact value when $n(W) > 0$, sup sum]\label{thm:sup-pos}
If $n(W) > 0$, then $\np(H\sinf W) = \min\{c, n(W)\}$.
\end{theorem}
\begin{theorem}[Exact value when $n(W) > 0$, sum]\label{thm:sum-pos}
If $n(W) > 0$, then $\np(H\sone W) = \min\{c, n(W)\}$.
\end{theorem}
\begin{theorem}[Hilbert $W$, sup sum]\label{thm:sup-hilb}
If $W$ is a real Hilbert space of any positive dimension, then
$\np(H\sinf W) = c$.
\end{theorem}
\begin{theorem}[Hilbert $W$, sum]\label{thm:sum-hilb}
If $W$ is a real Hilbert space of any positive dimension, then
$\np(H\sone W) = c$.
\end{theorem}
\end{highlightbox}

Theorems~\ref{thm:sup-upper} and~\ref{thm:sum-upper} sharpen the bound
$\sqrt{3}/2$ of \cite[Example~5.6]{klmm2016} under exactly its hypotheses;
note $c^2 = \val{cSq} < \val{klmmBoundSq}$. One matrix and one cross weight
give an operator attaining $c$ in both sums: it has numerical radius $\val{witnessRadius}$ and distance
$\val{quotientNorm}$ to $Z(X)$ (Lemma~\ref{lem:witness}). The lower bounds
reduce, row by row, to a planar inequality for real trigonometric
polynomials of degree at most two (Lemma~\ref{lem:planar}), and that
inequality to one exact scalar identity (Lemma~\ref{lem:scalar}).

Taking $W = H$ gives the original question, and $H = \R^2$ gives the two
printed instances of Problem~10.7.

\begin{corollary}[Two copies, sup sum]\label{cor:fa01-sup}
For every real Hilbert space $H$ of dimension at least two,
$\np(H\sinf H) = c$.
\end{corollary}

\begin{corollary}[Two copies, sum]\label{cor:fa01-sum}
For every real Hilbert space $H$ of dimension at least two,
$\np(H\sone H) = c$.
\end{corollary}

\begin{corollary}[The instances of Problem~10.7]\label{cor:plane-pair}
$\np\big((\C\sinf\C)_{\R}\big) = \np\big((\C\sone\C)_{\R}\big) = c$.
\end{corollary}

Identifying $\C$ as a real Hilbert space with $\ell_2^2$ gives
$\np(\ell_2^2\sinf\ell_2^2) = \np(\ell_2^2\sone\ell_2^2) = c$.
So the bracket of \cite[Example~5.8]{klmm2016} is exact at $c$, and the two
printed instances of \cite[Problem~10.7]{klmm2016} have been computed; the
problem asks for every absolute sum, and the other sums are not treated
here. Taking $W = \R$ in Theorems~\ref{thm:sup-pos} and~\ref{thm:sum-pos},
where $n(\R) = 1$, gives a three-dimensional pair.

\begin{corollary}[Plane and line]\label{cor:plane-line}
$\np(\ell_2^2\sinf\R) = \np(\ell_2^2\sone\R) = c$.
\end{corollary}

These two spaces are the limit spaces in the proof of
\cite[Proposition~8.9]{klmm2016} on three-dimensional spaces with numerical
index zero, where the bound $\sqrt{3}/2$ of Example~5.6 is transferred to
nearby spaces by the continuity result \cite[Proposition~5.5]{klmm2016}.
The next two corollaries extend examples of \cite{klmm2016} from the
interval $[0, 1/2]$ to $[0, c]$, using the same spaces.

\begin{corollary}[Values on spaces with $n = 0$]\label{cor:range}
For every $t \in [0, c]$ there is a real Banach space $X$ with $n(X) = 0$
and $\np(X) = t$. For $0 < t \le c$ the space can be taken
four-dimensional, and for $t = c$ three-dimensional. For $t = 0$ every such
space is infinite-dimensional.
\end{corollary}

\begin{corollary}[A space and its dual]\label{cor:dual}
For all $s, t$ with $c \ge s \ge t > 0$ there is a real Banach space $X$
with $n(X) = n(X^*) = 0$, $\np(X) = s$ and $\np(X^*) = t$.
\end{corollary}

Corollary~\ref{cor:range} is a contribution to
\cite[Problem~10.1]{klmm2016} (9.1 in the 2017 revision), which
asks for the set of values of $\np$ on spaces with numerical index zero:
that set contains $[0, c]\cup\{1\}$. Whether it meets $(c, 1)$ stays open.
```

## Part 3: the definitions section of the Draft 1 source, body-1.tex lines 206-252

```latex
\section{Definitions and Setup}\label{sec:setup}
% =============================================================================

All spaces are real. For a Banach space $X$, $S_X$ is its unit sphere,
$X^*$ its dual and $\Lop(X)$ the algebra of bounded operators on $X$. We
use the definitions of~\cite[pp.~1--2]{klmm2016}:
\begin{align*}
\Pi(X) &= \{(x, x^*) \in S_X\times S_{X^*} : x^*(x) = 1\},\\
v(T) &= \sup\{|x^*(Tx)| : (x, x^*)\in\Pi(X)\},\\
Z(X) &= \{T\in\Lop(X) : v(T) = 0\},\\
\qn{T} &= \inf\{\nrm{T - K} : K \in Z(X)\},\\
n(X) &= \inf\{v(T) : T \in \Lop(X),\ \nrm{T} = 1\},\\
\np(X) &= \inf\{v(T) : T\in\Lop(X),\ \qn{T} = 1\}.
\end{align*}
For $X \ne \{0\}$ the last infimum equals
$\inf\{v(T)/\qn{T} : T \notin Z(X)\}$, and $\np(X)$ is the largest $k \ge 0$
with $v(T) \ge k\qn{T}$ for every $T$. The set $Z(X)$ is a closed subspace
and never all of $\Lop(X)$, since the identity has $v = 1$. Since
$\qn{T}\le\nrm{T}$, we have $n(X) \le \np(X)$. If $n(X) > 0$, then
$\nrm{R} \le v(R)/n(X)$ gives $Z(X) = \{0\}$ and $\np(X) = n(X)$.

For Banach spaces $Y$ and $W$, $Y\sinf W$ is $Y\times W$ with
$\nrm{(y, w)} = \max\{\nrm{y}, \nrm{w}\}$, and $Y\sone W$ is $Y\times W$
with $\nrm{(y, w)} = \nrm{y} + \nrm{w}$. Their duals are
$Y^*\sone W^*$ and $Y^*\sinf W^*$ under the pairing
$(y^*, w^*)(y, w) = y^*(y) + w^*(w)$. An operator $T$ on $Y\times W$ is a
block matrix
\[
T(y, w) = (T_{11}y + T_{12}w,\ T_{21}y + T_{22}w),
\]
with $T_{11}\in\Lop(Y)$, $T_{12}\in\Lop(W, Y)$, $T_{21}\in\Lop(Y, W)$ and
$T_{22}\in\Lop(W)$. We write $\operatorname{diag}(S, R)$ for the operator
with $T_{11} = S$, $T_{22} = R$ and zero cross blocks.

For a real Hilbert space $H$, $\Pi(H) = \{(u, \ip{u}{\cdot}) : u \in S_H\}$,
so $v(A) = \sup_{u\in S_H}|\ip{Au}{u}|$. An operator $K$ has
$\ip{Ku}{u} = 0$ for all $u$ exactly when $K^* = -K$, by polarization, so
$Z(H)$ is the space of skew-adjoint operators. Every $A \in \Lop(H)$ splits
as $A = S + K_0$ with $S = (A + A^*)/2$ symmetric and $K_0 = (A - A^*)/2$
skew, and $\ip{Au}{u} = \ip{Su}{u}$. On a Euclidean plane with orthonormal
basis $e_1, e_2$, $J$ is the rotation $Je_1 = e_2$, $Je_2 = -e_1$; the skew
operators of the plane are the multiples $sJ$.
```

## Part 4: the proofs of the corollaries in the Draft 1 source, body-2.tex lines 456-491, which show the cited results

```latex
\begin{proof}[Proof of Corollary~\ref{cor:plane-line}]
Theorems~\ref{thm:sup-pos} and~\ref{thm:sum-pos} with $H = \ell_2^2$ and
$W = \R$, where $n(\R) = 1$, give $\min\{c, 1\} = c$.
\end{proof}

\begin{proof}[Proof of Corollary~\ref{cor:range}]
Let $0 < t\le c$. By \cite[Proposition~2.1]{klmm2016}, quoting
\cite[Theorem~3.6]{dmpw1970}, there is a two-dimensional real space $W_t$
with $n(W_t) = t$. The four-dimensional space $X = \ell_2^2\sinf W_t$ has
$n(X) = 0$ by Lemma~\ref{lem:index-zero} and
$\np(X) = \min\{c, t\} = t$ by Theorem~\ref{thm:sup-pos}. For $t = c$,
Corollary~\ref{cor:plane-line} gives a three-dimensional example. For
$t = 0$, \cite[Example~3.2]{klmm2016} gives an infinite-dimensional $X$ with
$\np(X) = 0$, built from the space of \cite[Example~3(b)]{martinpaya2000};
then $n(X)\le\np(X) = 0$. Every finite-dimensional $X$ has $\np(X) > 0$
\cite[Proposition~3.1]{klmm2016}, because $v$ is a norm on the
finite-dimensional space $\Lop(X)/Z(X)$.
\end{proof}

\begin{proof}[Proof of Corollary~\ref{cor:dual}]
By \cite[Example~2.6]{klmm2016} there is a Banach space $W$ with
$n(W) = s$ and $n(W^*) = t$. One construction, from
\cite[Proposition~4.2]{martin2008} and
\cite[Proposition~1]{martinpaya2000}, is
$W = X(E_t)\sinf E_s$, where $E_s, E_t$ are two-dimensional with
$n(E_s) = s$, $n(E_t) = t$, and $X(E_t)$ is the space of
\cite{martin2008} with $n(X(E_t)) = 1$ and $n(X(E_t)^*) = n(E_t)$; then
$n(W) = \min\{1, s\} = s$ and, since $W^* = X(E_t)^*\sone E_s^*$ and
$n(E_s^*) = n(E_s)$ in finite dimension, $n(W^*) = \min\{t, s\} = t$. Put
$X = \ell_2^2\sinf W$, so $X^* = \ell_2^2\sone W^*$. Both $W$ and $W^*$ are
nonzero with positive numerical index, so Theorems~\ref{thm:sup-pos}
and~\ref{thm:sum-pos} give $\np(X) = \min\{c, s\} = s$ and
$\np(X^*) = \min\{c, t\} = t$, and Lemma~\ref{lem:index-zero} gives
$n(X) = n(X^*) = 0$.
\end{proof}
```


## Part 5: Supporting Lemmas 14–22 from Draft 2 (`hughes-second-numerical-index-of-real-hilbert-sup-and-s-draft2-ams.tex`)

Macros used in the verbatim Draft 2 LaTeX excerpts below (`numbers.gen.tex` and manuscript preamble):
- `\sinf` = `\oplus_\infty`, `\sone` = `\oplus_1`, `\Lop(X)` = bounded linear operators on `X`, `\nrm{x}` = `\|x\|`, `\ip{a}{b}` = `\langle a, b\rangle`, `\qn{T}` = `\|T + Z(X)\|`, `\np(X)` = `n'(X)`, `S_X` = unit sphere of `X`, `S^1` = unit circle of `\mathbb{R}^2`, `c = \sqrt{243/343}` (`c^{-2} = 343/243`, `c^{-1} = \sqrt{343/243}`).
- `\val{rStar}` = `1/3`, `\val{witnessRadius}` = `9`, `\val{quotientNorm}` = `\frac{7\sqrt{21}}{3}`, `\val{cSq}` = `243/343`, `\val{cInvSq}` = `343/243`.
- Block notation (from Part 3): for `T \in \Lop(Y \times W)`, `T(y, w) = (T_{11} y + T_{12} w, T_{21} y + T_{22} w)`, `\operatorname{diag}(S, R)(y, w) = (Sy, Rw)`, `[T_{11}\ T_{12}] : X \to Y` is `(y, w) \mapsto T_{11} y + T_{12} w`, `[T_{21}\ T_{22}] : X \to W` is `(y, w) \mapsto T_{21} y + T_{22} w`, and `T_{12}^* y^* = y^* \circ T_{12}`, `T_{21}^* w^* = w^* \circ T_{21}`.

```latex
% Lemma 14 (lines 493-508)
\begin{lemma}[Rows of a sup sum]\label{lem:rows}
Let $X = Y\sinf W$ for nonzero Banach spaces $Y, W$ and let $T\in\Lop(X)$. Put
\begin{align*}
R_Y &= \sup_{(y, y^*)\in\Pi(Y)} \big(|y^*(T_{11}y)| + \nrm{T_{12}^*y^*}\big),\\
R_W &= \sup_{(w, w^*)\in\Pi(W)} \big(|w^*(T_{22}w)| + \nrm{T_{21}^*w^*}\big).
\end{align*}
Then $v(T) = \max\{R_Y, R_W\}$ and
$\nrm{T} = \max\{\nrm{[T_{11}\ T_{12}]}, \nrm{[T_{21}\ T_{22}]}\}$, where
$[T_{11}\ T_{12}] : X\to Y$ and $[T_{21}\ T_{22}] : X \to W$ are the rows of
$T$. If $Z(X) = \{\operatorname{diag}(S, R) : S\in Z(Y), R\in Z(W)\}$, then
$\qn{T} = \max\{N_Y, N_W\}$ with
\[
N_Y = \inf_{S\in Z(Y)}\nrm{[T_{11} - S\ \ T_{12}]},\quad
N_W = \inf_{R\in Z(W)}\nrm{[T_{21}\ \ T_{22} - R]}.
\]
\end{lemma}

% Lemma 15 (lines 537-552)
\begin{lemma}[Columns of a sum]\label{lem:cols}
Let $X = Y\sone W$ for nonzero Banach spaces $Y, W$ and let $T\in\Lop(X)$. Put
\begin{align*}
C_Y &= \sup_{(y, y^*)\in\Pi(Y)}\big(|y^*(T_{11}y)| + \nrm{T_{21}y}\big),\\
C_W &= \sup_{(w, w^*)\in\Pi(W)}\big(|w^*(T_{22}w)| + \nrm{T_{12}w}\big).
\end{align*}
Then $v(T) = \max\{C_Y, C_W\}$ and $\nrm{T}$ is the larger of the column
norms $\sup_{y\in S_Y}(\nrm{T_{11}y} + \nrm{T_{21}y})$ and
$\sup_{w\in S_W}(\nrm{T_{12}w} + \nrm{T_{22}w})$. If
$Z(X) = \{\operatorname{diag}(S, R) : S\in Z(Y), R\in Z(W)\}$, then
$\qn{T} = \max\{M_Y, M_W\}$ with
\begin{align*}
M_Y &= \inf_{S\in Z(Y)}\sup_{y\in S_Y}\big(\nrm{(T_{11} - S)y} + \nrm{T_{21}y}\big),\\
M_W &= \inf_{R\in Z(W)}\sup_{w\in S_W}\big(\nrm{T_{12}w} + \nrm{(T_{22} - R)w}\big).
\end{align*}
\end{lemma}

% Lemma 16 (lines 577-582)
\begin{lemma}[The Lie algebra of a sum]\label{lem:lie}
For nonzero Banach spaces $Y, W$ and $X = Y\sinf W$ or $X = Y\sone W$,
\[
Z(X) = \{\operatorname{diag}(S, R) : S\in Z(Y),\ R\in Z(W)\}.
\]
\end{lemma}

% Lemma 17 (lines 602-606)
\begin{lemma}[Numerical index zero]\label{lem:index-zero}
If $H$ is a real Hilbert space containing two orthonormal vectors and $W$
is a real Banach space, then $X = H\sinf W$ and $X = H\sone W$ satisfy
$n(X) = n(X^*) = 0$.
\end{lemma}

% Lemma 18 setup and statement (lines 620-632)
For $0\le r\le 1$ put
\[
G(r) = \frac{(5 - r)(r^2 - 2r - 1)^2}{4(3r + 1)}.
\]

\begin{lemma}[Scalar inequality]\label{lem:scalar}
For $0\le r\le 1$,
\[
\frac{343}{243} - G(r) = \frac{(3r - 1)^2(27r^3 - 225r^2 + 441r + 157)}{972(3r + 1)},
\]
and the cubic factor is positive on $[0, 1]$. Hence $G(r)\le c^{-2}$, with
equality only at $r = \val{rStar}$.
\end{lemma}

% Lemma 19 (lines 643-649)
\begin{lemma}[Planar inequality]\label{lem:planar}
For every symmetric real $2\times 2$ matrix $S$ and every $b\in\R^2$,
\[
\max_{u\in S^1}\big(\nrm{Su} + |\ip{b}{u}|\big)
\le c^{-1}\max_{v\in S^1}\big|\ip{Sv}{v} + \ip{b}{v}\big|.
\]
\end{lemma}

% Lemma 20 (lines 730-739)
\begin{lemma}[Hilbert row]\label{lem:hilbert-row}
Let $H$ be a real Hilbert space of dimension at least two, $A\in\Lop(H)$
and $S = (A + A^*)/2$. Let $\Phi\subset H^*$ be nonempty, symmetric
($\varphi\in\Phi$ implies $-\varphi\in\Phi$) and bounded, and put
$q(u) = \sup_{\varphi\in\Phi}\varphi(u)$. Then
\[
\sup_{u\in S_H}\big(\nrm{Su} + q(u)\big)\le c^{-1}
\sup_{u\in S_H}\big(|\ip{Au}{u}| + q(u)\big).
\]
\end{lemma}

% Lemma 21 (lines 780-787)
\begin{lemma}[Folding]\label{lem:fold}
Let $Y$ and $W$ be Banach spaces with $n(W) > 0$ and $T\in\Lop(Y\times W)$.
\begin{enumerate}
\item In $Y\sinf W$, $R_W\ge n(W)\nrm{[T_{21}\ T_{22}]}$.
\item In $Y\sone W$, $C_W\ge n(W)\sup_{w\in S_W}(\nrm{T_{12}w} +
\nrm{T_{22}w})$.
\end{enumerate}
\end{lemma}

% Lemma 22 setup and statement (lines 816-833)
Fix orthonormal $e_1, e_2\in H$, a unit vector $w_1\in W$ and
$w_1^*\in S_{W^*}$ with $w_1^*(w_1) = 1$. Let
$Ay = 7\ip{y}{e_1}e_1 - \ip{y}{e_2}e_2$ and define
\begin{align*}
T(y, w) &= \big(Ay + 8w_1^*(w)e_2,\ 0\big) &&\text{on } H\sinf W,\\
T'(y, w) &= \big(Ay,\ 8\ip{y}{e_2}w_1\big) &&\text{on } H\sone W.
\end{align*}
The cross block is rank one, as for the operators of
\cite[Example~5.6]{klmm2016}. Here $T_{12}^*u = 8\ip{u}{e_2}w_1^*$ and
$T'_{21}u = 8\ip{u}{e_2}w_1$, so in both sums the $H$-part has cross term
$8|u_2|$, with $u_i = \ip{u}{e_i}$, and the $W$-row (or $W$-column) is zero.

\begin{lemma}[Witness]\label{lem:witness}
In $X = H\sinf W$ and in $X = H\sone W$,
$v(T) = v(T') = \val{witnessRadius}$ and
$\qn{T} = \qn{T'} = \val{quotientNorm} = 7\sqrt{\tfrac{7}{3}}$. Hence
$\np(X)\le c$.
\end{lemma}
```
