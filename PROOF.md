# Lower bounds for syntactic read-once parity branching programs and related restricted circuits, conditional on [HC]: proofs

Status of this text. The English text of this note was checked once, adversarially, by a model of the same family as the model that wrote it. The underlying arguments were checked earlier, in their original form, by same-family and cross-family model checks, as recorded in STATEMENTS.md. No human has reviewed any of it.

Everything here is a consequence of statements in

  [HC] OpenAI, "Circuit lower bounds for Hamiltonian cycle and the permanent" (public release of 2026-11-24),

combined with elementary lemmas that are proved in full below (they are standard or minor variants of standard arguments; attributions are given where we know them). We assume that [HC] is correct and use its statements as premises, cited by number. The results are corollaries and lateral extensions of [HC]; we do not present them as new theorems in their own right. Which statements of [HC] each result depends on is stated at each result, and collected in Section 1 and in STATEMENTS.md.

Conventions. log is the natural logarithm, log_2 the binary one. [n] = {1, …, n}. All constants called c, c′, C, C_0, … are positive; "absolute" means independent of every parameter. Statements of [HC] are restated in our notation (not verbatim) with the number under which they appear in [HC]; a reader should compare with the original.

## 0. Models and definitions

### 0.1 Boolean functions, multilinear representation, tensors, cuts

Let f : {0,1}^n → {0,1} and let F be a field. The multilinear representation of f over F is the unique polynomial p_f ∈ F[x_1, …, x_n] of degree at most 1 in each variable with p_f(a) = f(a) for all a ∈ {0,1}^n. (Uniqueness: the 2^n multilinear monomials are a basis of the space of functions {0,1}^n → F.) Its coefficients are given by Möbius inversion,

  coefficient of x^S = Σ_{T ⊆ S} (−1)^{|S∖T|} f(1_T),   (0.1)

where 1_T is the indicator vector of T. Over a field of characteristic 2 the signs disappear, and p_f is the image of the algebraic normal form of f under F_2 → F.

The truth table of f over F is the tensor T_f ∈ (F^2)^{⊗n} with entries T_f(a) = f(a). A cut is a partition [n] = A ⊔ B with A, B nonempty. The rank of a tensor T ∈ (F^2)^{⊗n} on the cut (A, B) is the rank of the 2^{|A|} × 2^{|B|} matrix obtained by flattening; equivalently, the least r such that T = Σ_{i ≤ r} g_i(x_A) h_i(x_B). The rank of a 0/1 matrix does not change under field extension, and for a 0/1 matrix the rank over F_2 equals the rank over every field of characteristic 2.

A cut is balanced if |A| ≥ n/3 and |B| ≥ n/3.

Definition 0.1 (sums over varying cuts). For a family Ξ of cuts of [n] and integers L, R ≥ 1, let Σ_F(Ξ; L, R) be the set of tensors over F of the form T_1 + … + T_L, where each T_λ has rank at most R on some cut (A_λ, B_λ) ∈ Ξ (the cut may depend on λ). For a field F of characteristic p we write cl Σ_F(Ξ; L, R) for the Zariski closure of Σ_{F̄}(Ξ; L, R) inside (F̄^2)^{⊗n}, where F̄ is an algebraic closure of F. We say that a 0/1 tensor "is not in Σ(Ξ; L, R), even after closure, over any field of characteristic 2" if it lies in cl Σ_F(Ξ; L, R) for no field F of characteristic 2. Since Σ_F ⊆ Σ_{F̄} ⊆ cl Σ_F, this excludes in particular every exact decomposition over F.

### 0.2 Parity branching programs

Definition 0.2 (parity branching program). A parity branching program G on variables x_1, …, x_n is a finite directed acyclic multigraph with two distinguished vertices s (source) and t (sink), in which every edge carries a label from {0, 1, x_1, …, x_n, ¬x_1, …, ¬x_n}. An input a ∈ {0,1}^n is consistent with an s → t path if every label on the path evaluates to 1 at a. The program computes the function f_G(a) = (number of s → t paths consistent with a) mod 2. Its edge size S is the number of edges and its vertex size V the number of vertices. Edges labeled x_i or ¬x_i are called labeled (or literal) edges and are said to read x_i.

Definition 0.3 (syntactic read-once; this is Definition 1.1 of Volk, arXiv:2607.05944). G is a syntactic read-once parity branching program (syntactic ⊕BP1) if on every directed s → t path of G, including the paths that are consistent with no input, every variable is read at most once (x_i and ¬x_i both count as reading x_i). Size is the number of edges.

The word "syntactic" refers to the quantification over all paths. The weaker "semantic" condition (only paths consistent with some input) defines a different model for which none of the results below is claimed, and for which the proofs fail; see Section 14.

Definition 0.4 (syntactic (1,+k)). Let k ≥ 0. G is a syntactic (1,+k) parity branching program if on every directed s → t path of G, including inconsistent ones, at most k variables are read two or more times (in either polarity; a reread variable may be read any number of times). k = 0 is Definition 0.3. Size is measured by the number V of vertices. (The name (1,+k) is borrowed from the classical model for deterministic programs. We did not compare definitions with that literature; in particular the classical restriction may be imposed on computation paths only, whereas ours is imposed on all paths and is therefore the more restrictive one.)

Remark 0.5 (edges versus vertices). If two parallel edges u → v carry the same label, deleting both changes neither f_G (the paths through them cancel in pairs) nor any of the syntactic conditions (the set of paths shrinks). Hence one may assume S ≤ (2n + 2) V(V − 1)/2 < (2n + 2) V². Conversely V ≤ S + 1 after discarding vertices not on any s → t path.

### 0.3 Arithmetic circuits, syntactic multilinearity, ABPs, {⊕,∧}-circuits

Definition 0.6 (arithmetic circuit). An arithmetic circuit over a field F is a directed acyclic graph whose sources are inputs (a variable x_i or a constant of F; inputs are free) and whose other nodes are gates of fan-in 2 labeled +, − or ×, with one node designated as output. Its size s is the number of gates. It computes a formal polynomial in F[x_1, …, x_n] at each node. This is the counting used by [HC, Section 1].

Definition 0.7 (syntactically multilinear circuit). For a node u let X_u ⊆ [n] be the set of variables from which u is reachable (X_u = {i} for the input x_i, ∅ for a constant, X_a ∪ X_b for a gate with children a, b). The circuit is syntactically multilinear if X_a ∩ X_b = ∅ at every multiplication gate u = a × b. Such a circuit computes a multilinear polynomial at every node. Consequently its output agrees with a Boolean function f on {0,1}^n if and only if its output is the multilinear representation p_f.

Definition 0.8 (syntactically multilinear ABP over F_2; Definition 2.1 of Volk, loc. cit., restated). A directed acyclic multigraph with source s, sink t, edge labels in {0, 1, x_i, 1 + x_i}, such that on every s → t path every variable occurs in at most one label. It computes the polynomial Σ_{paths} Π_{edges} labels ∈ F_2[x]. Size is the number of edges. Replacing 1 + x_i by ¬x_i gives a bijection with syntactic ⊕BP1's that preserves the number of edges; the ABP computes p_f if and only if the corresponding program computes f (Lemma ALG in Section 6).

Definition 0.9 ({⊕,∧}-circuits, parse trees). A {⊕,∧}-circuit Φ is a directed acyclic graph whose inputs are literals x_i, 1 + x_i and constants 0, 1 (free), and whose gates have fan-in 2, with ordered children, and are labeled ⊕ (addition in F_2) or ∧ (multiplication in F_2). Size s is the number of gates. A parse tree Θ of the output is a finite rooted tree whose nodes are labeled by nodes of Φ, obtained as follows: the root is labeled by the output; a tree node labeled by a ⊕ gate has exactly one child, labeled by one of the two children of the gate (which one is part of Θ); a tree node labeled by a ∧ gate has two children, labeled by the two children of the gate; a tree node labeled by an input is a leaf. Let m(Θ) be the product of the labels of the leaves of Θ, as a function on {0,1}^n. By distributivity the function computed by Φ is f_Φ = Σ_Θ m(Θ) over F_2, the sum over all parse trees of the output, and the same identity holds for formal polynomials. The number of literal leaves of Θ is denoted #Θ (constant leaves are not counted). For a tree node u, Θ_u denotes the subtree below u (including u).

Definition 0.10 (three syntactic conditions on a {⊕,∧}-circuit).
- (R_k) "at most k rereads per parse tree": in every parse tree of the output, at most k variables occur at two or more literal leaves (in either polarity).
- (C_k) "at most k shared variables at every tree cut": for every parse tree Θ of the output and every node u of Θ, at most k variables occur both at a literal leaf of Θ_u and at a literal leaf of Θ outside Θ_u.
- syntactic degree at most Λ: every parse tree of the output has at most Λ literal leaves. Equivalently fdeg(output) ≤ Λ, where fdeg is defined on the part of Φ reachable from the output by fdeg(literal) = 1, fdeg(constant) = 0, fdeg(a ⊕ b) = max(fdeg a, fdeg b), fdeg(a ∧ b) = fdeg a + fdeg b.

(R_k) implies (C_k): a variable occurring inside and outside Θ_u occurs at least twice in Θ. (R_0) says that every parse tree reads every variable at most once; for circuits all of whose gates are reachable from the output this is the same as syntactic multilinearity over F_2 with literal inputs (a "⊕ and decomposable ∧" circuit, decomposable in the syntactic sense).

Warning. The syntactic degree is not the degree of the output polynomial after cancellation. All statements below that carry a degree hypothesis use the syntactic degree of Definition 0.10; with the degree of the output polynomial instead, the statements are not proved and the proof breaks (Remark 13.6).

### 0.4 Ports and degree-component border size (from [HC])

Ports. [HC, Section 2.2, last paragraph] defines: a class of metric spaces admits ports if there are regular multigraphs of one fixed positive degree and unbounded orders that satisfy a uniform Poincaré inequality for squared distances in all spaces of the class (symmetric nonnegative integral arc counts with the given row sum are allowed, including diagonal entries). In the notation of [HC, Section 6]: for a placement of the vertices of a regular multigraph G in a space, let V be the mean squared distance of two independent uniform vertices and E_G the mean squared distance along a uniform directed arc; the class has ports if for some family of graphs of fixed degree and unbounded order there is a common constant C with V ≤ C · E_G for every placement in every space of the class. X_χ denotes the class of Hadamard spaces admitting spectral prices over a field of characteristic χ; "the characteristic χ has ports" means that X_χ admits ports, and [HC] states that this is exactly port admission by χ in the sense of its reference [44, Definition 11.1].

We write ports(2) for the proposition "characteristic 2 has ports" and ¬ports(2) for its negation. ports(2) is a single mathematical proposition not depending on any parameter; whether it is true is not known to us and is not decided in [HC] or here.

Degree-component border size. [HC, Section 1]: for a form f of degree D over F, L^{[D]}_F(f) is the least s such that f lies in the Zariski closure, over F, of the set of degree-D homogeneous components of outputs of circuits (Definition 0.6) with at most s gates. Intermediate polynomials and the other homogeneous components of the output are arbitrary. We only ever use the trivial direction: if some circuit over F with at most s gates has an output whose degree-D component equals f exactly, then L^{[D]}_F(f) ≤ s (a set is contained in its closure, whichever way the closure is read over a finite field).

### 0.5 The functions

HC_N. The Hamiltonian cycle polynomial HC_N = Σ_π Π_{i=1}^{N} X_{i,π(i)}, the sum over the permutations π of [N] consisting of a single N-cycle [HC, Section 1]. For N ≥ 2 such π has no fixed point, so HC_N involves only the N(N − 1) off-diagonal variables X_{i,j}, i ≠ j.

ExactHC_N. Input: the N(N − 1) bits x_{i,j} (i ≠ j), read as the edge set of a directed graph on [N]. ExactHC_N(x) = 1 if and only if the edge set {(i, j) : x_{i,j} = 1} is exactly the edge set of one directed Hamiltonian cycle (that is, equals {(i, π(i))} for an N-cycle π).

E_N (N even). Put r = ⌈log_2(N/2)⌉. There are N slots; slot j carries an occupancy bit v_j ∈ {0,1} and an index k_j ∈ {0, …, 2^r − 1} written with r bits k_{j,0}, …, k_{j,r−1} (k_j = Σ_u k_{j,u} 2^u). Input length N(1 + r). E_N(v, k) = 1 if and only if
 (E1) exactly N/2 slots are occupied (v_j = 1),
 (E2) the map j ↦ k_j restricted to the occupied slots is a bijection onto {0, …, N/2 − 1}, and
 (E3) k_j = 0 for every unoccupied slot.
In particular E_N = 0 whenever some k_j ≥ N/2.

g_N (N even, N ≥ 4). Put ρ = 20⌈log_2 N⌉ and r as above. Slot j carries ρ occupancy bits v_j^{(1)}, …, v_j^{(ρ)} and r index bits. Input length n(N) = N(ρ + r) = Θ(N log N).
  g_N(v^{(1)}, …, v^{(ρ)}, k) = E_N(v^{(1)} ⊕ … ⊕ v^{(ρ)}, k)  (the XOR taken slotwise).

H_n. For n < 165, H_n ≡ 0. For n ≥ 165 write the input as (b, z) with b ∈ {0,1}, z ∈ {0,1}^ℓ, ℓ = n − 1. Let
  N = N(ℓ) = max{N : N(N − 1) ≤ ℓ},
  N′ = N′(ℓ) = max{N′ even : n(N′) ≤ ℓ},  n(N′) = N′(20⌈log_2 N′⌉ + ⌈log_2(N′/2)⌉)
(n(4) = 164, so N′ ≥ 4 and N ≥ 13). Then
  H_n(b, z) = ExactHC_N(first N(N − 1) bits of z) if b = 1,
  H_n(b, z) = g_{N′}(first n(N′) bits of z) if b = 0.
The remaining bits of z are ignored. The definition does not mention ports.

H_n bundles two different functions by a selector bit. The two halves play different roles in the proofs: the lower bound is obtained from the half b = 1 if ports(2) holds and from the half b = 0 if it fails. No lower bound for ExactHC_N is derived under ¬ports(2) beyond Remark 9.5, and none for g_N under ports(2).

Lemma 0.11. The family (H_n) is computable in polynomial time (indeed in logarithmic space).

Proof. N and N′ are computable from n by search over integers at most n. ExactHC_N: check that every vertex has out-degree 1 and in-degree 1 in the input graph, then follow the unique out-edges from vertex 1 for N steps and check that vertex 1 is reached again for the first time after exactly N steps. g_{N′}: compute the N′ slotwise XORs; check (E1) by counting; check (E3) slot by slot; check (E2) by verifying, for each e ∈ {0, …, N′/2 − 1}, that exactly one occupied slot has index e (given (E1) this is equivalent to the bijection). Each step uses counters of O(log n) bits. ∎

Remark 0.12 (circuit size; not used in the theorems). E_N and g_N have Boolean circuits of size O(n log² n) in their input length n: after the XORs, sort the N keys (occupied slots by index, unoccupied last) with a sorting network of O(N log² N) comparators on O(log N)-bit keys and compare with the target sequence. So the functions for which exponential-type bounds are derived on the ¬ports(2) side are easy for general circuits.

## 1. Premises from [HC]

All statements in this section are statements of [HC], restated. We use them as premises. We did not verify their proofs, with the exception recorded in 1.3.

### 1.1 Premise P1 (the ports side)

P1 = [HC, Theorem 12.2], the part about HC_N. If the characteristic χ admits ports, there is ε = ε(χ) > 0 such that, over every field F of characteristic χ and for all sufficiently large N,
  L^{[N]}_F(HC_N) > 2^{N^ε}.
The case χ = 2 is included (the restriction χ ≠ 2 in that theorem concerns only the permanent). We use P1 over F = F_2 only. Extending the statements below that rest on P1 from F_2 to every field of characteristic 2 with a common threshold would need the threshold "for all sufficiently large N" in [HC, Theorem 12.2] to be uniform over the fields of that characteristic, which its wording does not state.

The proof of Theorem 12.2 occupies Part II of [HC]. It was not read by any of our checkers. It is used as a premise.

For Remark 9.5 only we also quote [HC, Theorem 1.1]: there is an absolute c > 0 such that for every characteristic χ there is N_0(χ) with L^{[N]}_F(HC_N) ≥ exp(c (log N)²/(log log N)²) over every field F of characteristic χ and all N ≥ N_0(χ). This statement has no hypothesis on ports.

### 1.2 Premises P2 (the no-ports side)

Throughout, K is an uncountable algebraically closed field, and prices are in natural logarithms as in [HC, Part I].

(H1) Prices [HC, Sections 2.1–2.2, Lemma 2.1]. A spectral space assigns to every nonzero tensor T over K with its legs placed at sites x = (x_i) a price H(T; x) ≥ 0, monotone under local linear maps at the sites (restriction), with a metric d on sites such that: a tensor that is a restriction of the two-site diagonal of size R between sites a and b has price at most d(a, b) log R, and a nonzero tensor supported at one site has price 0. Moreover (Lemma 2.1, (2.2)) H(Σ_{j ≤ L} T_j) ≤ max_j H(T_j) + δ(A) log L for tensors of the same format with sites in A, where δ(A) is the diagonal rate of A; and at a fixed placement and format the sublevel sets of the price are Zariski closed.

(H2) The class without ports [HC, Section 2.3 and Theorem 6.1]. If χ has no ports, there is a nonempty subclass M of X_χ which still has no ports and is closed under finite ℓ_2 products, positive rescaling, closed convex subspaces and pointed ultralimits. For Y ∈ M, the product Y × ℓ_2 carries spectral prices over an uncountable algebraically closed field K of characteristic χ, and a configuration in Y can be placed at Hilbert coordinate zero. If Y is a metric cone, the prices can be chosen positively homogeneous under the dilations of the cone.

(H3) [HC, Lemma 2.2]. If A consists of n ≥ 2 sites in a ball of radius r of a geodesic space Y, placed in Y × ℓ_2 at Hilbert coordinate zero, then δ(A) ≤ C r √(log n).

(H4) [HC, Theorem 7.1], with M as in (H2). A balanced layout on [n] is a map b : [n] → {0,1} taking each value at least n/4 times. For every list b_1, …, b_L of balanced layouts on [n] (n ≥ 2, m = log_2 n) there are a Hadamard metric cone Y in M, unit points x_1, …, x_n ∈ Y with Cartan barycenter at the tip 0, and points Z_{ℓ,0}, Z_{ℓ,1} ∈ Y for each ℓ ≤ L with
  d(Z_{ℓ,0}, Z_{ℓ,1}) ≤ 1,  ‖Z_{ℓ,v}‖ ≤ C_7 √(m + log_2 L),  Σ_{i=1}^{n} ⟨x_i, Z_{ℓ,b_ℓ(i)}⟩ ≥ c_7 n/√m.
Here ‖z‖ = d(0, z) and ⟨x, z⟩ = (‖x‖² + ‖z‖² − d(x, z)²)/2, which satisfies ⟨x, tz⟩ = t⟨x, z⟩ for t ≥ 0. The constants are absolute.

(H5) Exterior tensors [HC, Section 8]. For a b × N matrix C over K let Ω_1(C) be the tensor on N two-dimensional legs (states "empty", "occupied") whose entry at the occupied set I is det C_I if |I| = b and 0 otherwise; Ω_ℓ(C) is the corresponding form for ℓ copies and Ω_{ℓ,p} its sector with exterior degree p_i at leg i. For sites y = (y_i) and biases θ = (θ_i),
  λ(C; y, θ) = sup_{ℓ ≥ 1} (1/ℓ) max_p { H(Ω_{ℓ,p}; y) + Σ_i θ_i p_i }   [HC, (8.1)].
With A(r, t) = r log(1 + e^{t/r}) one has the star bound λ(C; y, θ) ≤ Σ_i A(‖y_i‖, θ_i). A Vandermonde matrix has columns (1, t_i, …, t_i^{b−1})^T with distinct t_i ∈ K.

(H6) Flags [HC, Section 9.3, Proposition 9.3; Section 9.4, Lemma 9.4]. Finite flags, with ⟨F, G⟩ = E[FG], ‖F‖² = E[F²], d(F, G)² = E[(F − G)²] computed in pair laws, form after identification a CAT(0) space whose completion 𝔽 is Hadamard; positive dilation is a homothety; the pairing is homogeneous and, for fixed Q, ‖Q‖-Lipschitz, and extends to 𝔽. Lemma 9.4 (insertion along a curve) holds over an infinite field K, for arbitrary events H_1, …, H_N and an arbitrary insertion order, and one tuple of Vandermonde nodes can meet finitely many of its tests simultaneously.

(H7) [HC, Section 10.1, (10.1); Section 10.2, (10.2)]. The exterior value is recovered from threshold ranks by the integral formula (10.1). For a site y of a cone with homogeneous prices the site flag F(y) has a logistic law of scale ‖y‖ and mean zero. If y_1, …, y_N have barycenter at the tip, then
  Σ_{i=1}^{N} ⟨Q, F(y_i)⟩ ≤ 0 for every flag Q.   (10.2)

(H8) [HC, Section 10.3]: the proof of [HC, Theorem 8.1]. This is used as an argument, not only as a statement; see 1.3 and Section 2.

(H9) [HC, Lemma 11.1] (weighted prices). Fix a placement x of the legs and real weights t_i(v) for the basis letters v of each leg i; B_x denotes the weighted price [HC, (11.1)], which is the supremum over ℓ ≥ 1 of (1/ℓ) max_a (H([A^{⊗ℓ}]_a; x) + Σ_i a_i) over weight sectors. Then: B_x has Zariski-closed sublevel sets; it is monotone under legwise linear maps preserving weight spaces; for tensors A_1, …, A_L of the same weighted format,
  B_x(Σ_j A_j) ≤ max_j B_x(A_j) + D_x log L,  D_x = δ({x_1, …, x_d});   (11.2)
and if H(A; y) ≤ Q and r_i = d(y_i, x_i) > 0, then
  B_x(A) ≤ Q + Σ_i r_i log Σ_{v ∈ V_i} exp(t_i(v)/r_i),   (11.3)
V_i being any alphabet supporting A on leg i.

(H10) [HC, proof of Theorem 11.2, paragraph "From exterior sectors to ordinary powers"]. The coefficients of Ω_{bℓ}(C) and of the ℓ-th tensor power of U = Ω_b(C) agree up to signs of permutations, and in characteristic two all these signs equal one.

### 1.3 What was and was not checked in [HC]

- Used as statements only, proofs not read by any checker: Theorem 12.2 (and Part II), Theorem 1.1, Theorem 6.1, Lemma 7.2 (on which Theorem 7.1 rests; Sections 7.1–7.3 were read through by one checker but not verified).
- Read line by line by our checkers because our Lemma Q1 modifies it: Section 10.3 (H8), together with the parts of Sections 9.3, 9.4, 10.1, 10.2 it calls. Likewise the paragraph (H10) and the proof of Lemma 11.1 were read for the specialization used in Section 3. "Read" means that no error was found by two same-family checks and one cross-family check; it is not an independent verification of [HC].
- Proposition 9.2 and Lemma 9.1 of [HC] enter (H6)–(H8) and were taken as premises.
- Not from [HC]: the variance inequality and the contraction property of barycenters in Hadamard spaces (standard; [HC, Section 6.1] cites its reference [54] for the latter, which we did not open), and the inequalities of Markov, Bernstein and Hoeffding.

## 2. Lemma Q1 (one slot per site, random biases)

[HC, Theorem 8.1] gives, for d unit sites with barycenter at the tip and q column suppliers per site with equally spaced biases, a Vandermonde matrix whose exterior value is within C_0 M (1 + N/q²) log N of the star bound (N = dq). For q = 1 the error term is of order MN log N, which is useless. Lemma Q1 replaces the equally spaced biases at one site by independent random biases, one per site.

Lemma Q1. Let K be an infinite algebraically closed field (of any characteristic), and Y a complete Hadamard cone with tip 0 carrying positively homogeneous spectral prices over K. Let N be even, y_1, …, y_N ∈ Y unit points whose uniform Cartan barycenter is the tip, and M ≥ 100 log N. Let θ_1, …, θ_N be independent and uniform on [−M, M]. Then with probability at least 3/4 over θ there is an (N/2) × N Vandermonde matrix C over K with
  0 ≤ Σ_{i=1}^{N} A(1, θ_i) − λ(C; y, θ) ≤ C_0 M log² N,
C_0 an absolute constant.

The lemma must not be stated over finite fields: (H6) (Lemma 9.4) needs K infinite, and (H5) is set over an algebraically closed field. No hypothesis on ports is used.

Proof. The left inequality is the star bound (H5). For the right one we follow [HC, Section 10.3] with b = N/2, slots i = 1, …, N, slot i at site y_i with bias θ_i.

The line that is replaced. In [HC, Section 10.3], paragraph "Centering the indicators", the events H_i(s) = {F(y_i) > s − θ_i}, the numbers c_s = 1/2 − s/(2M) and the centered indicators X_i(s) = 1_{H_i(s)} − c_s are defined for |s| ≤ M/2, and the display (10.3) asserts: for a uniformly random slot I and every fixed finite flag Q,
  E_I ⟨Q, X_I(s)⟩ ≤ ϵ ‖Q‖ with ϵ = 1/q + O(N^{−10}).   [HC, (10.3)]
The justification given there (from "To see this" to "since each site occurs q times") first averages the centered indicator over a continuous uniform bias and then discretizes to the q equally spaced biases of one site. We keep its first three sentences (the continuous average min{1, max{0, c_s + f/(2M)}} − c_s, its agreement with f/(2M) on |f| ≤ M/2, and the O(N^{−10}) bound in L²; they are used in Step 2 below) and replace the display (10.3), the remaining three sentences, and the final count "O(M(1 + N/q²) log N)" by:

  (10.3′) For the bias vector θ fixed below, for every Q ∈ 𝔽 and every s in the finite set S_grid = {0} ∪ {±M 2^{−j} : 1 ≤ j ≤ ⌈log_2 N⌉}:  E_I ⟨Q, X_I(s)⟩ ≤ ϵ ‖Q‖ with ϵ² ≤ C_3 (log N)/N.

Every other line of [HC, Section 10.3] is used unchanged, with q-dependence entering only through ϵ. We first prove (10.3′), then go through the remaining lines to confirm that none of them uses the structure of the biases beyond |θ_i| ≤ M.

Step 1 (a deterministic bound by a barycenter). Fix θ ∈ [−M, M]^N and s with |s| ≤ M/2. Each X_i(s) is a finite flag with two values −c_s and 1 − c_s, c_s ∈ [1/4, 3/4], so ‖X_i(s)‖ ≤ 1. Let b = b_s(θ) ∈ 𝔽 be the uniform Cartan barycenter of X_1(s), …, X_N(s) in the Hadamard space 𝔽 (H6). The variance inequality at the barycenter reads, for every z ∈ 𝔽,
  (1/N) Σ_i d(z, X_i)² ≥ d(z, b)² + (1/N) Σ_i d(b, X_i)².   (2.1)
By homogeneity of the pairing, d(aQ, V)² = a²‖Q‖² + ‖V‖² − 2a⟨Q, V⟩ for a > 0. Put z = aQ in (2.1), cancel a²‖Q‖², divide by 2a and let a → ∞:
  (1/N) Σ_i ⟨Q, X_i(s)⟩ ≤ ⟨Q, b⟩ ≤ ‖Q‖ ‖b‖.   (2.2)
(The last step is ⟨Q, b⟩ = (‖Q‖² + ‖b‖² − d(Q, b)²)/2 with d(Q, b) ≥ |‖Q‖ − ‖b‖|.) So (10.3′) holds at this s with ϵ = ‖b_s(θ)‖. Putting z = 0 (the zero flag) in (2.1) gives
  ‖b‖² ≤ (1/N) Σ_i ⟨b, X_i(s)⟩,   (2.3)
and in particular ‖b‖ ≤ 1.

Step 2 (the barycenter is small on average). Now let θ be random as in the statement. In a Hadamard space the barycenters b, b′ of two N-tuples (x_j), (x′_j) satisfy d(b, b′) ≤ (1/N) Σ_j d(x_j, x′_j) (a standard contraction property; [HC, Section 6.1] uses it in the same form). Let b^{(i)} be the barycenter after replacing θ_i by an independent copy θ′_i. Only X_i changes, by at most 2, so d(b, b^{(i)}) ≤ 2/N, and by the Lipschitz property of the pairing
  ⟨b, X_i(s)⟩ ≤ ⟨b^{(i)}, X_i(s)⟩ + 2/N.   (2.4)
b^{(i)} is independent of θ_i. For a fixed Q, the computation in the replaced paragraph of [HC] — for one site y and a continuous uniform bias on [−M, M], before the discretization to q values — gives: the average over the bias of the centered indicator, at a value f of the flag F(y), is min{1, max{0, c_s + f/(2M)}} − c_s, which equals f/(2M) for |f| ≤ M/2, and by the unit logistic tails and M ≥ 100 log N the discrepancy has L² norm O(N^{−10}). Hence, by Cauchy–Schwarz in the pair law of Q and F(y_i),
  E_{θ_i} ⟨Q, X_i(s)⟩ = ⟨Q, F(y_i)⟩/(2M) + δ_i(Q),  |δ_i(Q)| ≤ C_1 N^{−10} ‖Q‖.   (2.5)
Both sides are Lipschitz in Q, so (2.5) extends from finite flags to Q ∈ 𝔽. Apply it with Q = b^{(i)} (conditioning on the other biases), then replace b^{(i)} by b at the cost ‖F(y_i)‖ · 2/N = O(1/N) per term, and sum over i using (10.2) for Q = b:
  Σ_i E⟨b^{(i)}, X_i(s)⟩ ≤ (1/(2M)) E Σ_i ⟨b, F(y_i)⟩ + O(1/M) + O(N^{−9}) ≤ O(1/M) + O(N^{−9}).
With (2.3) and (2.4),
  E_θ ‖b_s(θ)‖² ≤ 2/N + O(1/(MN)) + O(N^{−10}) ≤ C_2/N.   (2.6)
(Measurability: θ_i ↦ X_i(s) is continuous into 𝔽, because two thresholds of the same site flag differ on an event of probability at most |θ_i − θ′_i|/4, and the barycenter is a Lipschitz function of the points.)

Step 3 (all grid thresholds at once). All points of S_grid satisfy |s| ≤ M/2 and |S_grid| = 2⌈log_2 N⌉ + 1. By (2.6) and Markov's inequality, with probability at least 3/4 over θ,
  max_{s ∈ S_grid} ‖b_s(θ)‖² ≤ 4 C_2 |S_grid|/N ≤ C_3 (log N)/N.
Fix such a θ. By (2.2), (10.3′) holds.

Step 4 (the remaining lines of [HC, Section 10.3], with θ fixed).
- The deficit identity Σ_i A(1, θ_i) − λ(C; y, θ) = ∫_0^∞ K_+(s) ds + ∫_{−∞}^0 K_−(s) ds uses [HC, (10.1)] and that the sites are unit; the biases are arbitrary.
- "A second moment for the insertion sum": the exchange argument uses only that each centered indicator has norm at most one, that insertion is 1-Lipschitz, and (10.3) in the form "for all Q, E_I⟨Q, X_I(s)⟩ ≤ ϵ‖Q‖". With (10.3′) it gives max_{j ≤ N} a_j² = O(N + N²ϵ²) = O(N log N) at every s ∈ S_grid.
- "One matrix for all thresholds": Lemma 9.4 is applied to the events H_i(s) in the order π at the thresholds of S_grid; it does not depend on how the events arise. The identity S_N(s) = Z_N(s) + N c_s is the definition of the centering and holds for arbitrary biases; so the errors at s ≠ 0 are bounded by 1 + E_flag(sgn(s) Z_N(s) − N|s|/(2M))_+ , and (x − v)_+ ≤ x²/(4v) gives E_π K_±(s) ≤ 1 + O((1 + Nϵ²) M/|s|) = 1 + O(M log N/|s|).
- Integration: the interval from 0 to the nearest grid point costs at most M; each of the O(log N) dyadic intervals up to |s| = M/2, and the interval M/2 ≤ |s| ≤ 2M, costs O(M (1 + Nϵ²)) = O(M log N) in expectation over π; the tails |s| > 2M cost O(N e^{−M}) and use only |θ_i| ≤ M.
Summing, the expected deficit over π is O(M log² N), and some order π and its matrix C_π attain at most the average. ∎

Remark 2.1. In [HC] the same proof yields O(M (1 + N/q²) log N); Lemma Q1 is the statement obtained from that proof when ϵ² = O(log N/N) is supplied by Steps 1–3 instead of ϵ = 1/q + O(N^{−10}). It relies on the correctness of the unchanged lines of [HC, Section 10.3].

## 3. Proposition B

Slot cuts and bit cuts for E_N. A slot cut is a partition of the N slots into two sets; it is quarter-balanced if each side has at least N/4 slots. It induces a cut of the N(1 + r) input bits of E_N in which all bits of a slot are on the same side. More generally, a bit cut of the input bits of E_N is occupancy-quarter-balanced if each side contains at least N/4 of the occupancy bits v_1, …, v_N (the index bits may be distributed arbitrarily, also within a slot). Let Ξ^slot_N ⊆ Ξ^occ_N denote these two families of cuts.

Proposition B. Assume ¬ports(2). There is an absolute constant c > 0 such that for all sufficiently large even N the truth table of E_N is not in Σ(Ξ^occ_N; L, R), even after closure, over any field of characteristic 2, whenever
  log_2 L ≤ c √N/(log N)^{5/4}  and  log_2 R ≤ c N/(log N)^{3/2}.
In particular the same holds for the smaller family Ξ^slot_N.

Premises: (H1)–(H10), i.e. from [HC]: Sections 2.1–2.3 (price axioms, the classes X_χ, Y × ℓ_2, homogeneous prices on cones) with Lemmas 2.1 and 2.2; Theorem 6.1; Theorem 7.1; Section 8 (definition (8.1), star bound); Section 9.3 with Proposition 9.3; Section 9.4 with Lemma 9.4; (10.1); Section 10.2 with (10.2); the proof in Section 10.3 (through Lemma Q1); Lemma 11.1; and, from the proof of Theorem 11.2, the paragraph "From exterior sectors to ordinary powers" at b = 1, q = 1. In addition two standard facts about Hadamard spaces that are not statements of [HC]: the variance inequality at a barycenter, and that the barycenter of N points moves by at most the mean displacement of the points.

Proof. Let F have characteristic 2, and suppose E_N ∈ cl Σ_F(Ξ^occ_N; L, R) with L, R in the stated range; we derive a contradiction for N large.

Step 0 (reductions). (a) Field. Let K be the uncountable algebraically closed field of characteristic 2 over which (H2) provides the prices, and let Ω be an algebraically closed field containing both F̄ and K. First, E_N lies in the Zariski closure over Ω of Σ_Ω(Ξ^occ_N; L, R): if a polynomial P over Ω vanishes on Σ_Ω, write P = Σ_j κ_j P_j with κ_j ∈ Ω linearly independent over F̄ and P_j over F̄; each P_j vanishes on Σ_{F̄} ⊆ Σ_Ω, hence at E_N, hence so does P.
(b) Fixing the list of cuts. For a list 𝒞 = ((A_1, B_1), …, (A_L, B_L)) of cuts in Ξ^occ_N and a field k let S_𝒞(k) be the set of sums T_1 + … + T_L over k with T_λ of rank at most R on (A_λ, B_λ). There are finitely many lists, Σ_Ω = ⋃_𝒞 S_𝒞(Ω), and closure commutes with finite unions. So E_N ∈ cl S_𝒞(Ω) for one fixed list 𝒞.
(a′) From Ω to K. S_𝒞(k) is the image of k^m under a polynomial map φ_𝒞 with coefficients in F_2 (write T_λ = Σ_{i ≤ R} g_{λ,i} ⊗ h_{λ,i}). If a polynomial P over K vanishes on S_𝒞(K), then P ∘ φ_𝒞 vanishes on K^m, hence is the zero polynomial (K is infinite), hence P vanishes on S_𝒞(Ω) and at E_N. So E_N ∈ cl S_𝒞(K). From here on we work over K and write S_𝒞 = S_𝒞(K). (An argument by "passing to a subsequence" would be wrong here: the closure is a Zariski closure.) All choices below depend only on 𝒞.
(c) Layouts. Each cut (A_λ, B_λ) determines the layout b_λ : [N] → {0,1}, b_λ(j) = 0 iff the occupancy bit v_j lies in A_λ. It is balanced in the sense of (H4). Let b_1, …, b_{L′} (L′ ≤ L) be the distinct layouts.

Step 1 (placement). By ¬ports(2) and (H2) there is a class M ⊆ X_2 as in (H2). Apply (H4) with n = N, m = log_2 N and the list b_1, …, b_{L′}: we get a cone Y ∈ M, unit sites x_1, …, x_N with barycenter at the tip, and Z_{ℓ,0}, Z_{ℓ,1} with d(Z_{ℓ,0}, Z_{ℓ,1}) ≤ 1, ‖Z_{ℓ,v}‖ ≤ Z_max := C_7 √(m + log_2 L) and Σ_i a_{ℓ,i} ≥ c_7 N/√m, where a_{ℓ,i} := ⟨x_i, Z_{ℓ,b_ℓ(i)}⟩. Note |a_{ℓ,i}| ≤ Z_max. Work in Y × ℓ_2 with homogeneous prices over K (H2), everything at Hilbert coordinate zero; this is a complete Hadamard cone, and the x_i remain unit with barycenter at the tip.

Step 2 (biases). Let M_0 = 100 log N and θ_1, …, θ_N independent uniform on [−M_0, M_0]. Put
  f_i(r) = r log(1 + e^{−|θ_i|/r}),  w_i = f_i′(1) = log(1 + e^{−|θ_i|}) + |θ_i|/(1 + e^{|θ_i|}) ∈ (0, log 2].
For 1/2 ≤ r ≤ 2, f_i is increasing and |f_i′(r)|, |f_i″(r)| ≤ C_4 e^{−|θ_i|/4} (elementary; this is the estimate stated after [HC, (11.8)]). We have μ_w := E w_i = (1/M_0) ∫_0^{M_0} (log(1 + e^{−z}) + z/(1 + e^{z})) dz, so c_5/M_0 ≤ μ_w ≤ π²/(6M_0), and E w_i² ≤ C_5/M_0, E e^{−|θ_i|/4} ≤ 4/M_0. We claim that with positive probability all of the following hold:
 (θ1) the conclusion of Lemma Q1 for the sites x_i, with M = M_0;
 (θ2) Σ_i w_i a_{ℓ,i} ≥ (c_5 c_7/2) N/(M_0 √m) for every ℓ ≤ L′;
 (θ3) Σ_i e^{−|θ_i|/4} ≤ 32 N/M_0.
(θ1) fails with probability at most 1/4 and (θ3) with probability at most 1/8 (Markov). For (θ2): E Σ_i w_i a_{ℓ,i} = μ_w Σ_i a_{ℓ,i} ≥ c_5 c_7 N/(M_0 √m). The variables (w_i − μ_w) a_{ℓ,i} are independent, centered, bounded by Z_max, with total variance at most C_5 N Z_max²/M_0. By Bernstein's inequality and a union bound over ℓ ≤ L′ ≤ L, with probability at least 7/8 all deviations are at most C_6 (Z_max √(N (1 + log L)/M_0) + Z_max (1 + log L)). This is at most half of c_5 c_7 N/(M_0 √m) as soon as
  (m + log_2 L)(1 + log L) m² ≤ c_8 N,
which holds for large N when log_2 L ≤ c √N/(log N)^{5/4} (the left side is then O(c² N/√m) + O(m^{7/4} √N)). The failure probabilities add up to at most 1/2. Fix θ with (θ1)–(θ3) and the Vandermonde matrix C with nodes ξ_1, …, ξ_N ∈ K given by (θ1).

Step 3 (the witness is a restriction of E_N). Let U = Ω_1(C): the tensor on N legs K² with entry det C_I at the occupied set I if |I| = N/2 and 0 otherwise. In characteristic 2, det C_I = Σ_σ Π_{j ∈ I} ξ_j^{σ(j)}, the sum over the bijections σ : I → {0, …, N/2 − 1}. Define the linear map Λ from the truth-table space of E_N to (K²)^{⊗N} that contracts each index-bit leg (j, u) with the functional e_0 ↦ 1, e_1 ↦ ξ_j^{2^u} and leaves the occupancy legs alone. Since Π_u (ξ_j^{2^u})^{k_{j,u}} = ξ_j^{k_j},
  Λ(E_N)(v) = Σ_k E_N(v, k) Π_j ξ_j^{k_j}.
By (E1)–(E3) the right side is 0 unless |v| = N/2, and then the admissible k are exactly those with k_j = 0 on unoccupied slots and k a bijection of the occupied slots onto {0, …, N/2 − 1}; so Λ(E_N) = U. (Conditions (E3) and "E_N = 0 if some k_j ≥ N/2" are what make this exact; they cannot be dropped.) Contracting a leg with a functional does not increase the rank on the induced cut of the remaining legs. Hence Λ maps a tensor of rank at most R on (A_λ, B_λ) to a tensor on the N occupancy legs of rank at most R on the slot cut given by the layout b_λ, and Λ(S_𝒞) consists of sums U_1 + … + U_L with U_λ of rank at most R on the cut of its layout.

Step 4 (lower bound for the weighted price of U). Give the letter v ∈ {0,1} of leg i the weight t_i(v) = θ_i v − max(θ_i, 0). Then Σ_v e^{t_i(v)/r} = 1 + e^{−|θ_i|/r}, so r log Σ_v e^{t_i(v)/r} = f_i(r). By (H10) with one copy per batch, in characteristic 2 the tensor Ω_ℓ(C) equals U^{⊗ℓ} (legs grouped by slot). The sector Ω_{ℓ,p} is obtained from the weight sector of U^{⊗ℓ} with weights a_i = θ_i p_i − ℓ max(θ_i, 0) by a further local projection onto the words with p_i ones (if θ_i ≠ 0 this projection is the identity on the sector), so H([U^{⊗ℓ}]_a; x) ≥ H(Ω_{ℓ,p}; x). Taking the supremum over ℓ and p in [HC, (8.1)] and in the definition of B_x:
  B_x(U) ≥ λ(C; x, θ) − Σ_i max(θ_i, 0) ≥ Σ_i (A(1, θ_i) − max(θ_i, 0)) − C_0 M_0 log² N = Σ_i f_i(1) − C_0 M_0 log² N,   (3.1)
using (θ1) and A(1, θ) − max(θ, 0) = log(1 + e^{−|θ|}). No sign correction term appears because the characteristic is 2.

Step 5 (upper bound for one term). Let U_λ ≠ 0 have rank at most R on the cut of layout b_ℓ. Let τ > 0 with τ Z_max ≤ 1/3 and place two suppliers at y_v = τ Z_{ℓ,v}, v = 0, 1. A rank factorization exhibits U_λ, with the legs of side v placed at y_v, as a restriction of the two-site diagonal of size R, so by (H1) and homogeneity its price there is at most d(y_0, y_1) log R ≤ τ log R. By [HC, (11.3)],
  B_x(U_λ) ≤ τ log R + Σ_i f_i(r_i),  r_i = d(x_i, τ Z_{ℓ,b_ℓ(i)}).
By the definition of the pairing and its homogeneity, r_i² = 1 − 2τ a_{ℓ,i} + τ² ‖Z_{ℓ,b_ℓ(i)}‖², so r_i ≤ 1 − τ a_{ℓ,i} + τ² Z_max²/2 =: 1 + u_i with −τ Z_max ≤ u_i ≤ 2τ Z_max, so 1 + u_i ∈ [2/3, 5/3], and r_i ≥ 1 − τ Z_max ≥ 2/3. Since f_i is increasing, Taylor's formula on [1/2, 2] gives
  Σ_i f_i(r_i) ≤ Σ_i f_i(1) − τ Σ_i w_i a_{ℓ,i} + (τ² Z_max²/2) Σ_i w_i + 2 τ² Z_max² Σ_i C_4 e^{−|θ_i|/4}
        ≤ Σ_i f_i(1) − τ (c_5 c_7/2) N/(M_0 √m) + C_9 τ² Z_max² N/M_0,
by (θ2), (θ3) and w_i ≤ C_4 e^{−|θ_i|/4}. Choose τ = η/(√m (m + log_2 L)) with a small absolute η > 0. Then τ Z_max ≤ η C_7 ≤ 1/3, and the quadratic term is at most half of the linear one. Hence, for every term,
  B_x(U_λ) ≤ τ log R + Σ_i f_i(1) − S,  S := c_10 τ N/(M_0 √m) = c_10 η N/(M_0 m (m + log_2 L)).   (3.2)

Step 6 (sum, closure, comparison). By [HC, (11.2)] and (H3) (the N sites lie in the unit ball, so D_x ≤ C_11 √m), every element of Λ(S_𝒞) has weighted price at most β := τ log R + Σ_i f_i(1) − S + C_11 √m log L. The sublevel set {B_x ≤ β} is Zariski closed (H9) and Λ is linear, so Λ(cl S_𝒞) lies in it; in particular B_x(U) ≤ β. Comparing with (3.1):
  τ log R ≥ S − C_11 √m log L − C_0 M_0 log² N.
For log_2 L ≤ c √N/(log N)^{5/4} with c small and N large, both C_11 √m log L and C_0 M_0 log² N are at most S/4 (the first requires √m log L · M_0 m (m + log_2 L) ≤ c′ N, the second M_0² m (m + log_2 L) log² N ≤ c′ N). Therefore
  log R ≥ S/(2τ) = c_10 N/(2 M_0 √m) ≥ c_12 N/(log N)^{3/2},
which contradicts log_2 R ≤ c N/(log N)^{3/2} once c is small enough. ∎

Remark 3.1 (where ¬ports(2) is used). Only in Step 1, through (H2) and (H4). Without it no placement with a simultaneous first-order saving for all cuts is available and the argument gives nothing.

Remark 3.2. If the occupancy bits are concentrated on one side of a cut, Proposition B says nothing about that cut.

## 4. Proposition B′

Bit cuts for g_N. Let n = n(N) = N(ρ + r) be the input length of g_N and Ξ^bal_n the family of all balanced cuts of the n input bits (each side at least n/3 bits; slots may be split arbitrarily).

Proposition B′. Assume ¬ports(2). There is an absolute constant c > 0 such that for all sufficiently large even N, with n = n(N), the truth table of g_N is not in Σ(Ξ^bal_n; L, R), even after closure, over any field of characteristic 2, whenever
  log_2 L ≤ c √n/(log n)^{7/4}  and  log_2 R ≤ c n/(log n)^{5/2}.

Premises: those of Proposition B.

Proof. As in Step 0 of Proposition B we may work over K and fix one list 𝒞 of L cuts (A_λ, B_λ) ∈ Ξ^bal_n with g_N ∈ cl S_𝒞. For each slot j choose c_j ∈ [ρ] independently and uniformly, and let Π_c be the linear map that contracts every occupancy leg (j, c′) with c′ ≠ c_j with the functional e_0 ↦ 1, e_1 ↦ 0 (substituting 0). Then Π_c(g_N) = E_N, with v_j := v_j^{(c_j)}, and Π_c does not increase ranks on induced cuts.

Fix λ and let α_j be the number of occupancy bits of slot j in A_λ. Since |A_λ| ≥ n/3 and there are N r index bits, Σ_j α_j ≥ n/3 − N r, so the expected number of kept occupancy bits in A_λ is Σ_j α_j/ρ ≥ N/3 − 2N r/(3ρ) ≥ 0.3 N, because r ≤ ⌈log_2 N⌉ = ρ/20. The same holds for B_λ. The kept bits fall into A_λ independently, so by Hoeffding's inequality the probability that fewer than N/4 kept occupancy bits lie in A_λ, or fewer than N/4 in B_λ, is at most 2 exp(−N/200). If log_2 L ≤ c √N/(log N)^{5/4}, then 2L exp(−N/200) < 1 for large N, so some choice c makes all L induced cuts occupancy-quarter-balanced. For this c, E_N = Π_c(g_N) ∈ Π_c(cl S_𝒞) ⊆ cl Π_c(S_𝒞) ⊆ cl Σ_K(Ξ^occ_N; L, R), which contradicts Proposition B when log_2 L ≤ c √N/(log N)^{5/4} and log_2 R ≤ c N/(log N)^{3/2}. Since n = Θ(N log N), these ranges contain log_2 L ≤ c′ √n/(log n)^{7/4}, log_2 R ≤ c′ n/(log n)^{5/2} for a smaller absolute c′. ∎

Remark 4.1 (other input lengths). For n not of the form n(N), pad g_N with dummy bits; this is how g_{N′} enters H_n.

## 5. From syntactic read-once parity programs to sums of rank-one terms

Lemma R1 (elementary; no premise). Let G be a syntactic ⊕BP1 on the variable set X = {x_1, …, x_n} with S_E edges and S_V vertices, computing f. Let W ⊆ X and 1 ≤ m ≤ |W|. Then over F_2
  f(x) = Σ_{λ=1}^{L} g_λ(x_{A_λ}) h_λ(x_{B_λ}),  L ≤ max(1, S_E),
where for each λ, A_λ ⊔ B_λ = X and |A_λ ∩ W| = m. Moreover f is also a sum of at most max(1, S_V²/4) terms, each of rank at most 2 on a cut (A, B) of X with |A ∩ W| = m.
In particular, with W = X and m = ⌊n/2⌋ (n ≥ 4) every cut has sides ⌊n/2⌋ and ⌈n/2⌉ and is balanced.

Proof. Delete all edges labeled 0 and then all vertices that are not both reachable from s and co-reachable to t, with their edges. The set of s → t paths consistent with any given input is unchanged, and the remaining s → t paths are among the original ones, so the program is still syntactic read-once. If t was deleted, f ≡ 0 and L = 0. Otherwise every remaining vertex w lies on an s → t path. For a remaining vertex w let
  V_pre(w) = set of variables read on some s → w path,  V_post(w) = set of variables read on some w → t path,
and for an edge e let var(e) be the set (of size ≤ 1) of variables it reads.

(i) For every edge e = (u → v): (V_pre(u) ∪ var(e)) ∩ V_post(v) = ∅. Indeed, if x_i is read on an s → u path and on a v → t path, concatenating them through e gives an s → t path reading x_i twice. If x_i ∈ var(e) is read on a v → t path, take any s → u path (it exists), then e, then that path. Both contradict Definition 0.3. Applying the first case with the trivial observation that a variable read both before and after a vertex v is read twice on some s → t path, also V_pre(v) ∩ V_post(v) = ∅. This is the only place where "syntactic" is used.

(ii) V_pre(u) ∪ var(e) ⊆ V_pre(v) for every edge e = (u → v). Hence φ(w) := |V_pre(w) ∩ W| is non-decreasing along edges, and φ(s) = 0 by acyclicity.

Case 1: φ(t) < m. Every variable read on an s → t path lies in V_pre(t), so f depends only on V_pre(t). Enlarge V_pre(t) by m − φ(t) elements of W ∖ V_pre(t) to a set A; then f = f(x_A) · 1 is one term with |A ∩ W| = m.

Case 2: φ(t) ≥ m. Let U_< = {w : φ(w) < m} ∋ s and U_≥ = {w : φ(w) ≥ m} ∋ t. By (ii) no edge goes from U_≥ to U_<, so every s → t path uses exactly one edge of E_cut = {e = (u → v) : u ∈ U_<, v ∈ U_≥}. Classifying paths by this edge,
  f(x) = Σ_{e = (u → v) ∈ E_cut} p_{s→u}(x) · ℓ_e(x) · p_{v→t}(x)  (mod 2),   (5.1)
where ℓ_e ∈ {1, x_i, 1 + x_i} is the label, p_{s→u}(x) is the parity of the number of consistent s → u paths (a function of V_pre(u) only) and p_{v→t} likewise (a function of V_post(v) only). For e ∈ E_cut put A_e = V_pre(u) ∪ var(e) and B_e = V_post(v). By (i), A_e ∩ B_e = ∅. Further |A_e ∩ W| ≤ (m − 1) + 1 = m, and |B_e ∩ W| ≤ |W| − φ(v) ≤ |W| − m since V_pre(v) ∩ V_post(v) = ∅. So W ∖ B_e has at least m elements, of which |A_e ∩ W| lie in A_e; add m − |A_e ∩ W| elements of W ∖ (A_e ∪ B_e) to A_e to obtain Ã_e, and put B̃_e = X ∖ Ã_e ⊇ B_e. Then |Ã_e ∩ W| = m and the e-th term of (5.1) is g_e(x_{Ã_e}) h_e(x_{B̃_e}) with g_e = p_{s→u} ℓ_e and h_e = p_{v→t}. The number of terms is |E_cut| ≤ S_E; in Case 1 (which includes the one-vertex program s = t, for which f ≡ 1 and S_E = 0) there is one term, whence L ≤ max(1, S_E).

Vertex count. Group the edges of E_cut by their endpoints (u, v) ∈ U_< × U_≥; there are at most |U_<| · |U_≥| ≤ S_V²/4 pairs. For a pair, a(x) = Σ_{e : u → v} ℓ_e(x) is an affine form over F_2 in variables outside V_post(v). Choose Ã ⊇ V_pre(u) with |Ã ∩ W| = m and Ã ∩ V_post(v) = ∅ (possible as above, since |V_pre(u) ∩ W| ≤ m − 1), B̃ = X ∖ Ã, and split a = a′ + a″ with a′ in the variables of Ã (and the constant) and a″ in the variables of B̃. The contribution of the pair is (p_{s→u} a′) · p_{v→t} + p_{s→u} · (a″ p_{v→t}), of rank at most 2 on (Ã, B̃). ∎

Cutting a read-once program at the first vertex where a threshold number of variables has been read is the standard argument for nondeterministic read-once programs; only the parity bookkeeping is specific here.

Corollary F (consequence of Propositions B, B′ and Lemma R1). Assume ¬ports(2). There is an absolute c > 0 such that for all sufficiently large even N:
 (a) every syntactic ⊕BP1 computing g_N (input length n = n(N)) has more than 2^{c√n/(log n)^{7/4}} edges, and more than 2^{(c/2)√n/(log n)^{7/4}} vertices;
 (b) every syntactic ⊕BP1 computing E_N has more than 2^{c√N/(log N)^{5/4}} edges (in terms of its input length n = N(1 + r) this is 2^{c′√n/(log n)^{7/4}}), and more than 2^{(c/2)√N/(log N)^{5/4}} vertices.
Premises: those of Proposition B.

Proof. (a) Lemma R1 with W = X, m = ⌊n/2⌋ puts the truth table of g_N in Σ_{F_2}(Ξ^bal_n; max(1, S_E), 1) and in Σ_{F_2}(Ξ^bal_n; max(1, S_V²/4), 2) (g_N is not constant, so S_E ≥ 1 and S_V ≥ 2). Proposition B′ (R ≤ 2 is within the rank budget for large N) gives log_2 S_E > c√n/(log n)^{7/4} and log_2(S_V²/4) > c√n/(log n)^{7/4}.
(b) Lemma R1 with W = {v_1, …, v_N} (the occupancy bits) and m = N/2 gives cuts with exactly N/2 occupancy bits on each side, which are in Ξ^occ_N. Apply Proposition B. ∎

Note that for (b) the slot-cut version of Proposition B would not suffice: the cuts produced by Lemma R1 split slots, and with W = X the occupancy bits of E_N (only N of the n bits) could all fall on one side. This is the reason for the bit-cut family Ξ^occ_N and for g_N.

## 6. Algebraization of syntactic read-once parity programs

Lemma ALG (elementary; no premise). If a syntactic ⊕BP1 with S edges computes f : {0,1}^n → {0,1}, then there is an arithmetic circuit over F_2 (Definition 0.6, gates + and × only) with at most 3S gates whose output, as a formal polynomial, is the multilinear representation p_f (the algebraic normal form of f).

Proof. Prune as in Lemma R1: delete the edges labeled 0, then restrict to the vertices reachable from s and co-reachable to t; let (V′, E′) be the result, S′ = |E′| ≤ S. If t ∉ V′ then f ≡ 0 = p_f, computed by the free input 0. If s = t then, by acyclicity, V′ = {s}, E′ = ∅, f ≡ 1 = p_f. Otherwise t has out-degree 0 in (V′, E′) (an edge t → w with w co-reachable to t would close a cycle) and every other vertex has out-degree at least 1. For an edge e let ℓ_e ∈ F_2[x] be 1, x_i or 1 + x_i according to its label 1, x_i, ¬x_i. In reverse topological order define P_t = 1 and
  P_u = Σ_{e = (u → w) ∈ E′} ℓ_e · P_w  (parallel edges counted with multiplicity).
Per edge this costs at most one addition (to form 1 + x_i), one multiplication, and one addition for the sum; in total at most 3S′ ≤ 3S gates. By distributivity, P_s = Σ_p Π_{e ∈ p} ℓ_e over all s → t paths p of (V′, E′), as formal polynomials.
- Multilinearity. On each path every variable is read at most once, so Π_{e ∈ p} ℓ_e is a product of affine forms in distinct variables, hence multilinear; so is the sum. This is the only use of "syntactic": on a path reading x_i and later ¬x_i the product contains x_i(1 + x_i) ≠ 0 as a formal polynomial, and on a path reading x_i twice it contains x_i².
- Values. At a ∈ {0,1}^n, Π_{e ∈ p} ℓ_e(a) is 1 if p is consistent with a and 0 otherwise, so P_s(a) = f(a).
By uniqueness of the multilinear representation, P_s = p_f. ∎

The correspondence between syntactic read-once parity branching programs and syntactically multilinear ABPs over F_2 is the observation of Volk (arXiv:2607.05944, Claim 2.6); Lemma ALG is that observation with the pruning and the gate count written out.

## 7. The lowest-degree component

Lemma LOW (elementary; no premise). Let F be any field and f : {0,1}^n → {0,1} vanish on all inputs of Hamming weight less than N. Then p_f over F has no monomial of degree less than N, and its homogeneous component of degree N is Σ_{|S| = N, f(1_S) = 1} x^S.

Proof. By (0.1), the coefficient of x^S is Σ_{T ⊆ S} (−1)^{|S∖T|} f(1_T). If |S| < N all terms vanish. If |S| = N only T = S can contribute. ∎

Corollary LOW-HC. For N ≥ 2, the multilinear representation of ExactHC_N over any field has no monomial of degree less than N and its degree-N component is HC_N (in the N(N − 1) off-diagonal variables). Consequently, if an arithmetic circuit over F with s gates outputs p_{ExactHC_N}, then L^{[N]}_F(HC_N) ≤ s.

Proof. ExactHC_N vanishes on edge sets with fewer than N edges, and an edge set with exactly N edges is accepted iff it is {(i, π(i))} for an N-cycle π; distinct N-cycles give distinct monomials. The last sentence is the trivial direction of the definition in 0.4. ∎

The same holds for every function that vanishes below weight N and equals, on weight N, the indicator of Hamiltonian cycles (for instance "the input graph contains a Hamiltonian cycle", or the parity of the number of Hamiltonian cycles).

## 8. Balanced decomposition of syntactically multilinear circuits

Lemma SMC (elementary; no premise). Let n ≥ 3 and let Φ be a syntactically multilinear circuit with s gates over a field F, on n variables, with output polynomial f. Then
  f = Σ_{λ=1}^{L} g_λ(x_{A_λ}) h_λ(x_{B_λ}),  L ≤ s + 1,
where each (A_λ, B_λ) is a balanced cut of [n] (both sides at least n/3) and g_λ, h_λ are polynomials in the indicated variables. In particular the truth table of the function a ↦ f(a) on {0,1}^n lies in Σ_F(Ξ^bal_n; s + 1, 1).

Proof. Induction on s, for a fixed n. Since n ≥ 3 there is an integer in [n/3, 2n/3].
(1) If |X_out| ≤ 2n/3, choose A ⊇ X_out with n/3 ≤ |A| ≤ 2n/3 and write f = f(x_A) · 1: one term. This covers s = 0.
(2) Otherwise |X_out| > 2n/3. Starting at the output, repeatedly move to the child with the larger set X (ties by a fixed rule) until reaching the first node v with |X_v| ≤ 2n/3. Its parent u has |X_u| > 2n/3 and X_u is the union of the X-sets of its two children, so |X_v| ≥ |X_u|/2 > n/3. As |X_v| ≥ 2, v is a gate, and v is not the output.
(3) Replace v by a new variable y and let F_w(y, x) be the polynomial at node w of the modified circuit. Claim: F_w = h_w · y + F_w(0, x) where h_w is a polynomial in the variables X_w ∖ X_v only. Induction along the circuit: for w = v, h_w = 1; if v is not below w, h_w = 0; for w = a ± b, h_w = h_a ± h_b; for w = a × b, v cannot be below both a and b (that would give ∅ ≠ X_v ⊆ X_a ∩ X_b), and if v is below a only, then h_w = h_a · F_b, where F_b involves only variables of X_b, which is disjoint from X_a ⊇ X_v.
(4) At the output: f = h · f_v + f_0, with f_v the polynomial of Φ at v (variables in X_v), h = h_out (variables in [n] ∖ X_v) and f_0 = F_out(0, x). The first term is a product across the cut (X_v, [n] ∖ X_v), which is balanced because n/3 < |X_v| ≤ 2n/3.
(5) f_0 is the output of the circuit obtained from Φ by replacing v with the constant 0. It has at most s − 1 gates, and it is syntactically multilinear (all sets X_w can only shrink). By induction f_0 is a sum of at most s terms. ∎

A balanced decomposition of this kind for syntactically multilinear circuits is standard (e.g. Raz–Shpilka–Yehudayoff); [HC, Lemma 3.3] uses the same descent for general circuits and pays 2^{O(d)} for multidegree components.

## 9. The two-case theorem for syntactic read-once parity programs and syntactically multilinear circuits

Theorem A. Assume Premise P1 and Premises P2 (Section 1). There are a constant ε_0 > 0 and an integer n_0 such that for all n ≥ n_0:
 (i) every syntactic ⊕BP1 computing H_n has more than 2^{n^{ε_0}} edges;
 (ii) every syntactically multilinear arithmetic circuit over F_2 that computes the multilinear representation of H_n (equivalently, agrees with H_n on {0,1}^n) has more than 2^{n^{ε_0}} gates;
 (iii) every syntactically multilinear ABP over F_2 (Definition 0.8) computing the multilinear representation of H_n has more than 2^{n^{ε_0}} edges.
The truth of ports(2) is not assumed. The constants ε_0 and n_0 are non-effective: the proof shows that if ports(2) fails, any positive constant below 1/2 can serve as ε_0, and if ports(2) holds, any positive constant below min(ε(2)/2, 1/2), where ε(2) is the constant of P1; it does not determine which case occurs, nor a positive lower bound for ε(2), nor n_0.

Proof. Let a device of one of the three kinds compute H_n, n ≥ 165, and let N = N(n − 1), N′ = N′(n − 1), n′ = n(N′) as in 0.5.

Restriction. Substituting a constant for a variable in a parity branching program (relabel the edges reading it by the constants 0 or 1) does not increase the number of edges and preserves the syntactic read-once property, since paths and the variables read on them can only shrink. In a syntactically multilinear circuit it does not increase the number of gates and preserves syntactic multilinearity. Substituting b = 1 and 0 for the unused bits of z yields a device of the same kind and no larger size for ExactHC_N; substituting b = 0 and 0 for the unused bits yields one for g_{N′}.

Input lengths. N(N + 1) > n − 1 gives N > √(n − 1) − 1. For N′: n(N′ + 2)/n(N′) → 1 as N′ → ∞ (at the worst points N′ = 2^k the ratio is (1 + 2^{1−k})(21k + 20)/(21k − 1)), hence n′ = n(N′) ≥ n/2 for all large n, and N′ → ∞ through even values.

Case ports(2). (i) By Lemma ALG the restricted program for ExactHC_N, with S edges, yields a circuit over F_2 with at most 3S gates and output p_{ExactHC_N}; by Corollary LOW-HC, L^{[N]}_{F_2}(HC_N) ≤ 3S; by P1 with χ = 2, 3S > 2^{N^{ε(2)}} for all large N. (ii) The restricted circuit over F_2 outputs p_{ExactHC_N} (Definition 0.7), so by Corollary LOW-HC and P1, s ≥ L^{[N]}_{F_2}(HC_N) > 2^{N^{ε(2)}}. Since N > √(n − 1) − 1, both bounds exceed 2^{n^{ε_0}} for all large n whenever ε_0 < ε(2)/2.

Case ¬ports(2). (i) By Corollary F(a) applied to the restricted program for g_{N′}, S > 2^{c√n′/(log n′)^{7/4}}. (ii) By Lemma SMC (n′ ≥ 3) the truth table of g_{N′} lies in Σ_{F_2}(Ξ^bal_{n′}; s + 1, 1), so by Proposition B′, log_2(s + 1) > c√n′/(log n′)^{7/4}. With n′ ≥ n/2, both bounds exceed 2^{n^{ε_0}} for all large n whenever ε_0 < 1/2.

Since ports(2) is one proposition independent of n, one of the two cases holds for all n simultaneously, and in either case the bound holds for all sufficiently large n, not merely infinitely often.

(iii) follows from (i) by the edge-preserving bijection of Definition 0.8. ∎

Statement (ii) is over F_2 only. Its ¬ports(2) half (Lemma SMC and Proposition B′) holds over every field of characteristic 2; its ports(2) half over an arbitrary field F of characteristic 2 would need the threshold in [HC, Theorem 12.2] to be uniform over fields, which its wording does not state.

Remark 9.2 (what the two cases are). Under ports(2) the bound comes from the half ExactHC_N of H_n and from [HC, Theorem 12.2]; the elementary input is Lemma ALG and Corollary LOW-HC. Under ¬ports(2) it comes from the half g_{N′} and from Proposition B′; the elementary input is Lemma R1 or Lemma SMC. Under ¬ports(2) alone the statement is Corollary F.

Remark 9.3 (literal inputs). For {⊕,∧}-circuits in which negated literals 1 + x_i are free inputs and every ∧ is syntactically decomposable (condition (R_0) with all gates reachable from the output), at most n extra addition gates convert the circuit into one covered by (ii) over F_2; so (ii) holds for them with s + n in place of s, hence in the same form after enlarging n_0.

Remark 9.4 (the edge: a fixed set of exempt variables). Let T ⊆ [n], |T| = t, be fixed in advance. Consider parity branching programs in which, on every s → t path, every variable outside T is read at most once (variables in T without restriction); or arithmetic circuits over F_2 that are syntactically multilinear with respect to the variables outside T and compute p_{H_n}. Then, under P1 and P2 and with ε_0 as in Theorem A, the size is at least 2^{n^{ε_0} − t − O(log n)} for large n. For t ≤ n^{ε_0}/2 this is 2^{n^{ε_0}/2 − O(log n)}; note the factor 1/2 in the exponent. For t = n the bound is void.
Proof sketch (each step is one of the lemmas above applied 2^t times). For a ∈ {0,1}^T the substitution x_T = a gives a device of the restricted kind in the variables outside T, of no larger size, computing f_a, and f = Σ_a [x_T = a] f_a. Under ports(2): Σ_a Π_{i ∈ T} (x_i + a_i + 1) · P_a, with P_a from Lemma ALG, is multilinear and agrees with f on {0,1}^n, hence equals p_f; it has at most 2^t (3S + 2t + 1) gates, and P1 applies as in Theorem A after restricting to ExactHC_N. Under ¬ports(2): apply Lemma R1 to each f_a with W = [n′] ∖ T and m = ⌊(n′ − t)/2⌋ (for circuits, Lemma SMC in n′ − t variables); multiplying a rank-one term by [x_T = a], a product of functions of single variables, keeps rank one wherever the variables of T are placed, and for t ≤ n′/3 they can be placed so that both sides have at least n′/3 bits; this gives at most 2^t S terms and Proposition B′ applies.
Check status: the argument was checked by one same-family check; the corrected exponent n^{ε_0}/2 − O(log n) is from the cross-family check.

Remark 9.5 (without any hypothesis or case distinction on ports: quasi-polynomial only). Lemma ALG and Corollary LOW-HC use no premise. Combined with [HC, Theorem 1.1] alone (Section 1.1), they give for every syntactic ⊕BP1 computing ExactHC_N with S edges
  3S ≥ exp(c (log N)²/(log log N)²)  for all N ≥ N_0(2),
and the same bound for the gate count of an arithmetic circuit over F_2 computing p_{ExactHC_N}. This bound is quasi-polynomial in the input length, not of exponential type; it needs neither P1 nor P2. Theorem A adds, under P1 and P2, the step from this quasi-polynomial bound to 2^{n^{ε_0}}. As a consequence, a syntactic ⊕BP1 for ExactHC_N of polynomial size is excluded by [HC, Theorem 1.1] alone; a family of syntactic ⊕BP1's for ExactHC_N whose size is, for infinitely many N, below 2^{N^ε} for every fixed ε > 0 would imply ¬ports(2) by P1; by [HC, Theorem 1.1] such a family would still have size at least exp(c (log N)²/(log log N)²)/3.

## 10. Theorem D: decomposition for syntactic (1,+k) parity programs

### 10.1 A belt lemma

The following lemma isolates the combinatorial core used twice (for programs here, for circuits in Section 13).

Setting. n ≥ 3, k ≥ 0, D ≥ 1 integers, τ = max(1, ⌈√((D + 2) k n)⌉). A family is a nonempty finite set 𝓕 of objects σ, each with a set vars(σ) ⊆ [n] and a function m(σ) on {0,1}^n that is the product of a finite multiset of constants from {0,1} and of literals on variables of vars(σ). Put F = Σ_{σ ∈ 𝓕} m(σ) (over F_2). Let 𝓕_0, …, 𝓕_q be families, q ≤ D, satisfying
  (X) for i ≠ i′, σ ∈ 𝓕_i, σ′ ∈ 𝓕_{i′}: |vars(σ) ∩ vars(σ′)| ≤ k.
The belt Z_i of 𝓕_i is defined greedily, with respect to a fixed order of 𝓕_i: start with Z = ∅; while some σ ∈ 𝓕_i has |vars(σ) ∖ Z| > τ, take the first such σ and replace Z by Z ∪ vars(σ). Let c_i be the number of steps. The family is bad if |Z_i| > 2n/3.

Lemma BELT. In this setting:
 (a) |vars(σ) ∖ Z_i| ≤ τ for all σ ∈ 𝓕_i; and c_i τ < n.
 (b) for i′ ≠ i and σ′ ∈ 𝓕_{i′}: |vars(σ′) ∩ Z_i| ≤ k c_i ≤ k n/τ.
 (c) for i ≠ i′: |Z_i ∩ Z_{i′}| ≤ k c_i c_{i′} ≤ k n²/τ² ≤ n/(D + 2) ≤ n/3.
 (d) if |vars(σ)| ≤ τ for all σ ∈ 𝓕_i, then Z_i = ∅.
 (e) at most one family is bad.
 (f) if no family is bad, there is a balanced cut (Left, Right) of [n] on which the function T = Π_{i=0}^{q} F_i has rank at most (2n + 1)^{τ(q+1)} ≤ (2n + 1)^{τ(D+1)} over F_2.

Proof. (a) The first part is the stopping condition. Each step enlarges Z by more than τ elements, so c_i τ < |Z_i| ≤ n if c_i ≥ 1, and 0 < n otherwise. (b) Z_i is the union of the variable sets of c_i members of 𝓕_i; apply (X) to each. (c) Apply (X) to each of the c_i c_{i′} pairs; then use τ² ≥ (D + 2) k n and D ≥ 1. (For k = 0 all these bounds read 0 ≤ 0.) (d) No step is ever taken. (e) Two bad families would have |Z_i ∩ Z_{i′}| ≥ |Z_i| + |Z_{i′}| − n > n/3, contradicting (c).
(f) Choose Left and a set I_L of indices as follows.
 Case 1: some |Z_i| ≥ n/3. Put I_L = {i}, Left = Z_i; then n/3 ≤ |Left| ≤ 2n/3.
 Case 2: all |Z_i| < n/3, and Z_0 ∪ … ∪ Z_i reaches size ≥ n/3 for a first index i = i_0. Put I_L = {0, …, i_0}, Left = ⋃_{i ≤ i_0} Z_i; then n/3 ≤ |Left| < 2n/3.
 Case 3: |⋃_i Z_i| < n/3. Put I_L = {0, …, q} and let Left be ⋃_i Z_i enlarged by arbitrary further variables to size ⌈n/3⌉ (n/3 ≤ ⌈n/3⌉ ≤ 2n/3 for n ≥ 3).
 Let Right = [n] ∖ Left. In all cases both sides have at least n/3 elements.
 Footprints. If i ∈ I_L, then Z_i ⊆ Left, so |vars(σ) ∩ Right| ≤ |vars(σ) ∖ Z_i| ≤ τ for σ ∈ 𝓕_i, by (a). If i ∉ I_L (Cases 1 and 2 only), then Left = ⋃_{j ∈ I_L} Z_j and |I_L| ≤ q ≤ D (an index outside I_L exists), so by (b), |vars(σ) ∩ Left| ≤ D k n/τ ≤ τ for σ ∈ 𝓕_i.
 Rank. On {0,1}^n a product of literals is 0 (if it contains both polarities of a variable) or the indicator of a partial assignment (repeated literals are idempotent). For i ∈ I_L and σ ∈ 𝓕_i write m(σ) = m_σ^L(x_Left) · m_σ^R(x_Right); the factor m_σ^R is 0 or the indicator of a partial assignment ρ of at most τ variables of Right. The number of such ρ is at most Σ_{j ≤ τ} C(n, j) 2^j ≤ (2n + 1)^τ (as C(n, j) ≤ C(τ, j) n^j for j ≤ τ ≤ n; for τ > n the count is at most 3^n). Hence F_i = Σ_ρ a_{i,ρ}(x_Left) · ρ(x_Right) with at most (2n + 1)^τ terms. For i ∉ I_L the same holds with the roles of Left and Right exchanged. Multiplying out the q + 1 factors expresses T as a sum of at most (2n + 1)^{τ(q+1)} products (function of x_Left) × (function of x_Right). ∎

### 10.2 The theorem

Theorem D (elementary; no premise). Let n ≥ 3 and let G be a syntactic (1,+k) parity branching program on n variables with V vertices, in which every s → t path has at most Λ labeled edges, where Λ ≥ 2 (Λ = max(2, V − 1) is always admissible). Put D = ⌈log_2 Λ⌉ and τ = max(1, ⌈√((D + 2) k n)⌉). Then the truth table of f_G is, over F_2,
  f_G = Σ_{λ=1}^{L} T_λ,  L ≤ (Λ + 1) V^{D+1},
where each T_λ has rank at most (2n + 1)^{τ(D+1)} on its own balanced cut of [n] (the cut depends on λ). The same rank bound holds over every field of characteristic 2. In the notation of Definition 0.1: T_{f_G} ∈ Σ_{F_2}(Ξ^bal_n; (Λ + 1) V^{D+1}, (2n + 1)^{τ(D+1)}).

Proof. (0) Removing constant edges. Delete the edges labeled 0. Let M[u, v] ∈ F_2 be the parity of the number of u → v paths consisting of edges labeled 1 only (M[u, u] = 1). Define G° on the same vertices: for every labeled edge e = (v → w) with label ℓ and every vertex u with M[u, v] = 1 put an edge u → w with label ℓ; there are no other edges. Let A = {a : M[a, t] = 1}. G° is acyclic. Group the s → t paths of G by their sequence (e_1, …, e_j) of labeled edges, e_i = (v_i → w_i): the number of paths with a given sequence is the product of the numbers of 1-paths in between, so its parity is M[s, v_1] M[w_1, v_2] ⋯ M[w_j, t]. This parity is 1 exactly when the corresponding edges of G° form a path from s to w_j ∈ A (for j = 0: when s ∈ A). Hence f_G(x) is the parity of the number of consistent paths of G° from s to A, and since M = 1 implies that a 1-path exists, the label sequence of every s → A path of G° is the sequence of labeled edges of some s → t path of G. So in G° every s → A path has at most Λ edges and at most k variables read twice or more, and all edges are labeled by literals.

(1) Levels. For a vertex w and 0 ≤ j ≤ Λ let (w, j) stand for "w reached from s by exactly j edges". Then f_G = Σ_{a ∈ A} Σ_{j=0}^{Λ} f_{a,j}, where f_{a,j} is the sum of m(σ) over the paths σ of G° from s to a with exactly j edges (m(σ) = product of the labels). For j = 0 this is the constant 1 if a = s ∈ A and 0 otherwise: a term of rank at most 1 on every cut, counted among the L terms. Below, j ≥ 1.

(2) Chains. A chain is a sequence c_0 = (s, 0), c_1, …, c_q, c_{q+1} = (a, j) with strictly increasing levels. Its i-th interval has the family 𝓕_i of all paths of G° from the vertex of c_i to the vertex of c_{i+1} whose number of edges is the difference of the levels; F_i = Σ_{σ ∈ 𝓕_i} m(σ), and the term of the chain is T = Π_i F_i. A chain with an empty family has term 0 and is discarded; all statements below concern chains all of whose families are nonempty. For such a chain property (X) holds: given σ ∈ 𝓕_i and σ′ ∈ 𝓕_{i′}, i ≠ i′, choose members of the other families and concatenate; this is an s → a path of G°, on which every variable of vars(σ) ∩ vars(σ′) is read at least twice; by (0) there are at most k such variables. (vars(σ) is the set of variables read on σ, whether or not σ is consistent.)

(3) Subdivision. Start with the chains ((s, 0), (a, j)), a ∈ A, 0 ≤ j ≤ Λ; their terms sum to f_G. Given a chain with q + 1 ≤ D + 1 intervals, Lemma BELT(e) shows that at most one interval is bad. If interval i is bad, its length (difference of levels) exceeds τ by Lemma BELT(d), so it is at least 2; let μ be the middle level ⌊(level(c_i) + level(c_{i+1}))/2⌋ and replace the chain by the chains obtained by inserting (w, μ) between c_i and c_{i+1}, for all vertices w. Every path of 𝓕_i passes through exactly one vertex at level μ, so F_i = Σ_w F_{i,1}^w F_{i,2}^w and the sum of the terms is unchanged; discard the new chains with an empty family. In each new chain the other intervals keep their families, hence their belts, and are not bad; so a bad interval of the new chain is one of the two halves, of length at most ⌈ℓ/2⌉ if the old one had length ℓ. After t subdivisions along a lineage the possibly bad interval has length at most ⌈Λ/2^t⌉; for t = D this is at most 1 ≤ τ, and then it is not bad by (d). Hence every lineage stops after at most D subdivisions, the final chains have at most D + 1 intervals and no bad interval, and their number is at most (Λ + 1)|A| · V^D ≤ (Λ + 1) V^{D+1}.

(4) Conclusion. For each final chain apply Lemma BELT(f). ∎

Remark 10.2. The cuts differ from term to term; the theorem does not give a common cut. The proof uses the (1,+k) condition only through (X). For k of order n/polylog(n) or larger, τ(D + 1) log_2(2n + 1) exceeds n and the rank bound is trivial; the theorem says nothing there.

Corollary D1 (under ¬ports(2); premises of Proposition B). Let n = n(N) and let G be a syntactic (1,+k) parity branching program with V vertices computing g_N, N even and sufficiently large.
 (i) For every constant a ≥ 0 there are c_a, c′_a > 0: if every s → t path of G has at most n^a labeled edges and k ≤ c_a n/(log n)^{10}, then V > 2^{c′_a √n/(log n)^{11/4}}.
 (ii) For every fixed 0 < ε < 1/4 and all sufficiently large n: if k ≤ n^{ε}, then V > 2^{n^{ε}} (no condition on path lengths).

Proof. (i) With Λ = max(2, ⌊n^a⌋): D ≤ a log_2 n + 1, τ ≤ √((D + 2) k n) + 1, so log_2 of the rank bound is τ(D + 1) log_2(2n + 1) ≤ C_a √(k n) (log n)^{5/2} + C_a (log n)², which is at most c n/(log n)^{5/2} if k ≤ c_a n/(log n)^{10}. By Proposition B′, log_2 L > c √n/(log n)^{7/4}, and log_2 L ≤ log_2(Λ + 1) + (D + 1) log_2 V gives the claim.
(ii) Suppose V ≤ 2^{n^ε}. With Λ = max(2, V − 1): D ≤ n^ε + 1, τ ≤ 2 n^{1/2+ε}, log_2 R ≤ C n^{1/2+2ε} log n and log_2 L ≤ (D + 2) log_2 V ≤ 2 n^{2ε} for large n. As 2ε < 1/2, both are inside the budget of Proposition B′, contradicting Theorem D. ∎

## 11. Lemmas ALG-k and ALG-k′: algebraization with rereads

Work over F_2. For a variable x_i define the F_2-linear operator Δ_i on F_2[x] by
  Δ_i Q = Q|_{x_i=0} + x_i · (Q|_{x_i=1} + Q|_{x_i=0}) + Q.   (M1)
On a monomial x_i^a m (m free of x_i): Δ_i(x_i^a m) = 0 if a ≤ 1, and = (x_i + x_i^a) m if a ≥ 2. Hence ψ_i := id + Δ_i replaces the exponent a ≥ 1 of x_i by 1; the ψ_i commute, do not change values on {0,1}^n, and ML := Π_{i=1}^{n} ψ_i maps every polynomial Q to the multilinear polynomial with the same values on {0,1}^n. Expanding,
  ML = Σ_{T ⊆ [n]} Δ_T,  Δ_T := Π_{i ∈ T} Δ_i.   (M2)
For a monomial x^a let Q(a) = {i : a_i ≥ 2}. Since Δ_i does not change the exponents of the other variables, Δ_T x^a = 0 unless T ⊆ Q(a).

Lemma ML. Let P = Σ_j M_j be a sum of monomials (repetitions allowed, no cancellation assumed) such that |Q(a)| ≤ k for the exponent vector a of each M_j, and let f be the function P defines on {0,1}^n. Then p_f = ML(P) = Σ_{|T| ≤ k} Δ_T P.

Proof. Linearity and the last observation, applied to each M_j. ∎

Lemma ALG-k′ (elementary; no premise).
 (1) If a syntactic (1,+k) parity branching program with S edges computes f, there is an arithmetic circuit over F_2 (gates + and ×) with at most (n + 1)^k 3^{k+1} (3S + 2) gates whose output is, as a formal polynomial, p_f.
 (2) If a {⊕,∧}-circuit with s gates satisfying (R_k) computes f, there is such a circuit with at most (n + 1)^k 3^{k+1} (s + n + 2) gates.
No bound on the number of times a variable may be reread is needed.

Proof. (1) Prune as in Lemma ALG and build the circuit for P = Σ_p Π_{e ∈ p} ℓ_e with g_0 ≤ 3S gates exactly as there; P agrees with f on {0,1}^n but need not be multilinear. Expanding each path product into monomials (choose 1 or x_i from each factor 1 + x_i), the exponent of x_i in any monomial is at most the number of times the path reads x_i; so every monomial of this expansion has |Q(a)| ≤ k, and Lemma ML applies. (2) The formal polynomial of the circuit is P = Σ_Θ Π (leaf labels); in the expansion of a parse tree, a variable can get exponent ≥ 2 only if it occurs at two or more literal leaves, so again |Q(a)| ≤ k by (R_k). As an arithmetic circuit it has g_0 ≤ s + n gates (at most n additions to form the inputs 1 + x_i).
Gate count. By (M1), from a circuit with g gates for Q one gets a circuit for Δ_i Q with 3g + 4 gates (three copies of the circuit, with x_i replaced by 0, by 1, or kept; substitution of a constant for an input is free). Iterating, Δ_T P for |T| = j ≤ k costs at most 3^j (g_0 + 2) − 2 gates. There are at most Σ_{j ≤ k} C(n, j) ≤ (n + 1)^k sets T, and adding the results costs fewer than (n + 1)^k further gates. Total: fewer than (n + 1)^k 3^k (g_0 + 2), which is below the stated bounds. ∎

Lemma ALG-k (the earlier form, with a reread bound; elementary; no premise). If in addition every s → t path reads every variable at most r times, the circuit in (1) can be built with at most (n + 1)^k (5 (r + 1)²)^k · 4S gates.

Proof. Instead of (M1) use truncated power series: for a circuit with g ≥ 1 gates computing Q of degree at most r in x_i, carry at every node the coefficients of x_i^0, …, x_i^r modulo x_i^{r+1} (an addition gate becomes r + 1 gates, a multiplication gate (r + 1)² gates; since reduction modulo x_i^{r+1} is a ring homomorphism the coefficients of the output are correct whatever the intermediate degrees), and assemble Δ_i Q = Σ_{j=2}^{r} (x_i + x_i^j) [x_i^j] Q with at most 4r further gates; this is at most 5 (r + 1)² g gates. The degree of P in each variable is at most r and is not increased by any Δ_{i′}. Iterate at most k times, sum over at most (n + 1)^k sets T. ∎

ALG-k′ supersedes ALG-k; both are recorded because the checked statement of Theorem W1 in its narrow form was derived with ALG-k.

Corollary P1-k (under ports(2) and Premise P1). For all sufficiently large N, a syntactic (1,+k) parity branching program with S edges computing ExactHC_N (n = N(N − 1) input bits) satisfies (n + 1)^k 3^{k+1} (3S + 2) > 2^{N^{ε(2)}}, and a {⊕,∧}-circuit with s gates satisfying (R_k) and computing ExactHC_N satisfies (n + 1)^k 3^{k+1} (s + n + 2) > 2^{N^{ε(2)}}.

Proof. Lemma ALG-k′, Corollary LOW-HC and P1. ∎

## 12. Theorem W1

Theorem W1. Assume Premise P1 and Premises P2. There are a constant ε_1 > 0 and an integer n_0 such that for all n ≥ n_0: every syntactic (1,+k) parity branching program with k ≤ n^{ε_1} that computes H_n has more than 2^{n^{ε_1}} vertices. The truth of ports(2) is not assumed. ε_1 and n_0 are non-effective: if ports(2) fails, any positive constant below 1/4 can serve as ε_1; if ports(2) holds, any positive constant below min(ε(2)/4, 1/4) (the proof below in fact allows min(ε(2)/2, 1/4) in that case).

Proof. Let G compute H_n with V ≤ 2^{n^{ε_1}} vertices and k ≤ n^{ε_1}. By Remark 0.5 we may assume S < (2n + 2) V². Substituting constants for b and for the unused bits of z relabels edges by constants; this preserves the syntactic (1,+k) property and does not increase V, S or k.

Case ports(2). Substitute b = 1 to get a program for ExactHC_N, N > √(n − 1) − 1. By Corollary P1-k, N^{ε(2)} < k log_2(n + 1) + (k + 1) log_2 3 + log_2(3S + 2) ≤ 2 n^{ε_1} + O(n^{ε_1} log n). For ε_1 < ε(2)/2 this fails for all large n.

Case ¬ports(2). Substitute b = 0 to get a program for g_{N′} on n′ = n(N′) ≥ n/2 bits (large n; see the proof of Theorem A). Fix ε′ with ε_1 < ε′ < 1/4. For large n, k ≤ n^{ε_1} ≤ (n′)^{ε′} and V ≤ 2^{n^{ε_1}} ≤ 2^{(n′)^{ε′}}, contradicting Corollary D1(ii) for n′ and ε′. (The constant edges created by the substitution are handled by step (0) of Theorem D.)

As in Theorem A, one of the two cases holds independently of n. ∎

Remark 12.1 (range of k; upper bounds). The theorem is for k up to a small power of n. It does not extend to k of order n: by constructions checked once (same-family check only), g_N has a syntactic (1,+k) parity branching program of polynomial size with k ≤ n/42, and ExactHC_N has one with k ≤ N and at most 2N³ edges. So neither half of H_n is hard for syntactic (1,+k) programs once k is that large, and the two-case form cannot hold beyond k of that order. Nothing is claimed for read-twice programs in general.

Remark 12.2 (assuming only [HC, Theorem 1.1]; quasi-polynomial). Lemma ALG-k′, Corollary LOW-HC and [HC, Theorem 1.1] give, with no hypothesis or case distinction on ports: a syntactic (1,+k) parity branching program with S edges for ExactHC_N satisfies (n + 1)^k 3^{k+1} (3S + 2) ≥ exp(c (log N)²/(log log N)²); for k ≤ c′ log N/(log log N)² this yields S ≥ exp(c″ (log N)²/(log log N)²). This is a quasi-polynomial bound, not of exponential type. (Check status: one same-family check and one cross-family check of the substitution.)

## 13. The circuit version: Theorems D-circ and W1-circ

### 13.1 Pieces and the splitting rule

Let Φ be a {⊕,∧}-circuit with s gates. An occurrence name is: a ∧ gate; a pair (⊕ gate, chosen side); or an input. A parse tree is a tree of occurrence names. The node of Φ underlying an occurrence name is called its node; Φ has at most s + 2n + 2 ≤ s′ := 3s + 2n + 2 nodes.

A piece is a partial parse tree: a finite rooted ordered tree labeled by names consistently with Φ, in which some leaves are holes. A hole carries a node of Φ (standing for an omitted subtree whose root is an occurrence of that node) and an identifier (a positive integer); distinct holes of a piece have distinct identifiers. The size of a piece is its number of literal leaves; holes and constant leaves count 0. vars(P) is the set of variables at the literal leaves of P and m(P) the product of the labels of its non-hole leaves. If h is a hole of P and P′ a piece whose root is an occurrence of the node of h, gluing P′ into h gives a piece; sizes add, and m multiplies.

Weights. For a piece P and a function ω from the holes of P to the nonnegative integers, W_ω(v) := (number of literal leaves of P in the subtree of v) + Σ_{holes h in the subtree of v} ω(h). At a node with two children, the heavy child with respect to ω is the one with the larger W_ω, the left one in case of a tie; at a node with one child it is that child. A root-to-node path is ω-heavy if each of its nodes except the last is followed by its heavy child.

Splitting rule. Let P have size σ ≥ 2. With ω = 0, follow heavy children from the root until the first node u with W_0(u) ≤ 2σ/3. Then σ/3 < W_0(u) ≤ 2σ/3: the root has weight σ > 2σ/3, a node with one child has the weight of its child, and the heavy child of a two-child node of weight > 2σ/3 has weight > σ/3. In particular u is not the root, not a hole and not a constant leaf. Write name(u) for the node of Φ underlying u. Let a = W_0(u), let H be the set of identifiers of holes below u, P↓ the subtree at u (a piece of size a whose root is an occurrence of name(u), with holes H), and P↑ the piece obtained from P by replacing the subtree at u with a new hole h_u carrying the node name(u) (size σ − a ∈ [σ/3, 2σ/3)). We write Split(P) = (name(u), a, H).

Constraints. A descent constraint on a piece R is a triple κ = (ω, ϑ, h*) with ω a weight function on the holes of R, ϑ a real number and h* a hole of R. R satisfies κ if the path from the root of R to h* is ω-heavy and W_ω(v) > ϑ for every node v of this path other than h*.

Lemma S1 (the splitting rule is a constraint on the upper piece). Let P have size σ ≥ 2 and let u be a non-root node of P that is not a hole, with a, H, P↑, P↓ as above. Then Split(P) = (name(u), a, H) with cut node u if and only if a ≤ 2σ/3 and P↑ satisfies (ω_u, 2σ/3, h_u), where ω_u(h_u) = a and ω_u = 0 on the other holes.
Proof. For every node v of P↑, W_{ω_u} computed in P↑ equals W_0 computed in P (the hole h_u stands for a subtree with a literal leaves). The rule stops at u exactly when the root-to-u path is heavy, all nodes strictly above u have weight > 2σ/3, and u has weight ≤ 2σ/3. ∎

Lemma S2 (constraints split). Let R be a piece, u a non-root, non-hole node of R, and R↑, R↓, h_u, a, H as above. Let κ = (ω, ϑ, h*) be a constraint on R and define ω↑ on the holes of R↑ by ω↑ = ω on the old holes and ω↑(h_u) = a + Σ_{h ∈ H} ω(h).
 - If h* ∉ H: R satisfies κ if and only if R↑ satisfies (ω↑, ϑ, h*).
 - If h* ∈ H: R satisfies κ if and only if R↑ satisfies (ω↑, ϑ, h_u) and R↓ satisfies (ω|_H, ϑ, h*).
Proof. W_{ω↑} in R↑ agrees with W_ω in R at every node of R↑ (with h_u in place of u), and W_{ω|_H} in R↓ agrees with W_ω in R at every node of R↓. If h* is not below u, the root-to-h* path and the children of its nodes lie in R↑. If h* is below u, the path is the concatenation of the root-to-u path (conditions at nodes strictly above u; these are conditions on R↑ with exit h_u) and the u-to-h* path (conditions at u and below; these are conditions on R↓). ∎

Types. A type is a tuple (root node of Φ, a finite set of holes given by nodes and identifiers, a size, a finite set of constraints). 𝓕(type) is the set of all pieces whose root is an occurrence of this node, with exactly these holes, this size, satisfying all the constraints. 𝓕(𝔱) is finite. A weight function of a constraint is defined on all holes of the type; ω_u is 0 on every hole other than h_u. The root of a member of 𝓕(𝔱) may be any occurrence name of the root node (for a ⊕ gate: either side). By Lemmas S1 and S2: for a type 𝔱 with size σ ≥ 2 and a triple λ = (ν, a, H), the map P ↦ (P↑, P↓) is a bijection
  {P ∈ 𝓕(𝔱) : Split(P) = λ} → 𝓕(𝔱↑) × 𝓕(𝔱↓),   (13.1)
with inverse given by gluing, where 𝔱↑ and 𝔱↓ are the types determined by 𝔱, λ and the identifier of the new hole: 𝔱↑ has the root of 𝔱, the holes of 𝔱 outside H together with the new hole, size σ − a, the constraint (ω_u, 2σ/3, h_u) and the transformed constraints of 𝔱; 𝔱↓ has root node ν, holes H, size a, and the constraints of 𝔱 with exit in H, restricted. (If a > 2σ/3 or a ≤ σ/3, or if H is not a set of holes of 𝔱, the left side is empty; such λ are discarded. For the remaining λ the proof is: the forward map lands in the product by Lemmas S1 and S2; conversely, gluing R↓ into the new hole of R↑ gives a piece P with the root, holes and size of 𝔱, the gluing point is neither the root nor a hole because both parts have positive size, the rule stops there by Lemma S1, and P satisfies the constraints of 𝔱 by Lemma S2.)

### 13.2 Theorem D-circ

Theorem D-circ (elementary; no premise). Let n ≥ 3 and let Φ be a {⊕,∧}-circuit with s gates satisfying (C_k), of syntactic degree at most Λ, Λ ≥ 2. Put D = ⌈log_{3/2} Λ⌉, τ = max(1, ⌈√((D + 2) k n)⌉), s′ = 3s + 2n + 2. Then the truth table of f_Φ is, over F_2, a sum of at most
  L ≤ (Λ + 1) (s′ Λ 2^D)^D
terms, each of rank at most (2n + 1)^{τ(D+1)} on its own balanced cut of [n].

Proof. A class is given by a number j ∈ {0, …, Λ} and a history (λ_1, …, λ_T), T ≤ D; it comes with types 𝔱_0, …, 𝔱_T such that the class, as a set of parse trees of the output with j literal leaves, is in bijection with Π_i 𝓕(𝔱_i) by cutting, the inverse being gluing. We define classes recursively.
- Start: for each j, the class with empty history consists of all parse trees of the output with exactly j literal leaves; it has one type (output node, no holes, size j, no constraints).
- Step: let a class with types 𝔱_0, …, 𝔱_T be given. If some 𝓕(𝔱_i) is empty the class is empty and is discarded. Otherwise the families 𝓕(𝔱_i), with vars and m as in 13.1, satisfy (X) of Section 10.1: for P ∈ 𝓕(𝔱_i), P′ ∈ 𝓕(𝔱_{i′}), i ≠ i′, pick members of the other families and glue everything into a parse tree Θ; P and P′ are the pieces of Θ at two cut nodes u, u′. If u′ is a descendant of u, the leaves of P′ lie in Θ_{u′} and those of P outside Θ_{u′}; otherwise (neither below the other, or u below u′, symmetric) the leaves of P lie in Θ_u and those of P′ outside. In both cases (C_k) gives |vars(P) ∩ vars(P′)| ≤ k. If T ≤ D, Lemma BELT(e) applies: at most one family is bad. If none is bad, the class is final. If 𝓕(𝔱_i) is bad, its size σ exceeds τ ≥ 1 by Lemma BELT(d), so σ ≥ 2; replace the class by the classes with histories (λ_1, …, λ_T, λ), one for each triple λ = (ν, a, H), with 𝔱_i replaced by 𝔱_i↑ and 𝔱_i↓ according to (13.1) (the new hole gets identifier T + 1). By (13.1) these classes partition the old class and each is again a product of its families. The index i of the split type is determined by the types, hence by the history.
- Termination and count. The other families are unchanged by a step, so they are not bad afterwards; a bad family after the step is one of the two new ones, of size at most 2σ/3. After t steps a bad family has size at most (2/3)^t Λ; for t = D this is at most 1 ≤ τ, so it is not bad. Hence T ≤ D throughout, final classes have at most D + 1 families, and every piece has at most D holes. In each step there are at most s′ choices of ν, at most Λ of a and at most 2^D of H. So there are at most (Λ + 1)(s′ Λ 2^D)^D final classes.
- Terms. The parse trees of the output are partitioned into the final classes. For a final class, Σ_{Θ in the class} m(Θ) = Π_i F_i with F_i = Σ_{P ∈ 𝓕(𝔱_i)} m(P), by the product structure. Since f_Φ = Σ_Θ m(Θ), f_Φ is the sum of these terms, and Lemma BELT(f) bounds the rank of each on a balanced cut. ∎

Remark 13.3. For a parity branching program viewed as a circuit (every ∧ has a literal as one child) the proof specializes to a variant of Theorem D with pieces instead of intervals. Condition (C_k) is what the proof uses; it is weaker than (R_k).

Corollary D1-circ (under ¬ports(2); premises of Proposition B). For every constant a ≥ 0 there are c_a, c′_a > 0 such that for large even N, n = n(N): a {⊕,∧}-circuit with s gates satisfying (C_k), of syntactic degree at most n^a, that computes g_N on {0,1}^n, with k ≤ c_a n/(log n)^{10}, has log_2 s > c′_a √n/(log n)^{11/4}.
Proof. As Corollary D1(i), with log_2 L ≤ log_2(Λ + 1) + D (log_2 s′ + log_2 Λ + D) and D = O(a log n). ∎

### 13.3 Theorem W1-circ

Theorem W1-circ. Assume Premise P1 and Premises P2. There are a constant ε_1 > 0 and an integer n_0 such that for all n ≥ n_0 the following holds. Let Φ be a {⊕,∧}-circuit that computes H_n on {0,1}^n and such that
 (1) in every parse tree of the output at most k ≤ n^{ε_1} variables occur at two or more literal leaves (condition (R_k)), and
 (2) every parse tree of the output has at most 2^{n^{ε_1}} literal leaves (syntactic degree at most 2^{n^{ε_1}}, Definition 0.10).
Then Φ has more than 2^{n^{ε_1}} gates. The truth of ports(2) is not assumed. ε_1 and n_0 are non-effective: if ports(2) fails, any positive constant below 1/4 can serve as ε_1; if it holds, any positive constant below min(ε(2)/2, 1/4).

Proof. Let Φ have s ≤ 2^{n^{ε_1}} gates. Substituting constants for b and the unused bits of z turns literal leaves into constant leaves; this does not increase s, preserves (R_k), hence (C_k), and does not increase the syntactic degree.
Case ports(2). With b = 1, Corollary P1-k gives N^{ε(2)} < k log_2(n + 1) + (k + 1) log_2 3 + log_2(s + n + 2) = O(n^{ε_1} log n), false for large n if ε_1 < ε(2)/2 (recall N > √(n − 1) − 1). Hypothesis (2) is not used in this case; hypothesis (1) is.
Case ¬ports(2). With b = 0 we get a circuit for g_{N′} on n′ ≥ n/2 bits satisfying (C_k) with Λ ≤ 2^{n^{ε_1}}. Then D ≤ 2 n^{ε_1} + 1, τ ≤ 3 n^{1/2+ε_1}, and Theorem D-circ gives log_2 R ≤ C n^{1/2+2ε_1} log n and log_2 L ≤ n^{ε_1} + 1 + D (log_2 s′ + n^{ε_1} + D) ≤ 9 n^{2ε_1} for large n. For ε_1 < 1/4 (and after passing from n to n′ ≥ n/2 as in Theorem W1) both are inside the budget of Proposition B′: contradiction. Hypothesis (2) is used here: D is proportional to the logarithm of the syntactic degree. ∎

Remark 13.5 (what the model contains). k = 0: syntactically multilinear {⊕,∧}-circuits (Theorem A(ii), which has no degree hypothesis and a better exponent). Syntactic (1,+k) parity branching programs are the special case of Theorem W1.

Remark 13.6 (the degree hypothesis must be syntactic). Take a variable x_1 and gates y_0 = x_1, y_{i+1} = y_i ∧ y_i for i < s − 2, and output (y_{s−2} ⊕ y_{s−2}) ⊕ Φ_0. Every parse tree rereads at most the one variable x_1 beyond those of Φ_0, the two copies of y_{s−2} cancel in the output polynomial, so the degree of the output polynomial is that of Φ_0, but some parse trees have 2^{s−2} literal leaves. With "degree of the output polynomial" in place of (2), the quantity D in Theorem D-circ is not controlled and the proof of the ¬ports(2) case fails already for k = 1. We do not know whether the statement itself fails; it is simply not proved, and must not be written, without (2) in the syntactic sense.

Remark 13.7. Theorem W1-circ must also not be written with (C_k) in place of (R_k): the ports(2) case uses Lemma ALG-k′, which needs (R_k). Under (C_k) alone only the ¬ports(2) side (Corollary D1-circ) is available.

## 14. Scope and limits

Every item here is part of the statements above and must accompany any citation of them.

Premises.
1. Theorems A, W1 and W1-circ assume Premise P1 ([HC, Theorem 12.2], a statement of [HC] that is not formalized and whose proof we did not read) and Premises P2 (the statements (H1)–(H7), (H9) of [HC]; the body of two proofs of [HC]: Section 10.3 except the display (10.3) and the second half of its justification, and the paragraph "From exterior sectors to ordinary powers" in the proof of Theorem 11.2; and, through these, [HC, Proposition 9.2, Lemma 9.1, Lemma 7.2], which no checker verified; and, outside [HC], the variance inequality and the contraction property of barycenters in Hadamard spaces and the inequalities of Markov, Bernstein and Hoeffding). They are consequences of [HC]; without naming these premises they must not be called free of assumptions.
2. Propositions B, B′, Corollaries F, D1, D1-circ assume ¬ports(2) and Premises P2. Whether ports(2) holds is open; nothing here decides it.
3. The proofs of [HC, Theorem 6.1] and [HC, Lemma 7.2] were not read by any checker.
4. Lemma Q1 is stated over an infinite algebraically closed field only.

Models.
5. "Syntactic" cannot be dropped anywhere: the conditions quantify over all paths (all parse trees), including those consistent with no input. For semantic (weakly) read-once parity branching programs the statements are not claimed and are expected to be false: ExactHC_N has such a program with O(N³) edges (constructed and checked for small N by our checkers), and the proofs of Lemma R1 and Lemma ALG fail for it.
6. Nothing is claimed for general Boolean circuits, for general parity branching programs, for read-k programs with k ≥ 2 (in particular read-twice), for semantically multilinear circuits, or for syntactic (1,+k) programs with k of order n/polylog(n) or larger. For k ≥ max(N, N′r′/2) (r′ = ⌈log_2(N′/2)⌉) polynomial-size syntactic (1,+k) programs for both halves of H_n exist (Remark 12.1).
7. Theorem W1-circ needs both the per-parse-tree reread count (R_k) and the bound on the syntactic degree (number of literal leaves of every parse tree). Neither can be replaced by (C_k) alone or by the degree of the output polynomial (Remarks 13.6, 13.7).
8. Corollaries D1(i) and D1-circ (the range k ≤ c n/(log n)^{10} under ¬ports(2)) require polynomially bounded path length, respectively syntactic degree. Without it the range is k ≤ n^ε, ε < 1/4.
9. Theorem D and Theorem D-circ give a different cut for each term, not a common cut.

Functions and constants.
10. H_n bundles two functions, ExactHC_N and g_{N′}, by a selector bit. The lower bound comes from one half or the other depending on ports(2). It is not a bound for one of these functions that holds in both cases: for ExactHC_N we have, when ports(2) fails, only the quasi-polynomial bound of Remark 9.5, and for g_{N′} we have nothing when ports(2) holds.
11. ε_0, ε_1 and n_0 are non-effective. The bounds have the form 2^{n^{ε}} with ε < 1/2 (Theorem A) or ε < 1/4 (Theorems W1, W1-circ); they are not exponential in a constant multiple of n.
12. Propositions B and B′ exclude only: exact sums over fields of characteristic 2 (and Zariski closures over the algebraic closure), with balanced cuts in the stated sense, with (L, R) inside the stated budgets. Not excluded: (L, R) outside the budgets; cuts with a side smaller than the stated balance; sums over fields of odd characteristic, or over characteristic 0 (for characteristic 0, exact sums all of whose terms have entries in Z_(2) are excluded by reduction mod 2, but not closures and not sums with denominators divisible by 2); decompositions chosen depending on the function in ways not of the form Σ(Ξ; L, R); the case that ports(2) holds; approximate decompositions that may err on a fraction of inputs (E_N and g_N have exponentially small density of ones, so the zero tensor approximates them).

Position.
13. Quasi-polynomial lower bounds for syntactic read-once parity branching programs for ExactHC_N already follow from [HC, Theorem 1.1] alone (Remark 9.5), (and, by the same two lemmas, from any superpolynomial lower bound for general arithmetic circuits computing HC_N over F_2); what Theorem A adds under P1 and P2 is the step to 2^{n^{ε_0}}.
14. Literature. Jukna's book (Boolean Function Complexity, 2012) poses as Research Problem 16.14 the task of proving an exponential lower bound for read-once parity branching programs (we verified the wording in the author's online draft, not in the published version). The most recent source we found that describes superpolynomial bounds for this model as open is Volk, arXiv:2607.05944 (July 2026), which proves Ω(n²/log² n). In our search up to 2026-11-28 (arXiv listings and API, the ECCC 2026 list, OpenAlex, the Zenodo API, the public repositories accompanying [HC] and the VP ≠ VNP release, Jukna's and Volk's web pages, and four web search queries; citing-paper lists on Google Scholar and social media were not searched) we found no earlier statement of an exponential-type lower bound for syntactic read-once parity branching programs without obliviousness or graph-driven restrictions, or for syntactically multilinear ABPs. [HC] and its companion papers do not mention these models. Theorem A(i) has the shape of the syntactic version of Jukna's problem, conditional on P1 and P2 and with a bound of type 2^{n^{ε_0}}; we do not claim to have solved that problem, and whether "exponential" there may be read as this type is not for us to decide. For the (1,+k) parity model and for the circuit model of Section 13 we have not surveyed the literature at all.

Check status. See STATEMENTS.md for which checker read what. Corrections made by the cross-family checks were adopted in their narrowing direction and were not themselves re-checked by a same-family check.
