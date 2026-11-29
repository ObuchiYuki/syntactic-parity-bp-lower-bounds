# Statement list

References are to PROOF.md. [HC] = OpenAI, "Circuit lower bounds for Hamiltonian cycle and the permanent" (2026-11-24). All results are consequences of [HC] plus elementary lemmas; none is presented as a new theorem in its own right.

Premise names.
- P1 = [HC, Theorem 12.2], the HC_N part, at χ = 2, as a statement (not formalized; proof not read by us), with the definitions of L^{[D]}_F ([HC, Section 1]) and of ports ([HC, Section 2.2, last paragraph]). Used over F_2 only.
- P2, statements: [HC] Section 2.1 and Lemma 2.1; Section 2.2 (X_χ; its closure properties, needed to apply Theorem 6.1 to X_χ); Section 2.3; Lemma 2.2; Theorem 6.1; Theorem 7.1 (with the definitions preceding it); Section 8 up to the star bound; Section 9.3 (pair laws and pushforwards, Proposition 9.3, the paragraphs on completion and site flags); Section 9.4 (two-flag addition, insertion sums, Lemma 9.4); (10.1); Section 10.2 (logistic law, (10.2)); Lemma 11.1 with (11.1)–(11.3).
- P2, proof bodies: [HC, Section 10.3] (all of it except the display (10.3), the last three sentences of its justification and the final count); [HC, proof of Theorem 11.2], paragraph "From exterior sectors to ordinary powers".
- Entering through the above, not verified by anyone: [HC] Lemma 7.2, Proposition 9.2, Lemma 9.1, the proofs of Theorems 6.1 and 12.2 (Part II), and the cited facts from [HC]'s reference [44].
- Outside [HC]: barycenter variance inequality and barycenter contraction in Hadamard spaces; Markov, Bernstein, Hoeffding.
- T1 = [HC, Theorem 1.1], for Remarks 9.5 and 12.2 only.
- ports(2) / ¬ports(2): "characteristic 2 has ports" in the sense of [HC, Section 2.2]; undecided.

Check legend. "S" = an independent check by a model of the same family as the author, reading as an adversary; "X" = a check by a model of a different family. Counts are per statement. Corrections introduced by X checks were adopted in the narrowing direction and were not re-checked by an S check. The English text of PROOF.md is a new write-up assembled from the checked notes; it was checked once, adversarially, by a model of the same family as its author (all elementary proofs re-derived by hand, Lemma Q1 and Proposition B compared with [HC]; no computation run), and that check's corrections are applied. No human has reviewed any of it.

## A. Statements that depend on [HC]

1. Lemma Q1 (Section 2). Over an infinite algebraically closed field, for unit sites with barycenter at the tip of a complete Hadamard cone with homogeneous spectral prices, N even, M ≥ 100 log N, independent uniform biases in [−M, M]: with probability ≥ 3/4 some (N/2) × N Vandermonde matrix has star deficit in [0, C_0 M log² N].
 - Hypotheses: (H5), (H6), (H7), and the proof (H8) of [HC, Theorem 8.1] with the display (10.3), the second half of its justification and the final count replaced; two standard facts about barycenters in Hadamard spaces. No hypothesis on ports.
 - Checked: S 2, X 1 (line-by-line against [HC] Sections 9.2–9.4, 10.3). The X check added "infinite algebraically closed field".
 - Lean: not without formalizing [HC] Sections 8–10.

2. Proposition B (Section 3). ¬ports(2) ⇒ for large even N, E_N ∉ Σ(Ξ^occ_N; L, R), even after closure, over any field of characteristic 2, if log_2 L ≤ c√N/(log N)^{5/4} and log_2 R ≤ cN/(log N)^{3/2}.
 - Hypotheses: ¬ports(2); P2; Lemma Q1.
 - Checked: S 2, X 1. The bit-cut family Ξ^occ_N with conditions (E3) and "k_j < N/2", and the treatment of closures by finite unions, are from the X check.
 - Lean: no.

3. Proposition B′ (Section 4). ¬ports(2) ⇒ for large even N, g_N ∉ Σ(Ξ^bal_n; L, R), even after closure, over any field of characteristic 2, if log_2 L ≤ c√n/(log n)^{7/4} and log_2 R ≤ cn/(log n)^{5/2}.
 - Hypotheses: Proposition B.
 - Checked: S 2, X 1.
 - Lean: the reduction B ⇒ B′ (random choice of one occupancy bit per slot, Hoeffding, union bound) is elementary but probabilistic; low priority.

4. Corollary F (Section 5). ¬ports(2) ⇒ syntactic ⊕BP1 for g_N: edges > 2^{c√n/(log n)^{7/4}}; for E_N: edges > 2^{c√N/(log N)^{5/4}}; vertex versions with c/2.
 - Hypotheses: Propositions B, B′; Lemma R1 (item 12).
 - Checked: X 1 (which wrote the rigorous reduction and tested it on 120 random programs, 0 mismatches); S 1 re-read of Lemma R1.

5. Theorem A (Section 9). Under P1 and P2 there are non-effective ε_0 > 0, n_0 with: for n ≥ n_0, (i) syntactic ⊕BP1 for H_n needs > 2^{n^{ε_0}} edges; (ii) syntactically multilinear circuits over F_2 computing p_{H_n} need > 2^{n^{ε_0}} gates; (iii) syntactically multilinear ABPs over F_2 need > 2^{n^{ε_0}} edges.
 - Hypotheses: P1; P2 (through Propositions B′ and Corollary F); Lemmas ALG, LOW, SMC, R1 (items 12–15). ports(2) is not assumed.
 - Checked: S 1, X 1. The X check fixed: pruning in Lemma ALG; literal inputs cost ≤ n extra gates; (iii) is a bijection, not an O(1) simulation; the exponent in the edge remark.
 - (ii) is stated over F_2 only: extending it to every field of characteristic 2 with a common n_0 would need the threshold in [HC, Theorem 12.2] to be uniform over fields, which its wording does not state.

6. Remark 9.4 (edge: t exempt variables). Size ≥ 2^{n^{ε_0} − t − O(log n)}.
 - Hypotheses: as Theorem A.
 - Checked: S 1; exponent correction by X 1; the wider formulation of the X check was not separately checked.

7. Remark 9.5 and Remark 12.2 (quasi-polynomial, assuming only T1). 3S ≥ exp(c(log N)²/(log log N)²) for syntactic ⊕BP1 computing ExactHC_N; with rereads, (n + 1)^k 3^{k+1}(3S + 2) ≥ the same.
 - Hypotheses: T1; Lemmas ALG, LOW, ALG-k′.
 - Checked: S 1, X 1. The wording of [HC, Theorem 1.1] was compared with the PDF by the X check.

8. Corollary D1 (Section 10). ¬ports(2) ⇒ syntactic (1,+k) parity programs for g_N: (i) path length ≤ n^a and k ≤ c_a n/(log n)^{10} ⇒ V > 2^{c′_a√n/(log n)^{11/4}}; (ii) k ≤ n^ε, ε < 1/4 ⇒ V > 2^{n^ε}.
 - Hypotheses: Proposition B′; Theorem D (item 16).
 - Checked: S 1, X 1.

9. Corollary P1-k (Section 11). ports(2) and P1 ⇒ (n + 1)^k 3^{k+1}(3S + 2) > 2^{N^{ε(2)}} for syntactic (1,+k) programs computing ExactHC_N; circuit version with s + n + 2.
 - Hypotheses: P1, ports(2); Lemmas ALG-k′, LOW.
 - Checked: S 1, X 1 (the S check verified the form with Lemma ALG-k and the factor (c_0(r + 1)²)^k · 4S).

10. Theorem W1 (Section 12). Under P1 and P2: non-effective ε_1, n_0; for n ≥ n_0 and k ≤ n^{ε_1}, syntactic (1,+k) parity programs for H_n have > 2^{n^{ε_1}} vertices.
 - Hypotheses: P1; P2; Corollaries D1(ii), P1-k.
 - Checked: S 1, X 1. Narrow range for ε_1 (min(ε(2)/4, 1/4)) is the S-checked one; the range min(ε(2)/2, 1/4) via ALG-k′ is from the X check.

11. Theorem W1-circ and Corollary D1-circ (Section 13). Under P1 and P2: {⊕,∧}-circuits computing H_n with (R_k), k ≤ n^{ε_1}, and syntactic degree ≤ 2^{n^{ε_1}} have > 2^{n^{ε_1}} gates.
 - Hypotheses: P1; P2; Theorem D-circ (item 18); Lemma ALG-k′(2).
 - Checked: S 1, X 1. The X check found that "formal degree" must mean syntactic degree (number of literal leaves of every parse tree); this correction is mandatory.

## B. Elementary statements (no premise, finite, candidates for Lean)

Common definitions for formalization.

- Variables: Fin n. Assignment: Fin n → Bool (or ZMod 2).
- Label: inductive Label n | const (c : Bool) | lit (i : Fin n) (positive : Bool). eval (const c) a = c; eval (lit i true) a = a i; eval (lit i false) a = !(a i). reads (lit i _) = some i; reads (const _) = none.
- Parity branching program: structure with V : Type (Fintype, DecidableEq), E : Type (Fintype) (a multigraph: edges are their own type), src dst : E → V, lab : E → Label n, s t : V, and a rank : V → ℕ with rank (src e) < rank (dst e) for all e (acyclicity).
- Path from u to v: a list of edges e_1, …, e_j with src e_1 = u, dst e_i = src e_{i+1}, dst e_j = v (the empty list when u = v). By acyclicity the set Paths u v is finite.
- Acceptance: f_G a = (card {p ∈ Paths s t | ∀ e ∈ p, eval (lab e) a = true}) mod 2, as an element of ZMod 2.
- count p i = number of e ∈ p with reads (lab e) = some i.
- Syntactic read-once: ∀ p ∈ Paths s t, ∀ i, count p i ≤ 1. (All paths, with no consistency condition.)
- Syntactic (1,+k): ∀ p ∈ Paths s t, card {i | 2 ≤ count p i} ≤ k.
- Size: S = card E; V = card V.
- Arithmetic circuit over a commutative ring R (here ZMod 2 or a field): a straight-line program, i.e. a list of instructions, instruction j being add (x, y) or mul (x, y) (and sub), where x, y are either inputs (var i | const r) or indices of earlier instructions. Size = length of the list. Semantics: MvPolynomial (Fin n) R, formal polynomials. The output is the last instruction (or an input, for size 0).
- Multilinear representation: anf f = Σ_{a : Fin n → Bool} f(a) · Π_i (if a i then X_i else 1 − X_i) ∈ MvPolynomial (Fin n) R; equivalently the unique polynomial with all exponents ≤ 1 agreeing with f on Boolean points.
- Syntactic multilinearity: with supp j ⊆ Fin n defined recursively (supp (var i) = {i}, supp (const) = ∅, supp of a gate = union of the supports of its arguments), require Disjoint (supp x) (supp y) at every mul (x, y).
- Rank-one-sum decomposition: for F : (Fin n → Bool) → R, a decomposition with L terms and cuts A : Fin L → Finset (Fin n) is a pair of families g, h : Fin L → (Fin n → Bool) → R such that g λ depends only on coordinates in A λ, h λ only on coordinates outside A λ, and ∀ a, F a = Σ_λ g λ a · h λ a.

12. Lemma R1 (Section 5).
 - Statement to prove: for a syntactic read-once program G with S = card E, any W : Finset (Fin n) and m with 1 ≤ m ≤ card W, there are L ≤ max(1, S) and a rank-one-sum decomposition of f_G over ZMod 2 with cuts A λ such that card (A λ ∩ W) = m for all λ.
 - Corollary shape: W = univ, m = ⌊n/2⌋, n ≥ 4 ⇒ 3 · card (A λ) ≥ n and 3 · (n − card (A λ)) ≥ n.
 - Optional vertex version: at most (card V)²/4 terms, each a sum of two products on its cut.
 - Checked: X 1 (author of the rigorous form; 120 random programs, n = 8, 10, 12, 0 mismatches), S 1 re-read.
 - Lean: recommended. Purely combinatorial (reachability, monotone potential, unique crossing edge).

13. Lemma ALG (Section 6).
 - Statement: for a syntactic read-once program with S edges there is a straight-line program over ZMod 2 using only add and mul, of length ≤ 3 · S, whose output polynomial equals anf f_G.
 - Checked: S 1, X 1 (150 + further random programs, 0 mismatches; boundary cases s = t, t unreachable, label 0, parallel edges by the X check).
 - Lean: recommended. Needs: path-sum polynomial by recursion over the rank, multilinearity from the read-once condition, uniqueness of the multilinear representation.

14. Lemma LOW and Corollary LOW-HC (Section 7).
 - Statement: if f a = 0 whenever card {i | a i} < N, then every monomial of anf f has degree ≥ N and the degree-N homogeneous component of anf f is Σ_{S, card S = N, f(1_S) = 1} Π_{i ∈ S} X_i. For ExactHC_N (N ≥ 2, variables indexed by ordered pairs i ≠ j) this component is HC_N = Σ over N-cycles π of Π_i X_{i,π(i)}.
 - Checked: S 1, X 1 (verified for N = 3, 4, 5 by computation).
 - Lean: recommended; short (Möbius inversion on the Boolean lattice).

15. Lemma SMC (Section 8).
 - Statement: n ≥ 3; for a syntactically multilinear straight-line program of length s over a field (or commutative ring) R with output polynomial f, there are L ≤ s + 1, sets A λ with n ≤ 3 · card (A λ) and 3 · card (A λ) ≤ 2n, and polynomials g λ (variables in A λ), h λ (variables outside A λ) with f = Σ_λ g λ · h λ.
 - Checked: S 1 (stated for n ≥ 6), X 1 (n ≥ 3; 200 random circuits including fan-out ≥ 2, 0 violations).
 - Lean: recommended. Induction on s; the key step is "the polynomial is affine in the value of a gate v, with coefficient free of the variables of v".

16. Lemma BELT and Theorem D (Section 10).
 - Statement of Theorem D: n ≥ 3; G syntactic (1,+k) with V vertices; Λ ≥ 2 a bound on the number of literal edges of every s → t path; D = ⌈log_2 Λ⌉; τ = max(1, ⌈√((D + 2)kn)⌉). Then f_G = Σ_{λ < L} T_λ over ZMod 2 with L ≤ (Λ + 1) · V^{D+1}, and for each λ a set Left_λ with n ≤ 3 · card Left_λ ≤ 2n such that the 2^{|Left|} × 2^{|Right|} matrix of T_λ has rank ≤ (2n + 1)^{τ(D+1)} (equivalently T_λ is a sum of at most that many products).
 - Checked: S 1, X 1. Computations: each step on random programs with n ≤ 12 and hand-built instances with n up to 480 on supports only; the regime "k ≥ 1, the theorem's τ, two nonempty belts" does not occur for n ≤ 12 and rests on the written proof.
 - Lean: possible, medium effort (the recursion on chains and the counting). Lemma BELT alone is a clean finite statement and a good first target.

17. Lemma ML, Lemma ALG-k′, Lemma ALG-k (Section 11).
 - Statement (ALG-k′, programs): for a syntactic (1,+k) program with S edges there is a straight-line program over ZMod 2 of length ≤ (n + 1)^k · 3^{k+1} · (3S + 2) with output anf f_G. (Circuits: ≤ (n + 1)^k · 3^{k+1} · (s + n + 2) under (R_k).) The proof in fact gives 3^k.
 - Core identity: for Δ_i Q = Q[x_i ↦ 0] + X_i · (Q[x_i ↦ 1] + Q[x_i ↦ 0]) + Q over ZMod 2, Δ_i (X_i^a · m) = 0 for a ≤ 1 and (X_i + X_i^a) · m for a ≥ 2; and Π_i (1 + Δ_i) = Σ_T Π_{i ∈ T} Δ_i.
 - Checked: S 1, X 1 (the X check built the circuits gate by gate for 40 random programs and compared with the Möbius transform; c_0 = 5 suffices in ALG-k).
 - Lean: recommended after items 12–15; algebraic and short.

18. Theorem D-circ (Section 13).
 - Statement: n ≥ 3; Φ a {⊕,∧}-circuit with s gates satisfying (C_k), every parse tree with ≤ Λ literal leaves, Λ ≥ 2; D = ⌈log_{3/2} Λ⌉, τ as above, s′ = 3s + 2n + 2. Then f_Φ is a sum of L ≤ (Λ + 1)(s′Λ2^D)^D terms, each of rank ≤ (2n + 1)^{τ(D+1)} on its own balanced cut.
 - Checked: S 1 (who supplied the argument for the product structure of classes), X 1 (630 product checks on random circuits, 0 violations). Computations cover the product structure to refinement depth 6, not the full theorem at the theorem's τ.
 - The proof of the product structure in PROOF.md (Lemmas S1, S2, types) is a reformulation written for this note; it was read in full and re-derived by the one same-family check of the English text, and by nobody else.
 - Lean: possible but the heaviest item; not recommended as a first target.

19. Definition of H_n and Lemma 0.11 (H_n in P, in fact logspace).
 - Checked: S 1, X 1 (the X check fixed the threshold n ≥ 165 and the ratio n(N′ + 2)/n(N′) → 1).
 - Lean: the functions E_N, g_N, ExactHC_N, H_n can be defined as computable Boolean functions; "in P" needs a formalized machine model and is not recommended.

20. Remark 12.1 (upper bounds: g_N with k ≤ n/42, ExactHC_N with k ≤ N, both polynomial size).
 - Checked: S 1 only (small cases by computation). Not reproduced with proof in PROOF.md; cited as a limit.

## C. Dependency summary

- Theorem A ⇐ P1 + [LOW-HC + ALG] (case ports(2)); P2 + Q1 + B + B′ + [R1 or SMC] (case ¬ports(2)).
- Theorem W1 ⇐ P1 + [LOW-HC + ALG-k′]; P2 + B′ + Theorem D.
- Theorem W1-circ ⇐ P1 + [LOW-HC + ALG-k′(2)]; P2 + B′ + Theorem D-circ.
- Items 12–18 are independent of [HC].
