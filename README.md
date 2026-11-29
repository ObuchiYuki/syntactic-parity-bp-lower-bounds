# Syntactic Read-Once Parity Branching Programs: Lower Bounds Conditional on OpenAI's Hamiltonian-Cycle Theorems

**Assume the statements of OpenAI's paper *Circuit lower bounds for Hamiltonian cycle and the permanent* (2026-11-24). Then there is an explicit family $H_n\in\mathsf P$ for which every syntactic read-once parity branching program, and every syntactically multilinear circuit or ABP over $\mathbb F_2$, has size greater than $2^{n^{\varepsilon_0}}$.**

[![verify](https://github.com/ObuchiYuki/syntactic-parity-bp-lower-bounds/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/syntactic-parity-bp-lower-bounds/actions/workflows/verify.yml)
[![lean](https://github.com/ObuchiYuki/syntactic-parity-bp-lower-bounds/actions/workflows/lean.yml/badge.svg)](https://github.com/ObuchiYuki/syntactic-parity-bp-lower-bounds/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24650586.svg)](https://doi.org/10.5281/zenodo.24650586)

**Author:** Yuki Obuchi  
**First published:** 2026-11-29  
**DOI:** [10.5281/zenodo.24650586](https://doi.org/10.5281/zenodo.24650586) (all versions; per-version DOIs are listed on Zenodo)  
**Status:** research note (not peer-reviewed). Conditional on the statements of OpenAI's paper listed under [Premises](#premises). The elementary lemmas that do not depend on that paper are machine-checked in Lean 4 ([lean/](lean/)).

## What this is

OpenAI's paper [HC] (*Circuit lower bounds for Hamiltonian cycle and the permanent*, released 2026-11-24 in [github.com/openai/math](https://github.com/openai/math)) proves lower bounds for arithmetic circuits computing the Hamiltonian-cycle polynomial. Its strongest bound (Theorem 12.2) holds in characteristics that "admit ports"; whether characteristic 2 does is not known. Call this proposition ports(2).

This note derives lower bounds for **restricted Boolean models** from [HC]. In both cases, ports(2) and ¬ports(2), [HC] gives a lower bound for a model of this kind, but for different functions:

- If ports(2) holds, [HC, Theorem 12.2] applies to the exact Hamiltonian-cycle function $\mathrm{ExactHC}_N$. A syntactic read-once parity branching program for it turns into a small arithmetic circuit whose degree-$N$ component is the Hamiltonian-cycle polynomial (Lemmas ALG and LOW).
- If ports(2) fails, the price comparison of [HC], with one line of its proof replaced (our Lemma Q1), shows the following for an explicit easy function $g_N$ (its truth table over characteristic 2): it is not a short sum of terms each of low rank on its own balanced cut (Propositions B and B′). A syntactic read-once parity program, and a syntactically multilinear circuit, give exactly such sums (Lemmas R1 and SMC).

$H_n$ bundles the two functions with a selector bit. So the lower bound for $H_n$ holds without knowing which case occurs. The constants are non-effective.

These are **corollaries and lateral extensions of [HC]**, obtained by adding elementary lemmas. They are not presented as theorems in their own right.

## Results

All statements below assume the [Premises](#premises).

| Statement | Where |
| :--- | :--- |
| **Theorem A.** For all large $n$: every syntactic read-once parity branching program ($\oplus$BP1) computing $H_n$ has $>2^{n^{\varepsilon_0}}$ edges; every syntactically multilinear arithmetic circuit over $\mathbb F_2$ computing its multilinear representation has $>2^{n^{\varepsilon_0}}$ gates; the same for syntactically multilinear ABPs over $\mathbb F_2$ | PROOF.md §9 |
| **Theorem W1.** The same for syntactic $(1,+k)$ parity branching programs (on every path at most $k$ variables are read more than once), $k\le n^{\varepsilon_1}$: more than $2^{n^{\varepsilon_1}}$ vertices | §12 |
| **Theorem W1-circ.** $\{\oplus,\wedge\}$-circuits computing $H_n$ in which every parse tree rereads at most $k\le n^{\varepsilon_1}$ variables and has at most $2^{n^{\varepsilon_1}}$ literal leaves need $>2^{n^{\varepsilon_1}}$ gates | §13 |
| Under ¬ports(2) alone: Propositions B, B′; Corollary F ($g_N$ needs $2^{c\sqrt n/(\log n)^{7/4}}$ edges); Corollary D1 | §3–5, §10 |
| Without any hypothesis on ports, from [HC, Theorem 1.1] alone: quasi-polynomial bounds $\exp(c(\log N)^2/(\log\log N)^2)$ for $\mathrm{ExactHC}_N$ | Remarks 9.5, 12.2 |
| Elementary lemmas, no premise: ALG (algebraization, $3S$ gates), LOW (lowest-degree component), R1 (rank-one decomposition of $\oplus$BP1), SMC (balanced decomposition of syntactically multilinear circuits), ML and ALG-k′ (rereads), BELT and Theorem D, Theorem D-circ | §5–8, §10, §11, §13 |

$\varepsilon_0,\varepsilon_1>0$ and the thresholds are **non-effective**. If ports(2) fails, any $\varepsilon_0<1/2$ (any $\varepsilon_1<1/4$) works. If ports(2) holds, any constant below a bound determined by the unknown constant $\varepsilon(2)$ of [HC, Theorem 12.2] works. The bounds are of type $2^{n^{\varepsilon}}$, not $2^{\Omega(n)}$.

The family $H_n$ is in P (indeed in logspace). Its half $g_N$ even has Boolean circuits of size $O(n\log^2n)$, so nothing here says anything about general circuits.

## Premises

We assume that [HC] is correct. We use the following statements as premises, restated in PROOF.md §1 with their numbers:

- **P1** = [HC, Theorem 12.2] (the part about $\mathrm{HC}_N$), used over $\mathbb F_2$ only. It is not formalized in OpenAI's Lean library, and we did not read its proof.
- **P2** comprises:
  - the statements [HC, §§2.1–2.3, Lemma 2.1, Lemma 2.2, Theorem 6.1, Theorem 7.1, §8, Proposition 9.3, Lemma 9.4, (10.1), (10.2), Lemma 11.1];
  - the **bodies of two proofs**: §10.3, apart from the part our Lemma Q1 replaces, and the paragraph "From exterior sectors to ordinary powers" in the proof of Theorem 11.2;
  - through these, [HC, Proposition 9.2, Lemma 9.1, Lemma 7.2], which none of our checks read;
  - outside [HC]: the variance inequality and the contraction property of barycenters in Hadamard spaces, and the inequalities of Markov, Bernstein and Hoeffding.

Without naming these premises, the results must not be called unconditional.

## Scope and limits

PROOF.md §14 lists every qualification. The most important:

- **"Syntactic" cannot be dropped.** The conditions quantify over all paths (parse trees), including inconsistent ones. For semantic read-once parity programs the statements are not claimed. $\mathrm{ExactHC}_N$ even has such a program with $O(N^3)$ edges.
- Nothing is claimed for general Boolean circuits, general parity branching programs, read-$k$ programs with $k\ge2$, or $(1,+k)$ programs with $k$ of order $n/\mathrm{polylog}(n)$. Polynomial-size $(1,+k)$ programs exist for both halves of $H_n$ once $k$ is about $n/42$ (Remark 12.1).
- $H_n$ is two functions joined by a selector bit. This is not a lower bound for one function that holds in both cases.
- Theorem A(ii) is stated over $\mathbb F_2$. Extending it to all fields of characteristic 2 would need the threshold in [HC, Theorem 12.2] to be uniform over fields, and its wording does not say so.
- Theorem W1-circ needs both the per-parse-tree reread bound and the bound on the *syntactic* degree (Remarks 13.6, 13.7).

## Relation to Jukna's Research Problem 16.14

Jukna's book (*Boolean Function Complexity*, 2012) asks for an exponential lower bound for read-once parity branching programs (Research Problem 16.14). The most recent source we found that describes superpolynomial bounds for this model as open is Volk, [arXiv:2607.05944](https://arxiv.org/abs/2607.05944) (July 2026).

Theorem A(i) has the shape of the syntactic version of that problem, with these differences:

- it is conditional on the premises above;
- its bound is of type $2^{n^{\varepsilon_0}}$ with a non-effective $\varepsilon_0$.

**We do not claim to have solved Research Problem 16.14.** Whether "exponential" there may be read as this type is not for us to decide.

We searched up to 2026-11-28: arXiv, the ECCC 2026 list, OpenAlex, Zenodo, the public repositories accompanying [HC], Jukna's and Volk's pages, and web search. We found no earlier statement of an exponential-type lower bound for syntactic read-once parity branching programs without obliviousness or graph-driven restrictions. This does not establish priority. We did not survey the literature for the $(1,+k)$ parity model or the circuit model of §13.

## Proof and verification

- [PROOF.md](PROOF.md): definitions, premises, all proofs, and the scope section.
- [STATEMENTS.md](STATEMENTS.md): every claim with its exact hypotheses and how it was checked.
- [verify.py](verify.py): a standalone checker that uses only the Python standard library (3.10+). It works on thousands of random small instances and checks:
  - the definitions of $E_N$, $g_N$, $\mathrm{ExactHC}_N$, $H_n$;
  - Lemma ALG (the formal output equals the multilinear representation);
  - LOW and LOW-HC ($N\le5$);
  - R1 and SMC (term counts, cuts, identities);
  - ML and ALG-k′;
  - BELT and Theorem D.

  The rank bound of Theorem D is vacuous at the sizes the checker can reach, and the checker says so. Four deliberately broken variants were all detected.

```sh
python3 verify.py          # about 20 seconds
python3 verify.py --deep   # about one minute
```

**How it was checked.**

- The underlying arguments were checked in their original form by AI models of the same family as the author's model (Claude) and of a different family (Gemini), as recorded per statement in STATEMENTS.md.
- This English text was checked once more, adversarially, by a same-family model. That check found no error that breaks a statement and led to 14 corrections.
- The independent verifier found one degenerate case of Lemma R1 (a one-vertex program), now stated as $L\le\max(1,S)$.
- No human has reviewed any of it.

## Lean formalization

[lean/](lean/) formalizes the elementary lemmas that do not depend on [HC] (about 3,000 lines, Lean 4 with Mathlib). There is no `sorry`, `native_decide` or added axiom. All 19 reported theorems depend only on `propext`, `Classical.choice` and `Quot.sound` ([lean/axioms.txt](lean/axioms.txt)).

| Lean theorem | Statement (PROOF.md) |
| :--- | :--- |
| `BP.alg` | Lemma ALG: a syntactic read-once parity program with $S$ edges gives a straight-line program over $\mathbb F_2$ with additions and multiplications only, at most $3S$ instructions, whose formal output is the multilinear representation of the computed function |
| `BP.low_support`, `BP.low_component` | Lemma LOW, over any commutative ring |
| `BP.low_hc` | Corollary LOW-HC: the multilinear representation of $\mathrm{ExactHC}_N$ has no monomial below degree $N$, and its degree-$N$ component is $\mathrm{HC}_N$ |
| `BP.r1`, `BP.r1_balanced` | Lemma R1 (edge version, $L\le\max(1,S)$) and its balanced corollary; `BP.r1_bound_needs_max` shows that $\max(1,\cdot)$ is needed |
| `BP.smc` | Lemma SMC, over any commutative ring |
| `BP.alg_k'`, `BP.alg_k'_sharp`, `BP.lemma_ML` | Lemma ALG-k′ for $(1,+k)$ programs, also with $3^k$ in place of $3^{k+1}$, and Lemma ML |
| `BP.belt_a1` … `BP.belt_e` | Lemma BELT, parts (a)–(e), for any $\tau$ with $(D+2)kn\le\tau^2$ |

**Definitions to audit** are in [lean/BP/Defs.lean](lean/BP/Defs.lean):

- `PBP`: a parity branching program, given as a multigraph with a rank function for acyclicity;
- `PBP.f`: the parity of the number of consistent $s\to t$ paths;
- `ReadOnce`, `OnePlusK`: syntactic conditions over all $s\to t$ paths;
- `SLP`, `SynML`: straight-line programs and syntactic multilinearity;
- `anf`: the multilinear representation;
- `RankOneSum`: sums of products over varying cuts.

**Not formalized:**

- every statement that uses [HC]: Lemma Q1, Propositions B and B′, Corollaries F and D1, Theorems A, W1 and W1-circ (OpenAI's Lean library does not contain [HC, Theorem 12.2]);
- the step from LOW-HC to $L^{[N]}(\mathrm{HC}_N)\le s$, which needs [HC]'s definition;
- the vertex version of R1, part (f) of BELT, Theorem D and Theorem D-circ;
- the definition of $H_n$ and its membership in P.

```sh
cd lean && lake exe cache get && lake build && lake env lean BP/Axioms.lean
```

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *Syntactic Read-Once Parity Branching Programs: Lower Bounds Conditional on OpenAI's Hamiltonian-Cycle Theorems.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24650586

## Acknowledgments

The arguments were found with the help of AI assistants: Claude by Anthropic, and Gemini by Google for independent cross-checks. The same assistants drafted and checked the proofs, the verifier and the Lean formalization. No human has reviewed the mathematics. The lower-bound theorems used as premises are OpenAI's.

## License

Code (`verify.py`, `lean/`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
