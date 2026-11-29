import BP.LOW
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Corollary LOW-HC (STATEMENTS.md item 14)

Variables are the ordered pairs `(i, j)`, `i ≠ j`, of `Fin N`. `ExactHC_N(x) = 1` iff the edge set
`{(i,j) | x_{ij} = 1}` is exactly `{(i, π i)}` for an `N`-cycle `π` (a cyclic permutation with full
support). Over any commutative ring, `anf ExactHC_N` has no monomial of degree `< N`, and its
degree-`N` component is `HC_N = ∑_π ∏_i X_{i, π i}`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace BP

open MvPolynomial Finset Equiv

variable (N : ℕ)

/-- Off-diagonal pairs. -/
abbrev Pairs := {p : Fin N × Fin N // p.1 ≠ p.2}

/-- `N`-cycles: cyclic permutations moving every point. -/
def IsNCycle (π : Perm (Fin N)) : Prop := π.IsCycle ∧ π.support = univ

variable {N}

lemma IsNCycle.ne {π : Perm (Fin N)} (h : IsNCycle N π) (i : Fin N) : π i ≠ i := by
  have : i ∈ π.support := by rw [h.2]; exact mem_univ i
  exact Perm.mem_support.1 this

/-- The edge `(i, π i)`. -/
def hcEdge {π : Perm (Fin N)} (h : IsNCycle N π) (i : Fin N) : Pairs N := ⟨(i, π i), (h.ne i).symm⟩

variable (N)

open Classical in
/-- `ExactHC_N`. -/
noncomputable def exactHC (a : Pairs N → Bool) : Bool :=
  decide (∃ π : Perm (Fin N), IsNCycle N π ∧ ∀ p : Pairs N, a p = true ↔ π p.1.1 = p.1.2)

open Classical in
/-- `HC_N = ∑_{N-cycles π} ∏_i X_{i, π i}`. -/
noncomputable def hcPoly (R : Type) [CommRing R] : MvPolynomial (Pairs N) R :=
  ∑ π : {π : Perm (Fin N) // IsNCycle N π}, ∏ i, X (hcEdge π.2 i)

variable {N}

lemma hcEdge_injective {π : Perm (Fin N)} (h : IsNCycle N π) : Function.Injective (hcEdge h) := by
  intro i j hij
  have := congrArg (fun p : Pairs N => p.1.1) hij
  simpa [hcEdge] using this

lemma mem_image_hcEdge {π : Perm (Fin N)} (h : IsNCycle N π) (p : Pairs N) :
    p ∈ univ.image (hcEdge h) ↔ π p.1.1 = p.1.2 := by
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro hp; exact ⟨p.1.1, Subtype.ext (Prod.ext rfl hp)⟩

lemma card_image_hcEdge {π : Perm (Fin N)} (h : IsNCycle N π) :
    (univ.image (hcEdge h)).card = N := by
  rw [card_image_of_injective _ (hcEdge_injective h)]; simp

/-- **Corollary LOW-HC.** -/
theorem low_hc (R : Type) [CommRing R] :
    (∀ d ∈ (anf (fun a => if exactHC N a then (1 : R) else 0)).support, N ≤ d.degree) ∧
    homogeneousComponent N (anf (fun a => if exactHC N a then (1 : R) else 0)) = hcPoly N R := by
  classical
  have hwt : ∀ a, exactHC N a = true → wt a = N := by
    intro a ha
    simp only [exactHC, decide_eq_true_eq] at ha
    obtain ⟨π, hπ, hp⟩ := ha
    rw [wt]
    conv_rhs => rw [← card_image_hcEdge hπ]
    congr 1; ext p
    rw [mem_filter, mem_image_hcEdge, hp]; simp
  have hf : ∀ a, wt a < N → exactHC N a = false := by
    intro a ha
    by_contra h
    have := hwt a (by simpa using h); omega
  refine ⟨low_support _ N (fun a ha => by simp [hf a ha]), ?_⟩
  rw [low_component_bool (exactHC N) N hf, hcPoly]
  symm
  refine Finset.sum_bij (fun π _ => univ.image (hcEdge π.2)) ?_ ?_ ?_ ?_
  · intro π _
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨card_image_hcEdge π.2, ?_⟩
    simp only [exactHC, decide_eq_true_eq]
    exact ⟨π.1, π.2, fun p => by simpa using mem_image_hcEdge π.2 p⟩
  · intro π _ π' _ h
    apply Subtype.ext
    ext i
    have : hcEdge π.2 i ∈ univ.image (hcEdge π'.2) := by rw [← h]; simp
    rw [mem_image_hcEdge] at this
    simp [hcEdge] at this; rw [this]
  · intro S hS
    simp only [mem_filter, mem_univ, true_and, exactHC, decide_eq_true_eq] at hS
    obtain ⟨-, π, hπ, hp⟩ := hS
    refine ⟨⟨π, hπ⟩, mem_univ _, ?_⟩
    ext p
    rw [mem_image_hcEdge, ← hp]
  · intro π _
    rw [prod_image fun i _ j _ h => hcEdge_injective π.2 h]

end BP
