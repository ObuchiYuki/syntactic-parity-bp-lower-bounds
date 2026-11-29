import BP.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma BELT, parts (a)–(e) (STATEMENTS.md item 16, PROOF.md §10.1)

A family is an ordered list of variable sets `vars(σ) ⊆ Fin n`. The belt `Z` of a family is built
greedily: starting from `Z = ∅`, while some member has more than `τ` variables outside `Z`, add
the variables of the first such member; `c` is the number of steps.

We state the lemma for any `τ ≥ 1` with `(D+2) k n ≤ τ²` (the paper's
`τ = max(1, ⌈√((D+2)kn)⌉)` satisfies this). Part (f) (the rank bound) is not formalized.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace BP

open Finset

variable {n : ℕ}

/-- Greedy belt construction with fuel: returns the belt and the list of chosen members. -/
def beltAux (τ : ℕ) (l : List (Finset (Fin n))) :
    ℕ → Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n) × List (Finset (Fin n))
  | 0, Z, ch => (Z, ch)
  | f + 1, Z, ch =>
    match l.find? (fun σ => decide (τ < (σ \ Z).card)) with
    | none => (Z, ch)
    | some σ => beltAux τ l f (Z ∪ σ) (σ :: ch)

/-- The belt `Z` of the family `l` and the chosen members (their number is `c`). -/
def belt (τ : ℕ) (l : List (Finset (Fin n))) : Finset (Fin n) × List (Finset (Fin n)) :=
  beltAux τ l (n + 1) ∅ []

/-- The invariant of the greedy construction. -/
def BeltInv (τ : ℕ) (l : List (Finset (Fin n))) (Z : Finset (Fin n)) (ch : List (Finset (Fin n))) :
    Prop :=
  (∀ i, i ∈ Z ↔ ∃ σ ∈ ch, i ∈ σ) ∧ (∀ σ ∈ ch, σ ∈ l) ∧ (τ + 1) * ch.length ≤ Z.card

lemma beltAux_spec (τ : ℕ) (l : List (Finset (Fin n))) :
    ∀ f Z ch, BeltInv τ l Z ch →
      BeltInv τ l (beltAux τ l f Z ch).1 (beltAux τ l f Z ch).2 ∧
      ((∀ σ ∈ l, (σ \ (beltAux τ l f Z ch).1).card ≤ τ) ∨
        (beltAux τ l f Z ch).2.length = ch.length + f) := by
  intro f
  induction f with
  | zero => intro Z ch h; exact ⟨h, Or.inr rfl⟩
  | succ f ih =>
    intro Z ch h
    simp only [beltAux]
    split
    · next hn =>
      refine ⟨h, Or.inl fun σ hσ => ?_⟩
      have := List.find?_eq_none.1 hn σ hσ
      simpa using this
    · next σ hs =>
      have hσl : σ ∈ l := List.mem_of_find?_eq_some hs
      have hσb : τ < (σ \ Z).card := by simpa using List.find?_some hs
      have hinv : BeltInv τ l (Z ∪ σ) (σ :: ch) := by
        obtain ⟨h1, h2, h3⟩ := h
        refine ⟨fun i => ?_, ?_, ?_⟩
        · rw [mem_union, h1]
          constructor
          · rintro (⟨σ', h', hi⟩ | hi)
            · exact ⟨σ', List.mem_cons_of_mem _ h', hi⟩
            · exact ⟨σ, List.mem_cons_self, hi⟩
          · rintro ⟨σ', h', hi⟩
            rcases List.mem_cons.1 h' with rfl | h'
            · exact Or.inr hi
            · exact Or.inl ⟨σ', h', hi⟩
        · intro σ' h'
          rcases List.mem_cons.1 h' with rfl | h'
          · exact hσl
          · exact h2 σ' h'
        · have : (Z ∪ σ).card = Z.card + (σ \ Z).card := by
            rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
          rw [this, List.length_cons]; nlinarith
      obtain ⟨r1, r2⟩ := ih (Z ∪ σ) (σ :: ch) hinv
      refine ⟨r1, ?_⟩
      rcases r2 with r2 | r2
      · exact Or.inl r2
      · right; rw [r2]; simp; omega

lemma belt_inv (τ : ℕ) (l : List (Finset (Fin n))) :
    BeltInv τ l (belt τ l).1 (belt τ l).2 :=
  (beltAux_spec τ l (n + 1) ∅ [] ⟨by simp, by simp, by simp⟩).1

/-- **BELT (a)**, first part: every member has at most `τ` variables outside the belt. -/
lemma belt_a1 (τ : ℕ) (l : List (Finset (Fin n))) :
    ∀ σ ∈ l, (σ \ (belt τ l).1).card ≤ τ := by
  rcases (beltAux_spec τ l (n + 1) ∅ [] ⟨by simp, by simp, by simp⟩).2 with h | h
  · exact h
  · exfalso
    have h3 := (belt_inv τ l).2.2
    have := card_le_univ (belt τ l).1
    simp only [Fintype.card_fin] at this
    simp only [belt] at h3 this
    rw [h] at h3; simp at h3; nlinarith

/-- **BELT (a)**, second part: `c τ < n` (and in fact `(τ+1) c ≤ |Z|`). -/
lemma belt_a2 (τ : ℕ) (l : List (Finset (Fin n))) (hn : 1 ≤ n) :
    (belt τ l).2.length * τ < n ∧ (τ + 1) * (belt τ l).2.length ≤ (belt τ l).1.card := by
  have h3 := (belt_inv τ l).2.2
  have := card_le_univ (belt τ l).1
  simp only [Fintype.card_fin] at this
  refine ⟨?_, h3⟩
  rcases Nat.eq_zero_or_pos (belt τ l).2.length with h | h
  · rw [h]; omega
  · nlinarith

lemma card_inter_belt_le (τ k : ℕ) (l : List (Finset (Fin n))) (s : Finset (Fin n))
    (h : ∀ σ ∈ l, (s ∩ σ).card ≤ k) : (s ∩ (belt τ l).1).card ≤ k * (belt τ l).2.length := by
  classical
  obtain ⟨h1, h2, -⟩ := belt_inv τ l
  set ch := (belt τ l).2
  have hsub : s ∩ (belt τ l).1 ⊆ ch.toFinset.biUnion fun σ => s ∩ σ := by
    intro i hi
    rw [mem_inter] at hi
    obtain ⟨σ, hσ, hiσ⟩ := (h1 i).1 hi.2
    exact mem_biUnion.2 ⟨σ, List.mem_toFinset.2 hσ, mem_inter.2 ⟨hi.1, hiσ⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ σ ∈ ch.toFinset, (s ∩ σ).card := card_biUnion_le
    _ ≤ ∑ σ ∈ ch.toFinset, k := sum_le_sum fun σ hσ => h σ (h2 σ (List.mem_toFinset.1 hσ))
    _ = k * ch.toFinset.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ k * ch.length := Nat.mul_le_mul_left _ (List.toFinset_card_le _)

/-- The families of a chain and condition (X). -/
def CondX (k : ℕ) {q : ℕ} (F : Fin (q + 1) → List (Finset (Fin n))) : Prop :=
  ∀ i i', i ≠ i' → ∀ σ ∈ F i, ∀ σ' ∈ F i', (σ ∩ σ').card ≤ k

/-- **BELT (b)**: a member of another family meets the belt in at most `k c` variables. -/
lemma belt_b (τ k : ℕ) {q : ℕ} (F : Fin (q + 1) → List (Finset (Fin n))) (hX : CondX k F)
    {i i' : Fin (q + 1)} (hii : i' ≠ i) {σ' : Finset (Fin n)} (hσ' : σ' ∈ F i') :
    (σ' ∩ (belt τ (F i)).1).card ≤ k * (belt τ (F i)).2.length :=
  card_inter_belt_le τ k (F i) σ' fun σ hσ => hX i' i hii σ' hσ' σ hσ

/-- **BELT (b)**, with the bound `k c ≤ k n / τ`: `τ · |σ' ∩ Z_i| ≤ k n`. -/
lemma belt_b' (τ k : ℕ) {q : ℕ} (F : Fin (q + 1) → List (Finset (Fin n))) (hX : CondX k F)
    (hn : 1 ≤ n) {i i' : Fin (q + 1)} (hii : i' ≠ i) {σ' : Finset (Fin n)} (hσ' : σ' ∈ F i') :
    τ * (σ' ∩ (belt τ (F i)).1).card ≤ k * n := by
  have h1 := belt_b τ k F hX hii hσ'
  have h2 := (belt_a2 τ (F i) hn).1
  calc τ * _ ≤ τ * (k * (belt τ (F i)).2.length) := Nat.mul_le_mul_left _ h1
    _ = k * ((belt τ (F i)).2.length * τ) := by ring
    _ ≤ k * n := Nat.mul_le_mul_left _ h2.le

/-- **BELT (c)**: `|Z_i ∩ Z_i'| ≤ k c_i c_i'`, and `(D+2) |Z_i ∩ Z_i'| ≤ n` when
`(D+2) k n ≤ τ²`; in particular `3 |Z_i ∩ Z_i'| ≤ n` for `D ≥ 1`. -/
lemma belt_c (τ k D : ℕ) {q : ℕ} (F : Fin (q + 1) → List (Finset (Fin n))) (hX : CondX k F)
    (hn : 1 ≤ n) (hτ : (D + 2) * k * n ≤ τ ^ 2) {i i' : Fin (q + 1)} (hii : i ≠ i') :
    ((belt τ (F i)).1 ∩ (belt τ (F i')).1).card ≤
        k * (belt τ (F i)).2.length * (belt τ (F i')).2.length ∧
      (D + 2) * ((belt τ (F i)).1 ∩ (belt τ (F i')).1).card ≤ n := by
  set c := (belt τ (F i)).2.length
  set c' := (belt τ (F i')).2.length
  have hfirst : ((belt τ (F i)).1 ∩ (belt τ (F i')).1).card ≤ k * c * c' := by
    have := card_inter_belt_le τ (k * c) (F i') (belt τ (F i)).1 fun σ' hσ' => by
      rw [inter_comm]
      exact card_inter_belt_le τ k (F i) σ' fun σ hσ => by
        rw [inter_comm]; exact hX i i' hii σ hσ σ' hσ'
    exact this
  refine ⟨hfirst, ?_⟩
  have ha := (belt_a2 τ (F i) hn).1
  have ha' := (belt_a2 τ (F i') hn).1
  set m := ((belt τ (F i)).1 ∩ (belt τ (F i')).1).card
  -- (D+2) m · k n ≤ (D+2) k c c' · k n ≤ k c c' τ² = k (cτ)(c'τ) ≤ k n²
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp at hfirst; rw [hfirst]; simp
  have h1 : (D + 2) * m * (k * n) ≤ k * c * c' * ((D + 2) * k * n) := by
    calc (D + 2) * m * (k * n) ≤ (D + 2) * (k * c * c') * (k * n) := by
          gcongr
      _ = k * c * c' * ((D + 2) * k * n) := by ring
  have h2 : k * c * c' * ((D + 2) * k * n) ≤ k * c * c' * τ ^ 2 := Nat.mul_le_mul_left _ hτ
  have h3 : k * c * c' * τ ^ 2 = k * (c * τ) * (c' * τ) := by ring
  have h4 : k * (c * τ) * (c' * τ) ≤ k * n * n := by
    have := Nat.mul_le_mul ha.le ha'.le
    calc k * (c * τ) * (c' * τ) = k * ((c * τ) * (c' * τ)) := by ring
      _ ≤ k * (n * n) := Nat.mul_le_mul_left _ this
      _ = k * n * n := by ring
  have h5 : (D + 2) * m * (k * n) ≤ n * (k * n) := by nlinarith
  exact Nat.le_of_mul_le_mul_right h5 (by positivity)

/-- **BELT (d)**: if all members have at most `τ` variables, the belt is empty. -/
lemma belt_d (τ : ℕ) (l : List (Finset (Fin n))) (h : ∀ σ ∈ l, σ.card ≤ τ) :
    (belt τ l).1 = ∅ := by
  have hn : l.find? (fun σ => decide (τ < σ.card)) = none := by
    rw [List.find?_eq_none]; intro σ hσ; simpa using h σ hσ
  simp [belt, beltAux, hn]

/-- A family is bad if its belt has more than `2n/3` elements. -/
def Bad (τ : ℕ) (l : List (Finset (Fin n))) : Prop := 2 * n < 3 * (belt τ l).1.card

/-- **BELT (e)**: at most one family is bad (for `D ≥ 1`, `(D+2) k n ≤ τ²`). -/
lemma belt_e (τ k D : ℕ) {q : ℕ} (F : Fin (q + 1) → List (Finset (Fin n))) (hX : CondX k F)
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hτ : (D + 2) * k * n ≤ τ ^ 2) {i i' : Fin (q + 1)}
    (hi : Bad τ (F i)) (hi' : Bad τ (F i')) : i = i' := by
  classical
  by_contra hii
  have hc := (belt_c τ k D F hX hn hτ hii).2
  have hu := card_union_add_card_inter (belt τ (F i)).1 (belt τ (F i')).1
  have hU := card_le_univ ((belt τ (F i)).1 ∪ (belt τ (F i')).1)
  simp only [Fintype.card_fin] at hU
  unfold Bad at hi hi'
  nlinarith

end BP
