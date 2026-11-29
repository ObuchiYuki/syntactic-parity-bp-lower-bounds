import BP.Anf
import Mathlib.Algebra.Field.ZMod

/-!
# Lemma ALG (STATEMENTS.md item 13)

For a syntactic read-once parity branching program with `S` edges there is a straight-line
program over `ZMod 2`, using only `add` and `mul`, of length at most `3 S`, whose output
polynomial is `anf f_G`.

The circuit computes the path sums `P u = ∑_{p : u → t} ∏_{e ∈ p} ℓ_e` in order of decreasing
rank. The circuit part (`PBP.reach_P_s`) does not use read-once; it is reused by ALG-k′.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace BP

open MvPolynomial Finset

section SLPfacts

variable {R : Type} [CommRing R] {n : ℕ}

lemma runInstrs_append_single (l : List (Instr R n)) (ins : Instr R n) :
    runInstrs (l ++ [ins]) = runInstrs l ++ [ins.eval (runInstrs l)] := by
  simp [runInstrs, List.foldl_append]

lemma length_runInstrs (l : List (Instr R n)) : (runInstrs l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [runInstrs_append_single, ih]

lemma runInstrs_append (l₁ l₂ : List (Instr R n)) :
    ∃ ext, runInstrs (l₁ ++ l₂) = runInstrs l₁ ++ ext := by
  induction l₂ using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton l a ih =>
    obtain ⟨ext, h⟩ := ih
    refine ⟨ext ++ [a.eval (runInstrs (l₁ ++ l))], ?_⟩
    rw [← List.append_assoc, runInstrs_append_single, h, List.append_assoc]

/-- `p` is available after running `l`: an input, a constant, or the value of an instruction. -/
def Avail (l : List (Instr R n)) (p : MvPolynomial (Fin n) R) : Prop :=
  (∃ i, p = X i) ∨ (∃ r, p = C r) ∨ p ∈ runInstrs l

lemma Avail.operand {l : List (Instr R n)} {p : MvPolynomial (Fin n) R} (h : Avail l p) :
    ∃ o : Operand R n, o.eval (runInstrs l) = p := by
  rcases h with ⟨i, rfl⟩ | ⟨r, rfl⟩ | h
  · exact ⟨.var i, rfl⟩
  · exact ⟨.const r, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
    exact ⟨.gate j, by simp [Operand.eval, List.getD_eq_getElem?_getD, hj]⟩

lemma Avail.append {l : List (Instr R n)} {p : MvPolynomial (Fin n) R} (h : Avail l p)
    (ins : Instr R n) : Avail (l ++ [ins]) p := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right; rw [runInstrs_append_single]; exact List.mem_append_left _ h

/-- Instructions are `add` or `mul`. -/
def AddMul (ins : Instr R n) : Prop := (∃ x y, ins = Instr.add x y) ∨ (∃ x y, ins = Instr.mul x y)

/-- `Reach k S`: some list of at most `k` `add`/`mul` instructions makes every element of `S`
available. -/
def Reach (k : ℕ) (S : Set (MvPolynomial (Fin n) R)) : Prop :=
  ∃ l : List (Instr R n), (∀ ins ∈ l, AddMul ins) ∧ l.length ≤ k ∧ ∀ p ∈ S, Avail l p

lemma reach_empty : Reach (R := R) (n := n) 0 ∅ := ⟨[], by simp, le_rfl, by simp⟩

lemma Reach.mono {k k' : ℕ} {S S' : Set (MvPolynomial (Fin n) R)} (h : Reach k S)
    (hk : k ≤ k') (hS : S' ⊆ S) : Reach k' S' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2.trans hk, fun p hp => h3 p (hS hp)⟩

lemma Reach.var {k : ℕ} {S : Set (MvPolynomial (Fin n) R)} (h : Reach k S) (i : Fin n) :
    Reach k (insert (X i) S) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l, h1, h2, ?_⟩
  rintro p (rfl | hp)
  · exact Or.inl ⟨i, rfl⟩
  · exact h3 p hp

lemma Reach.const {k : ℕ} {S : Set (MvPolynomial (Fin n) R)} (h : Reach k S) (r : R) :
    Reach k (insert (C r) S) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l, h1, h2, ?_⟩
  rintro p (rfl | hp)
  · exact Or.inr (Or.inl ⟨r, rfl⟩)
  · exact h3 p hp

lemma Reach.binop {k : ℕ} {S : Set (MvPolynomial (Fin n) R)} (h : Reach k S)
    {p q : MvPolynomial (Fin n) R} (hp : p ∈ S) (hq : q ∈ S) (isMul : Bool) :
    Reach (k + 1) (insert (if isMul then p * q else p + q) S) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨op, hop⟩ := (h3 p hp).operand
  obtain ⟨oq, hoq⟩ := (h3 q hq).operand
  let ins : Instr R n := if isMul then Instr.mul op oq else Instr.add op oq
  refine ⟨l ++ [ins], ?_, by simp; omega, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · simp at hx; subst hx
      cases isMul
      · exact Or.inl ⟨op, oq, rfl⟩
      · exact Or.inr ⟨op, oq, rfl⟩
  · rintro r (rfl | hr)
    · right; right
      rw [runInstrs_append_single]
      apply List.mem_append_right
      cases isMul <;> simp [ins, Instr.eval, hop, hoq]
    · exact (h3 r hr).append ins

lemma Reach.add {k : ℕ} {S : Set (MvPolynomial (Fin n) R)} (h : Reach k S)
    {p q : MvPolynomial (Fin n) R} (hp : p ∈ S) (hq : q ∈ S) :
    Reach (k + 1) (insert (p + q) S) := by
  simpa using h.binop hp hq false

lemma Reach.mul {k : ℕ} {S : Set (MvPolynomial (Fin n) R)} (h : Reach k S)
    {p q : MvPolynomial (Fin n) R} (hp : p ∈ S) (hq : q ∈ S) :
    Reach (k + 1) (insert (p * q) S) := by
  simpa using h.binop hp hq true

/-- From `Reach` to a straight-line program in normal form. -/
lemma Reach.toSLP {k : ℕ} {p : MvPolynomial (Fin n) R} (h : Reach k {p}) :
    ∃ C : SLP R n, C.AddMulOnly ∧ C.OutLast ∧ C.size ≤ k ∧ C.output = p := by
  obtain ⟨l, h1, h2, h3⟩ := h
  rcases h3 p rfl with ⟨i, rfl⟩ | ⟨r, rfl⟩ | hp
  · exact ⟨⟨[], .var i⟩, by simp [SLP.AddMulOnly], rfl, by simp [SLP.size],
      by simp [SLP.output, Operand.eval]⟩
  · exact ⟨⟨[], .const r⟩, by simp [SLP.AddMulOnly], rfl, by simp [SLP.size],
      by simp [SLP.output, Operand.eval]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    rw [length_runInstrs] at hj
    obtain ⟨ext, hext⟩ := runInstrs_append (l.take (j + 1)) (l.drop (j + 1))
    rw [List.take_append_drop] at hext
    have hlen : (l.take (j + 1)).length = j + 1 := by simp; omega
    refine ⟨⟨l.take (j + 1), .gate j⟩, ?_, ?_, ?_, ?_⟩
    · intro ins hins; exact h1 ins (List.mem_of_mem_take hins)
    · simp [SLP.OutLast, hlen]
    · simp [SLP.size]; omega
    · have hl2 : j < (runInstrs (l.take (j + 1))).length := by rw [length_runInstrs, hlen]; omega
      simp only [SLP.output, Operand.eval]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl2, Option.getD_some]
      simp only [hext]
      rw [List.getElem_append_left hl2]

end SLPfacts

/-! ## The circuit for the path sums -/

namespace PBP

variable {n : ℕ} (G : PBP n)

lemma one_sub_X_eq (i : Fin n) :
    (1 : MvPolynomial (Fin n) (ZMod 2)) - X i = C 1 + X i := by
  have h2 : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
    rw [show (2 : MvPolynomial (Fin n) (ZMod 2)) = C 2 from (map_ofNat C 2).symm]
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rw [map_one, sub_eq_add_neg]
  congr 1
  rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]

lemma reach_label {k : ℕ} {S : Set (MvPolynomial (Fin n) (ZMod 2))} (h : Reach k S)
    (ℓ : Label n) : Reach (k + 1) (insert ℓ.poly S) := by
  cases ℓ with
  | const c =>
    refine (h.const (if c then 1 else 0)).mono (by omega) ?_
    cases c <;> simp [Label.poly]
  | lit i pos =>
    cases pos
    · have h1 := ((h.const 1).var i).add (p := C 1) (q := X i) (by simp) (by simp)
      refine h1.mono le_rfl ?_
      simp only [Label.poly, one_sub_X_eq]
      intro x hx
      rcases hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))
    · exact (h.var i).mono (by omega) (by simp [Label.poly])

lemma reach_sum (Es : Finset G.E) {k : ℕ} {S : Set (MvPolynomial (Fin n) (ZMod 2))}
    (h : Reach k S) (hS : ∀ e ∈ Es, G.P (G.dst e) ∈ S) :
    Reach (k + 3 * Es.card)
      (insert (∑ e ∈ Es, (G.lab e).poly * G.P (G.dst e)) S) := by
  classical
  induction Es using Finset.induction_on with
  | empty => simpa using h.const 0
  | insert a Es ha ih =>
    have ih' := ih (fun e he => hS e (mem_insert_of_mem he))
    set S1 := insert (∑ e ∈ Es, (G.lab e).poly * G.P (G.dst e)) S
    have h1 := reach_label ih' (G.lab a)
    have h2 := h1.mul (p := (G.lab a).poly) (q := G.P (G.dst a)) (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hS a (mem_insert_self a Es))))
    have h3 := h2.add (p := (G.lab a).poly * G.P (G.dst a))
      (q := ∑ e ∈ Es, (G.lab e).poly * G.P (G.dst e)) (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    refine h3.mono (by rw [card_insert_of_notMem ha]; omega) ?_
    rw [sum_insert ha]
    intro x hx
    rcases hx with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ hx)))

/-- Out-edges. -/
noncomputable def outE (u : G.V) : Finset G.E := univ.filter (fun e => G.src e = u)

lemma reach_vertex {k : ℕ} {S : Set (MvPolynomial (Fin n) (ZMod 2))} (h : Reach k S) (u : G.V)
    (hS : ∀ e, G.src e = u → G.P (G.dst e) ∈ S) :
    Reach (k + 3 * (G.outE u).card) (insert (G.P u) S) := by
  by_cases hu : u = G.t
  · subst hu
    rw [P_t, ← map_one C]
    exact (h.const 1).mono (by omega) le_rfl
  · rw [P_of_ne G hu]
    exact G.reach_sum (G.outE u) h (fun e he => hS e (by simpa [outE] using he))

/-- Edges whose source has rank at least `r`. -/
noncomputable def edgesFrom (r : ℕ) : Finset G.E := univ.filter (fun e => r ≤ G.rank (G.src e))

lemma reach_level_step (r : ℕ)
    (h : Reach (3 * (G.edgesFrom (r + 1)).card) {p | ∃ u, r + 1 ≤ G.rank u ∧ p = G.P (R := ZMod 2) u}) :
    Reach (3 * (G.edgesFrom r).card) {p | ∃ u, r ≤ G.rank u ∧ p = G.P (R := ZMod 2) u} := by
  classical
  set T : Finset G.V := univ.filter (fun u => G.rank u = r)
  -- inner induction over subsets of the vertices of rank `r`
  have inner : ∀ T' ⊆ T, Reach (3 * (G.edgesFrom (r + 1)).card + 3 * ∑ u ∈ T', (G.outE u).card)
      ({p | ∃ u, r + 1 ≤ G.rank u ∧ p = G.P (R := ZMod 2) u} ∪ {p | ∃ u ∈ T', p = G.P u}) := by
    intro T' hT'
    induction T' using Finset.induction_on with
    | empty => simpa using h
    | insert a T' ha ih =>
      have ih' := ih ((subset_insert a T').trans hT')
      have haT : G.rank a = r := by simpa [T] using hT' (mem_insert_self a T')
      have h1 := G.reach_vertex ih' a (fun e he => by
        left; exact ⟨G.dst e, by have := G.rank_lt e; rw [he] at this; omega, rfl⟩)
      refine h1.mono (by rw [sum_insert ha]; omega) ?_
      rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact Set.mem_insert_of_mem _ (Or.inl ⟨u, hu, rfl⟩)
      · rcases mem_insert.1 hu with rfl | hu
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨u, hu, rfl⟩)
  have hT := inner T subset_rfl
  have hcard : (G.edgesFrom r).card = (G.edgesFrom (r + 1)).card + ∑ u ∈ T, (G.outE u).card := by
    have hsplit : G.edgesFrom r = G.edgesFrom (r + 1) ∪ univ.filter (fun e => G.rank (G.src e) = r) := by
      ext e; simp [edgesFrom]; omega
    have hdisj : Disjoint (G.edgesFrom (r + 1)) (univ.filter (fun e => G.rank (G.src e) = r)) := by
      unfold edgesFrom; rw [Finset.disjoint_filter]; intro e _ h1 h2; omega
    rw [hsplit, card_union_of_disjoint hdisj]
    congr 1
    rw [card_eq_sum_card_fiberwise (f := G.src) (t := T)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      congr 1; ext e
      simp only [outE, mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; simpa [T] using hu, h⟩
    · intro e he; simp [T] at he ⊢; exact he
  refine hT.mono (by rw [hcard]; omega) ?_
  rintro x ⟨u, hu, rfl⟩
  by_cases h' : r + 1 ≤ G.rank u
  · exact Or.inl ⟨u, h', rfl⟩
  · exact Or.inr ⟨u, by simp [T]; omega, rfl⟩

/-- The circuit part of Lemma ALG: `P s` costs at most `3 S` add/mul gates. -/
lemma reach_P_s : Reach (3 * Fintype.card G.E) {G.P (R := ZMod 2) G.s} := by
  classical
  let M := ∑ u, G.rank u + 1
  have hM : ∀ u, G.rank u < M := fun u => by
    have := Finset.single_le_sum (f := G.rank) (fun _ _ => Nat.zero_le _) (mem_univ u)
    omega
  have key : ∀ d r, r + d = M →
      Reach (3 * (G.edgesFrom r).card) {p | ∃ u, r ≤ G.rank u ∧ p = G.P (R := ZMod 2) u} := by
    intro d
    induction d with
    | zero =>
      intro r hr
      refine reach_empty.mono (Nat.zero_le _) ?_
      rintro x ⟨u, hu, rfl⟩
      have := hM u; omega
    | succ d ih =>
      intro r hr
      exact G.reach_level_step r (ih (r + 1) (by omega))
  have h0 := key M 0 (by simp)
  refine h0.mono ?_ ?_
  · have : (G.edgesFrom 0).card ≤ Fintype.card G.E := card_le_univ _
    omega
  · rintro x rfl; exact ⟨G.s, Nat.zero_le _, rfl⟩

lemma P_s_multilinear (hG : G.ReadOnce) : Multilinear (G.P (R := ZMod 2) G.s) := by
  unfold P
  refine Bounded.sum _ fun p hp => (G.bounded_pathPoly p).mono ?_
  intro i
  exact hG p ((mem_paths G).1 hp) i

lemma P_s_eq_anf (hG : G.ReadOnce) : G.P (R := ZMod 2) G.s = anf G.f :=
  eq_anf_of_multilinear _ (G.P_s_multilinear hG) G.f (G.eval_P_s)

end PBP

/-- **Lemma ALG** (STATEMENTS.md item 13). For a syntactic read-once parity branching program
with `S` edges there is a straight-line program over `ZMod 2` using only `add` and `mul`, of
length at most `3 S`, whose output polynomial equals `anf f_G`. (Strengthened: the program is
in normal form, the output being the last instruction or an input.) -/
theorem alg {n : ℕ} (G : PBP n) (hG : G.ReadOnce) :
    ∃ C : SLP (ZMod 2) n, C.AddMulOnly ∧ C.OutLast ∧ C.size ≤ 3 * Fintype.card G.E ∧
      C.output = anf G.f := by
  rw [← G.P_s_eq_anf hG]
  exact G.reach_P_s.toSLP

end BP
