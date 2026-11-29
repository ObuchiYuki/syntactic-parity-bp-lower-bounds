import BP.ALG

/-!
# Circuit constructions for ALG-k′: substitution of a constant, concatenation, `Δ_i`

* `sub i c`: the substitution `x_i ↦ c` (an algebra homomorphism).
* `delta i Q = Q[x_i↦0] + X_i (Q[x_i↦1] + Q[x_i↦0]) + Q`, `deltaL` its iterates.
* `Reach.subst`, `Reach.union`; `reach_delta`: `Reach g {Q} → Reach (3g+4) {Δ_i Q}`;
  `reach_deltaL`: `Reach g {Q} → Reach (3^j (g+2) - 2) {Δ_L Q}` for a list of length `j`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace BP

open MvPolynomial Finset

variable {n : ℕ}

local notation "P2" => MvPolynomial (Fin n) (ZMod 2)

/-- The substitution `x_i ↦ c`. -/
noncomputable def sub (i : Fin n) (c : ZMod 2) : P2 →ₐ[ZMod 2] P2 :=
  aeval (fun j => if j = i then C c else X j)

/-- `Δ_i Q = Q[x_i↦0] + X_i (Q[x_i↦1] + Q[x_i↦0]) + Q`. -/
noncomputable def delta (i : Fin n) (Q : P2) : P2 :=
  sub i 0 Q + X i * (sub i 1 Q + sub i 0 Q) + Q

/-- Iterated `Δ`. -/
noncomputable def deltaL : List (Fin n) → P2 → P2
  | [], Q => Q
  | i :: L, Q => delta i (deltaL L Q)

/-! ## Substituting a constant in a straight-line program -/

/-- Replace the input `x_i` by the constant `c`. -/
def Operand.subst (i : Fin n) (c : ZMod 2) : Operand (ZMod 2) n → Operand (ZMod 2) n
  | .var j => if j = i then .const c else .var j
  | o => o

def Instr.subst (i : Fin n) (c : ZMod 2) : Instr (ZMod 2) n → Instr (ZMod 2) n
  | .add x y => .add (x.subst i c) (y.subst i c)
  | .sub x y => .sub (x.subst i c) (y.subst i c)
  | .mul x y => .mul (x.subst i c) (y.subst i c)

lemma getD_map_zero {α β : Type} [Zero α] [Zero β] (f : α → β) (hf : f 0 = 0) (L : List α) (k : ℕ) :
    (L.map f).getD k 0 = f (L.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[k]? <;> simp [hf]

lemma Operand.eval_subst (i : Fin n) (c : ZMod 2) (V : List P2) (o : Operand (ZMod 2) n) :
    (o.subst i c).eval (V.map (sub i c)) = sub i c (o.eval V) := by
  cases o with
  | var j =>
    by_cases h : j = i
    · simp [Operand.subst, Operand.eval, h, sub]
    · simp [Operand.subst, Operand.eval, h, sub]
  | const r => simp [Operand.subst, Operand.eval, sub]
  | gate k => simp only [Operand.subst, Operand.eval]; exact getD_map_zero _ (map_zero _) V k

lemma runInstrs_subst (i : Fin n) (c : ZMod 2) (l : List (Instr (ZMod 2) n)) :
    runInstrs (l.map (Instr.subst i c)) = (runInstrs l).map (sub i c) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.map_append, List.map_singleton, runInstrs_append_single, runInstrs_append_single, ih,
      List.map_append, List.map_singleton]
    congr 1
    cases a <;> simp [Instr.subst, Instr.eval, Operand.eval_subst]

lemma Reach.subst {k : ℕ} {S : Set P2} (h : Reach k S) (i : Fin n) (c : ZMod 2) :
    Reach k (sub i c '' S) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map (Instr.subst i c), ?_, by simpa using h2, ?_⟩
  · intro ins hins
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hins
    rcases h1 a ha with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩
  · rintro p ⟨q, hq, rfl⟩
    rcases h3 q hq with ⟨j, rfl⟩ | ⟨r, rfl⟩ | hm
    · by_cases hj : j = i
      · right; left; exact ⟨c, by simp [sub, hj]⟩
      · left; exact ⟨j, by simp [sub, hj]⟩
    · right; left; exact ⟨r, by simp [sub]⟩
    · right; right; rw [runInstrs_subst]; exact List.mem_map_of_mem hm

/-! ## Concatenation -/

def Operand.shift (m : ℕ) : Operand (ZMod 2) n → Operand (ZMod 2) n
  | .gate j => .gate (j + m)
  | o => o

def Instr.shift (m : ℕ) : Instr (ZMod 2) n → Instr (ZMod 2) n
  | .add x y => .add (x.shift m) (y.shift m)
  | .sub x y => .sub (x.shift m) (y.shift m)
  | .mul x y => .mul (x.shift m) (y.shift m)

lemma Operand.eval_shift (V₁ V₂ : List P2) (o : Operand (ZMod 2) n) :
    (o.shift V₁.length).eval (V₁ ++ V₂) = o.eval V₂ := by
  cases o with
  | gate j =>
    simp only [Operand.shift, Operand.eval, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    simp
  | _ => rfl

lemma runInstrs_concat (l₁ l₂ : List (Instr (ZMod 2) n)) :
    runInstrs (l₁ ++ l₂.map (Instr.shift l₁.length)) = runInstrs l₁ ++ runInstrs l₂ := by
  induction l₂ using List.reverseRecOn with
  | nil => simp [runInstrs]
  | append_singleton l a ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, runInstrs_append_single, ih,
      runInstrs_append_single, List.append_assoc]
    congr 2
    have h := length_runInstrs l₁
    cases a <;> simp [Instr.shift, Instr.eval, ← h, Operand.eval_shift]

lemma Reach.union {k₁ k₂ : ℕ} {S₁ S₂ : Set P2} (h₁ : Reach k₁ S₁) (h₂ : Reach k₂ S₂) :
    Reach (k₁ + k₂) (S₁ ∪ S₂) := by
  obtain ⟨l₁, a1, b1, c1⟩ := h₁
  obtain ⟨l₂, a2, b2, c2⟩ := h₂
  refine ⟨l₁ ++ l₂.map (Instr.shift l₁.length), ?_, by simp; omega, ?_⟩
  · intro ins hins
    rcases List.mem_append.1 hins with h | h
    · exact a1 ins h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      rcases a2 a ha with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr ⟨_, _, rfl⟩
  · rintro p (hp | hp)
    · rcases c1 p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; rw [runInstrs_concat]; exact List.mem_append_left _ h
    · rcases c2 p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; rw [runInstrs_concat]; exact List.mem_append_right _ h

/-! ## The cost of `Δ` -/

lemma reach_delta {g : ℕ} {Q : P2} (h : Reach g {Q}) (i : Fin n) :
    Reach (3 * g + 4) {delta i Q} := by
  have h0 := h.subst i 0
  have h1 := h.subst i 1
  simp only [Set.image_singleton] at h0 h1
  have hu := (h.union h0).union h1
  -- t1 = Q1 + Q0, t2 = X_i * t1, t3 = Q0 + t2, t4 = t3 + Q
  have s1 := hu.add (p := sub i 1 Q) (q := sub i 0 Q) (by simp) (by simp)
  have s2 := (s1.var i).mul (p := X i) (q := sub i 1 Q + sub i 0 Q) (by simp) (by simp)
  have s3 := s2.add (p := sub i 0 Q) (q := X i * (sub i 1 Q + sub i 0 Q)) (by simp) (by simp)
  have s4 := s3.add (p := sub i 0 Q + X i * (sub i 1 Q + sub i 0 Q)) (q := Q) (by simp) (by simp)
  refine s4.mono (by omega) ?_
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  rw [hx, delta]; exact Set.mem_insert _ _

lemma reach_deltaL {g : ℕ} {Q : P2} (h : Reach g {Q}) (L : List (Fin n)) :
    Reach (3 ^ L.length * (g + 2) - 2) {deltaL L Q} := by
  induction L with
  | nil => simpa [deltaL] using h
  | cons i L ih =>
    have := reach_delta ih i
    have hA : 2 ≤ 3 ^ L.length * (g + 2) := by
      have : 1 ≤ 3 ^ L.length := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    refine this.mono ?_ (by simp [deltaL])
    rw [List.length_cons, pow_succ]
    have : 3 ^ L.length * 3 * (g + 2) = 3 * (3 ^ L.length * (g + 2)) := by ring
    omega

/-- Sums over a finset of reachable polynomials. -/
lemma reach_finsum {ι : Type} (s : Finset ι) (F : ι → P2) (c : ι → ℕ)
    (h : ∀ i ∈ s, Reach (c i) {F i}) : Reach (∑ i ∈ s, (c i + 1)) {∑ i ∈ s, F i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (reach_empty (R := ZMod 2) (n := n)).const 0
  | insert a s ha ih =>
    have h1 := (ih fun i hi => h i (mem_insert_of_mem hi)).union (h a (mem_insert_self a s))
    have h2 := h1.add (p := F a) (q := ∑ i ∈ s, F i) (by simp) (by simp)
    refine h2.mono (by rw [sum_insert ha]; omega) ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, sum_insert ha]; exact Set.mem_insert _ _

end BP
