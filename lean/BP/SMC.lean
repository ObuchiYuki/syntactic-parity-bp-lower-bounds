import BP.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Tactic.LinearCombination

/-!
# Lemma SMC (STATEMENTS.md item 15)

For `n ≥ 3` and a syntactically multilinear straight-line program of size `s` over a commutative
ring `R` with output `f`, there are `L ≤ s + 1`, sets `A λ` with `n ≤ 3 |A λ| ≤ 2n` and
polynomials `g λ` (variables in `A λ`), `h λ` (variables outside `A λ`) with `f = ∑ g λ h λ`.

Proof: induction on the number of non-masked gates. A masked gate has value `0` and syntactic
support `∅`. If the output support has at most `2n/3` variables, one term; otherwise descend to a
gate `v` with `n/3 < |X_v| ≤ 2n/3`; the output is affine in the value of `v` with a coefficient
in the variables outside `X_v` (`affine`), and the constant term is the output with `v` masked.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace BP

open MvPolynomial Finset

/-! ## Folding with snoc -/

section Snoc

variable {α β : Type}

/-- `snocFold F l`: process `l`, appending `F acc a` to the accumulator `acc`. -/
def snocFold (F : List β → α → β) (l : List α) : List β :=
  l.foldl (fun acc a => acc ++ [F acc a]) []

lemma snocFold_append_single (F : List β → α → β) (l : List α) (a : α) :
    snocFold F (l ++ [a]) = snocFold F l ++ [F (snocFold F l) a] := by
  simp [snocFold, List.foldl_append]

lemma length_snocFold (F : List β → α → β) (l : List α) : (snocFold F l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [snocFold_append_single, ih]

lemma getD_append_single (L : List β) (x d : β) (k : ℕ) :
    (L ++ [x]).getD k d = if k < L.length then L.getD k d else if k = L.length then x else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : k < L.length
  · rw [if_pos h, List.getElem?_append_left h]
  · rw [if_neg h, List.getElem?_append_right (by omega)]
    by_cases h2 : k = L.length
    · subst h2; simp
    · rw [if_neg h2, List.getElem?_eq_none (by simp; omega)]; rfl

lemma take_snocFold (F : List β → α → β) (l : List α) (k : ℕ) :
    (snocFold F l).take k = snocFold F (l.take k) := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp [snocFold]
  | append_singleton l a ih =>
    rw [snocFold_append_single]
    by_cases hk : k ≤ l.length
    · rw [List.take_append_of_le_length (by rw [length_snocFold]; exact hk),
        List.take_append_of_le_length hk, ih]
    · have hk' : l.length + 1 ≤ k := by omega
      rw [List.take_of_length_le (by simp [length_snocFold]; omega),
        List.take_of_length_le (by simp; omega), snocFold_append_single]

lemma getD_snocFold (F : List β → α → β) (d : β) (l : List α) (k : ℕ) :
    (snocFold F l).getD k d =
      if h : k < l.length then F ((snocFold F l).take k) l[k] else d := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp [snocFold]
  | append_singleton l a ih =>
    rw [snocFold_append_single, getD_append_single, length_snocFold]
    by_cases hk : k < l.length
    · rw [if_pos hk, ih, dif_pos hk, dif_pos (by simp; omega)]
      rw [← snocFold_append_single, take_snocFold, take_snocFold,
        List.take_append_of_le_length hk.le, List.getElem_append_left hk]
    · rw [if_neg hk]
      by_cases hk2 : k = l.length
      · subst hk2
        rw [if_pos rfl, dif_pos (by simp)]
        rw [← snocFold_append_single, take_snocFold, List.take_append_of_le_length le_rfl,
          List.take_length]
        simp
      · rw [if_neg hk2, dif_neg (by simp; omega)]

end Snoc

/-! ## Masked semantics -/

variable {R : Type} [CommRing R] {n : ℕ}

/-- Values with overrides: gate `j` takes the value `q` if `ov j = some q`. -/
noncomputable def runOv (ov : ℕ → Option (MvPolynomial (Fin n) R)) (l : List (Instr R n)) :
    List (MvPolynomial (Fin n) R) :=
  snocFold (fun vals ins => (ov vals.length).getD (ins.eval vals)) l

/-- Masking a set `Z` of gates (value `0`). -/
noncomputable def maskOv (Z : Finset ℕ) : ℕ → Option (MvPolynomial (Fin n) R) :=
  fun j => if j ∈ Z then some 0 else none

/-- Syntactic supports with the gates of `Z` masked (support `∅`). -/
def suppZ (Z : Finset ℕ) (l : List (Instr R n)) : List (Finset (Fin n)) :=
  snocFold (fun ss ins => if ss.length ∈ Z then ∅ else ins.supp ss) l

lemma runOv_append_single (ov : ℕ → Option (MvPolynomial (Fin n) R)) (l : List (Instr R n))
    (a : Instr R n) :
    runOv ov (l ++ [a]) = runOv ov l ++ [(ov l.length).getD (a.eval (runOv ov l))] := by
  rw [runOv, snocFold_append_single, ← runOv, show (runOv ov l).length = l.length from length_snocFold _ _]

lemma suppZ_append_single (Z : Finset ℕ) (l : List (Instr R n)) (a : Instr R n) :
    suppZ Z (l ++ [a]) = suppZ Z l ++ [if l.length ∈ Z then ∅ else a.supp (suppZ Z l)] := by
  rw [suppZ, snocFold_append_single, ← suppZ, show (suppZ Z l).length = l.length from length_snocFold _ _]

lemma length_runOv (ov : ℕ → Option (MvPolynomial (Fin n) R)) (l : List (Instr R n)) :
    (runOv ov l).length = l.length := length_snocFold _ _

lemma length_suppZ (Z : Finset ℕ) (l : List (Instr R n)) : (suppZ Z l).length = l.length :=
  length_snocFold _ _

lemma runOv_none (l : List (Instr R n)) : runOv (fun _ => none) l = runInstrs l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [runOv_append_single, ih]
    simp [runInstrs, List.foldl_append]

lemma suppZ_empty (l : List (Instr R n)) : suppZ ∅ l = suppInstrs l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [suppZ_append_single, ih]
    simp [suppInstrs, List.foldl_append]

/-! ## Operands -/

/-- Coefficient of an operand in the affine expansion. -/
noncomputable def Operand.coef (H : List (MvPolynomial (Fin n) R)) : Operand R n → MvPolynomial (Fin n) R
  | .gate k => H.getD k 0
  | _ => 0

/-- Coefficient of an instruction in the affine expansion. -/
noncomputable def Instr.coefH (H V0 : List (MvPolynomial (Fin n) R)) : Instr R n → MvPolynomial (Fin n) R
  | .add x y => x.coef H + y.coef H
  | .sub x y => x.coef H - y.coef H
  | .mul x y => x.coef H * y.eval V0 + x.eval V0 * y.coef H

lemma Operand.supp_mono {ss ss' : List (Finset (Fin n))} (h : ∀ k, ss.getD k ∅ ⊆ ss'.getD k ∅)
    (o : Operand R n) : o.supp ss ⊆ o.supp ss' := by
  cases o <;> simp only [Operand.supp] <;> first | exact h _ | exact subset_rfl

lemma Instr.supp_mono {ss ss' : List (Finset (Fin n))} (h : ∀ k, ss.getD k ∅ ⊆ ss'.getD k ∅)
    (a : Instr R n) : a.supp ss ⊆ a.supp ss' := by
  cases a <;> exact union_subset_union (Operand.supp_mono h _) (Operand.supp_mono h _)

lemma C_mem_supported (r : R) (s : Set (Fin n)) : (C r : MvPolynomial (Fin n) R) ∈ supported R s := by
  rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ r

lemma X_mem_supported' {i : Fin n} {s : Set (Fin n)} (h : i ∈ s) :
    (X i : MvPolynomial (Fin n) R) ∈ supported R s :=
  Algebra.subset_adjoin ⟨i, h, rfl⟩

lemma Operand.eval_mem {vals : List (MvPolynomial (Fin n) R)} {ss : List (Finset (Fin n))}
    (h : ∀ k, vals.getD k 0 ∈ supported R ↑(ss.getD k ∅)) (o : Operand R n) :
    o.eval vals ∈ supported R ↑(o.supp ss) := by
  cases o with
  | var i => exact X_mem_supported' (by simp [Operand.supp])
  | const r => exact C_mem_supported r _
  | gate k => exact h k

lemma Instr.eval_mem {vals : List (MvPolynomial (Fin n) R)} {ss : List (Finset (Fin n))}
    (h : ∀ k, vals.getD k 0 ∈ supported R ↑(ss.getD k ∅)) (a : Instr R n) :
    a.eval vals ∈ supported R ↑(a.supp ss) := by
  have hx := fun (o : Operand R n) (o' : Operand R n) =>
    supported_mono (R := R) (σ := Fin n) (coe_subset.2 (subset_union_left (s₁ := o.supp ss)
      (s₂ := o'.supp ss))) (Operand.eval_mem h o)
  have hy := fun (o : Operand R n) (o' : Operand R n) =>
    supported_mono (R := R) (σ := Fin n) (coe_subset.2 (subset_union_right (s₁ := o.supp ss)
      (s₂ := o'.supp ss))) (Operand.eval_mem h o')
  cases a with
  | add x y => exact add_mem (hx x y) (hy x y)
  | sub x y => exact sub_mem (hx x y) (hy x y)
  | mul x y => exact mul_mem (hx x y) (hy x y)

/-! ## Values lie in the supported subalgebra; masking shrinks supports -/

lemma runOv_mem (Z : Finset ℕ) (l : List (Instr R n)) :
    ∀ k, (runOv (maskOv Z) l).getD k 0 ∈ supported R ↑((suppZ Z l).getD k ∅) := by
  induction l using List.reverseRecOn with
  | nil => intro k; simp [runOv, snocFold, zero_mem]
  | append_singleton l a ih =>
    intro k
    rw [runOv_append_single, suppZ_append_single, getD_append_single, getD_append_single,
      length_runOv, length_suppZ]
    by_cases hk : k < l.length
    · rw [if_pos hk, if_pos hk]; exact ih k
    · rw [if_neg hk, if_neg hk]
      by_cases hk2 : k = l.length
      · rw [if_pos hk2, if_pos hk2]
        by_cases hZ : l.length ∈ Z
        · simp [maskOv, hZ, zero_mem]
        · simp only [maskOv, hZ, if_false, Option.getD_none]
          exact Instr.eval_mem ih a
      · rw [if_neg hk2, if_neg hk2]; exact zero_mem _

lemma suppZ_anti {Z Z' : Finset ℕ} (hZ : Z ⊆ Z') (l : List (Instr R n)) :
    ∀ k, (suppZ Z' l).getD k ∅ ⊆ (suppZ Z l).getD k ∅ := by
  induction l using List.reverseRecOn with
  | nil => intro k; simp [suppZ, snocFold]
  | append_singleton l a ih =>
    intro k
    rw [suppZ_append_single, suppZ_append_single, getD_append_single, getD_append_single,
      length_suppZ, length_suppZ]
    by_cases hk : k < l.length
    · rw [if_pos hk, if_pos hk]; exact ih k
    · rw [if_neg hk, if_neg hk]
      by_cases hk2 : k = l.length
      · rw [if_pos hk2, if_pos hk2]
        by_cases h' : l.length ∈ Z'
        · simp [h']
        · have : l.length ∉ Z := fun h => h' (hZ h)
          simp only [h', this, if_false]
          exact Instr.supp_mono ih a
      · rw [if_neg hk2, if_neg hk2]

/-! ## Syntactic multilinearity of lists -/

/-- Syntactic multilinearity of an instruction list. -/
def SynMLl (l : List (Instr R n)) : Prop :=
  ∀ (j : ℕ) (x y : Operand R n), l[j]? = some (Instr.mul x y) →
    Disjoint (x.supp (suppInstrs (l.take j))) (y.supp (suppInstrs (l.take j)))

lemma SynMLl.of_append {l : List (Instr R n)} {a : Instr R n} (h : SynMLl (l ++ [a])) :
    SynMLl l ∧ ∀ x y, a = Instr.mul x y →
      Disjoint (x.supp (suppInstrs l)) (y.supp (suppInstrs l)) := by
  constructor
  · intro j x y hj
    have hjl : j < l.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    have := h j x y (by rw [List.getElem?_append_left hjl]; exact hj)
    rwa [List.take_append_of_le_length hjl.le] at this
  · intro x y hxy
    have := h l.length x y (by simp [hxy])
    rwa [List.take_append_of_le_length le_rfl, List.take_length] at this

/-! ## The affine expansion in the value of one gate -/

lemma maskOv_insert (Z : Finset ℕ) (v : ℕ) :
    (maskOv (R := R) (n := n) (insert v Z)) = fun j => if j = v then some 0 else maskOv Z j := by
  funext j; by_cases h : j = v
  · subst h; simp [maskOv]
  · simp [maskOv, h]

/-- The value of the circuit with gate `v` replaced by `q` is `H · q + (value with v masked)`,
with `H` in the variables outside `X_v`. -/
lemma affine (Z : Finset ℕ) (v : ℕ) (hv : v ∉ Z) (q : MvPolynomial (Fin n) R)
    (Xv : Finset (Fin n)) (hXv : Xv.Nonempty) (l : List (Instr R n)) (hml : SynMLl l)
    (hvX : v < l.length → (suppZ Z l).getD v ∅ = Xv) :
    ∃ H : List (MvPolynomial (Fin n) R), H.length = l.length ∧ ∀ k,
      (runOv (fun j => if j = v then some q else maskOv Z j) l).getD k 0 =
          H.getD k 0 * q + (runOv (maskOv (insert v Z)) l).getD k 0 ∧
        H.getD k 0 ∈ supported R ↑((suppZ Z l).getD k ∅ \ Xv) ∧
        (H.getD k 0 = 0 ∨ Xv ⊆ (suppZ Z l).getD k ∅) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], rfl, fun k => by simp [runOv, snocFold, zero_mem]⟩
  | append_singleton l a ih =>
    obtain ⟨hml', hmul⟩ := hml.of_append
    have hvX' : v < l.length → (suppZ Z l).getD v ∅ = Xv := fun h => by
      have := hvX (by simp; omega)
      rwa [suppZ_append_single, getD_append_single, length_suppZ, if_pos h] at this
    obtain ⟨H, hHl, hH⟩ := ih hml' hvX'
    set Vq := runOv (fun j => if j = v then some q else maskOv Z j) l with hVq
    set V0 := runOv (maskOv (R := R) (insert v Z)) l with hV0eq
    set S := suppZ Z l with hSeq
    set S0 := suppZ (insert v Z) l
    have hS0 : ∀ k, S0.getD k ∅ ⊆ S.getD k ∅ := suppZ_anti (subset_insert v Z) l
    have hV0 : ∀ k, V0.getD k 0 ∈ supported R ↑(S0.getD k ∅) := runOv_mem (insert v Z) l
    -- operand-level facts
    have hop : ∀ o : Operand R n, o.eval Vq = o.coef H * q + o.eval V0 ∧
        o.coef H ∈ supported R ↑(o.supp S \ Xv) ∧ (o.coef H = 0 ∨ Xv ⊆ o.supp S) := by
      intro o
      cases o with
      | var i => simp [Operand.eval, Operand.coef, zero_mem]
      | const r => simp [Operand.eval, Operand.coef, zero_mem]
      | gate k => exact hH k
    have hopV0 : ∀ o : Operand R n, o.eval V0 ∈ supported R ↑(o.supp S) := fun o =>
      supported_mono (coe_subset.2 (Operand.supp_mono hS0 o)) (Operand.eval_mem hV0 o)
    -- the new coefficient
    let newH : MvPolynomial (Fin n) R :=
      if l.length = v then 1 else if l.length ∈ Z then 0 else a.coefH H V0
    refine ⟨H ++ [newH], by simp [hHl], fun k => ?_⟩
    rw [runOv_append_single, runOv_append_single, suppZ_append_single, getD_append_single,
      getD_append_single, getD_append_single, getD_append_single, length_runOv, length_runOv,
      length_suppZ, hHl]
    simp only [← hVq, ← hV0eq, ← hSeq]
    by_cases hk : k < l.length
    · simp only [if_pos hk]; exact hH k
    simp only [if_neg hk]
    by_cases hk2 : k ≠ l.length
    · simp only [if_neg hk2]
      refine ⟨by simp, by simp [zero_mem], by simp⟩
    push_neg at hk2
    simp only [if_pos hk2]
    by_cases hlv : l.length = v
    · -- the gate `v` itself
      have hvZ : l.length ∉ Z := by rw [hlv]; exact hv
      have hXv' : a.supp S = Xv := by
        have := hvX (by simp; omega)
        rw [suppZ_append_single, getD_append_single, length_suppZ, if_neg (by omega),
          if_pos hlv.symm, if_neg hvZ] at this
        exact this
      have e1 : (if l.length = v then some q else maskOv (R := R) (n := n) Z l.length)
          = some q := by simp [hlv]
      have e2 : maskOv (R := R) (n := n) (insert v Z) l.length = some 0 := by
        simp [maskOv, hlv]
      rw [e1, e2]
      simp only [Option.getD_some, newH, if_pos hlv, if_neg hvZ, hXv']
      exact ⟨by ring, one_mem _, Or.inr subset_rfl⟩
    by_cases hZ : l.length ∈ Z
    · have e1 : (if l.length = v then some q else maskOv (R := R) (n := n) Z l.length)
          = some 0 := by simp [hlv, maskOv, hZ]
      have e2 : maskOv (R := R) (n := n) (insert v Z) l.length = some 0 := by
        simp [maskOv, hZ]
      rw [e1, e2]
      simp only [Option.getD_some, newH, if_neg hlv, if_pos hZ]
      exact ⟨by ring, zero_mem _, by simp⟩
    have e1 : (if l.length = v then some q else maskOv (R := R) (n := n) Z l.length)
        = none := by simp [hlv, maskOv, hZ]
    have e2 : maskOv (R := R) (n := n) (insert v Z) l.length = none := by
      simp [maskOv, hZ, hlv]
    rw [e1, e2]
    simp only [Option.getD_none, newH, if_neg hlv, if_neg hZ]
    have hsubL : ∀ (x y : Operand R n), x.supp S \ Xv ⊆ (x.supp S ∪ y.supp S) \ Xv :=
      fun x y => sdiff_subset_sdiff subset_union_left (subset_refl _)
    have hsubR : ∀ (x y : Operand R n), y.supp S \ Xv ⊆ (x.supp S ∪ y.supp S) \ Xv :=
      fun x y => sdiff_subset_sdiff subset_union_right (subset_refl _)
    have hc : ∀ (x y : Operand R n), (x.coef H = 0 ∨ Xv ⊆ x.supp S) →
        (y.coef H = 0 ∨ Xv ⊆ y.supp S) → x.coef H + y.coef H = 0 ∨ x.coef H - y.coef H = 0 ∨
        Xv ⊆ x.supp S ∪ y.supp S := by
      intro x y cx cy
      rcases cx with cx | cx
      · rcases cy with cy | cy
        · left; simp [cx, cy]
        · right; right; exact cy.trans subset_union_right
      · right; right; exact cx.trans subset_union_left
    cases a with
    | add x y =>
      obtain ⟨ex, mx, cx⟩ := hop x
      obtain ⟨ey, my, cy⟩ := hop y
      refine ⟨by simp only [Instr.eval, Instr.coefH, ex, ey]; ring,
        add_mem (supported_mono (coe_subset.2 (hsubL x y)) mx)
          (supported_mono (coe_subset.2 (hsubR x y)) my), ?_⟩
      rcases cx with cx | cx
      · rcases cy with cy | cy
        · left; simp [Instr.coefH, cx, cy]
        · right; exact cy.trans subset_union_right
      · right; exact cx.trans subset_union_left
    | sub x y =>
      obtain ⟨ex, mx, cx⟩ := hop x
      obtain ⟨ey, my, cy⟩ := hop y
      refine ⟨by simp only [Instr.eval, Instr.coefH, ex, ey]; ring,
        sub_mem (supported_mono (coe_subset.2 (hsubL x y)) mx)
          (supported_mono (coe_subset.2 (hsubR x y)) my), ?_⟩
      rcases cx with cx | cx
      · rcases cy with cy | cy
        · left; simp [Instr.coefH, cx, cy]
        · right; exact cy.trans subset_union_right
      · right; exact cx.trans subset_union_left
    | mul x y =>
      obtain ⟨ex, mx, cx⟩ := hop x
      obtain ⟨ey, my, cy⟩ := hop y
      have hdisj : Disjoint (x.supp S) (y.supp S) := by
        have hd := hmul x y rfl
        have hsub : ∀ k, S.getD k ∅ ⊆ (suppInstrs l).getD k ∅ := by
          rw [← suppZ_empty]; exact suppZ_anti (empty_subset Z) l
        exact Disjoint.mono (Operand.supp_mono hsub x) (Operand.supp_mono hsub y) hd
      have hHH : x.coef H * y.coef H = 0 := by
        rcases cx with cx | cx
        · rw [cx, zero_mul]
        rcases cy with cy | cy
        · rw [cy, mul_zero]
        exfalso
        obtain ⟨i, hi⟩ := hXv
        exact Finset.disjoint_left.1 hdisj (cx hi) (cy hi)
      refine ⟨?_, ?_, ?_⟩
      · simp only [Instr.eval, Instr.coefH, ex, ey]
        linear_combination (q ^ 2) * hHH
      · simp only [Instr.coefH]
        refine add_mem ?_ ?_
        · rcases cx with cx | cx
          · rw [cx, zero_mul]; exact zero_mem _
          · refine mul_mem (supported_mono (coe_subset.2 (hsubL x y)) mx)
              (supported_mono (coe_subset.2 ?_) (hopV0 y))
            intro i hi
            exact mem_sdiff.2 ⟨mem_union_right _ hi,
              fun h => Finset.disjoint_left.1 hdisj (cx h) hi⟩
        · rcases cy with cy | cy
          · rw [cy, mul_zero]; exact zero_mem _
          · refine mul_mem (supported_mono (coe_subset.2 ?_) (hopV0 x))
              (supported_mono (coe_subset.2 (hsubR x y)) my)
            intro i hi
            exact mem_sdiff.2 ⟨mem_union_left _ hi,
              fun h => Finset.disjoint_right.1 hdisj (cy h) hi⟩
      · rcases cx with cx | cx
        · rcases cy with cy | cy
          · left; simp [Instr.coefH, cx, cy]
          · right; exact cy.trans subset_union_right
        · right; exact cx.trans subset_union_left

/-- Overriding a gate by its own value changes nothing. -/
lemma runOv_self (Z : Finset ℕ) (v : ℕ) (hv : v ∉ Z) (q : MvPolynomial (Fin n) R)
    (l : List (Instr R n)) (hq : v < l.length → q = (runOv (maskOv Z) l).getD v 0) :
    runOv (fun j => if j = v then some q else maskOv Z j) l = runOv (maskOv Z) l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have hq' : v < l.length → q = (runOv (maskOv Z) l).getD v 0 := fun h => by
      have := hq (by simp; omega)
      rwa [runOv_append_single, getD_append_single, length_runOv, if_pos h] at this
    rw [runOv_append_single, runOv_append_single, ih hq']
    congr 2
    by_cases hlv : l.length = v
    · have := hq (by simp; omega)
      rw [runOv_append_single, getD_append_single, length_runOv, if_neg (by omega),
        if_pos hlv.symm] at this
      subst hlv
      simp [maskOv, hv, this]
    · simp [hlv]

/-! ## Descent to a balanced gate -/

lemma suppZ_getD (Z : Finset ℕ) (l : List (Instr R n)) (k : ℕ) :
    (suppZ Z l).getD k ∅ =
      if h : k < l.length then (if k ∈ Z then ∅ else l[k].supp ((suppZ Z l).take k)) else ∅ := by
  rw [suppZ, getD_snocFold]
  by_cases h : k < l.length
  · rw [dif_pos h, dif_pos h, List.length_take, length_snocFold, min_eq_left h.le]
  · rw [dif_neg h, dif_neg h]

lemma Operand.supp_take (ss : List (Finset (Fin n))) (k : ℕ) (o : Operand R n) :
    o.supp (ss.take k) ⊆ o.supp ss := by
  cases o with
  | gate j =>
    simp only [Operand.supp, List.getD_eq_getElem?_getD, List.getElem?_take]
    split_ifs <;> simp
  | _ => exact subset_rfl

lemma descend (hn : 3 ≤ n) (Z : Finset ℕ) (l : List (Instr R n)) :
    ∀ k, 2 * n < 3 * ((suppZ Z l).getD k ∅).card →
      ∃ v, v ∉ Z ∧ v < l.length ∧ n < 3 * ((suppZ Z l).getD v ∅).card ∧
        3 * ((suppZ Z l).getD v ∅).card ≤ 2 * n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    set S := suppZ Z l with hS
    rw [suppZ_getD, ← hS] at hk
    by_cases hkl : k < l.length
    · rw [dif_pos hkl] at hk
      by_cases hkZ : k ∈ Z
      · rw [if_pos hkZ] at hk; simp at hk
      rw [if_neg hkZ] at hk
      -- the children
      have key : ∀ x y : Operand R n, (l[k].supp (S.take k)) ⊆ x.supp (S.take k) ∪ y.supp (S.take k) →
          ∃ v, v ∉ Z ∧ v < l.length ∧ n < 3 * (S.getD v ∅).card ∧ 3 * (S.getD v ∅).card ≤ 2 * n := by
        intro x y hsub
        have hcard := (card_le_card hsub).trans (card_union_le _ _)
        -- choose the larger child
        have hbig : ∀ o : Operand R n, 2 * n < 6 * (o.supp (S.take k)).card →
            ∃ v, v ∉ Z ∧ v < l.length ∧ n < 3 * (S.getD v ∅).card ∧ 3 * (S.getD v ∅).card ≤ 2 * n := by
          intro o ho
          cases o with
          | var i => simp [Operand.supp] at ho; omega
          | const r => simp [Operand.supp] at ho
          | gate j =>
            simp only [Operand.supp, List.getD_eq_getElem?_getD, List.getElem?_take] at ho
            by_cases hjk : j < k
            · rw [if_pos hjk] at ho
              rw [← List.getD_eq_getElem?_getD] at ho
              by_cases hj2 : 3 * (S.getD j ∅).card ≤ 2 * n
              · have hne : (S.getD j ∅).Nonempty := by
                  rw [← card_pos]; omega
                have hjl : j < l.length := by
                  by_contra hc
                  rw [suppZ_getD, dif_neg hc] at hne; simp at hne
                have hjZ : j ∉ Z := by
                  intro hc
                  rw [suppZ_getD, dif_pos hjl, if_pos hc] at hne; simp at hne
                exact ⟨j, hjZ, hjl, by omega, hj2⟩
              · exact ih j hjk (by omega)
            · rw [if_neg hjk] at ho; simp at ho
        by_cases hxy : (y.supp (S.take k)).card ≤ (x.supp (S.take k)).card
        · exact hbig x (by omega)
        · exact hbig y (by omega)
      cases h : l[k] with
      | add x y => rw [h] at hk; exact key x y (by rw [h]; exact subset_rfl)
      | sub x y => rw [h] at hk; exact key x y (by rw [h]; exact subset_rfl)
      | mul x y => rw [h] at hk; exact key x y (by rw [h]; exact subset_rfl)
    · rw [dif_neg hkl] at hk; simp at hk

/-! ## The decomposition -/

/-- A term of the decomposition: a cut `A` with `n ≤ 3|A| ≤ 2n` and a product `g · h` with `g`
in the variables of `A` and `h` in the other variables. -/
def GoodTerm (t : Finset (Fin n) × MvPolynomial (Fin n) R × MvPolynomial (Fin n) R) : Prop :=
  n ≤ 3 * t.1.card ∧ 3 * t.1.card ≤ 2 * n ∧ t.2.1 ∈ supported R ↑t.1 ∧
    t.2.2 ∈ supported R ↑(t.1ᶜ)

lemma one_term (hn : 3 ≤ n) (p : MvPolynomial (Fin n) R) (X0 : Finset (Fin n))
    (hp : p ∈ supported R ↑X0) (hX : 3 * X0.card ≤ 2 * n) :
    ∃ A : Finset (Fin n), GoodTerm (A, p, 1) := by
  classical
  -- enlarge `X0` to a set of size `max |X0| ⌈n/3⌉`
  obtain ⟨A, hA1, hA2⟩ := Finset.exists_superset_card_eq (s := X0)
    (n := max X0.card ((n + 2) / 3)) (le_max_left _ _) (by simp; omega)
  refine ⟨A, by rw [hA2]; omega, by rw [hA2]; omega,
    supported_mono (coe_subset.2 hA1) hp, ?_⟩
  rw [← map_one C]; exact C_mem_supported 1 _

theorem smc_aux (hn : 3 ≤ n) (C : SLP R n) (hC : C.SynML) :
    ∀ c (Z : Finset ℕ), ((range C.instrs.length) \ Z).card = c →
      ∃ T : List (Finset (Fin n) × MvPolynomial (Fin n) R × MvPolynomial (Fin n) R),
        T.length ≤ c + 1 ∧ (∀ t ∈ T, GoodTerm t) ∧
        C.out.eval (runOv (maskOv Z) C.instrs) = (T.map fun t => t.2.1 * t.2.2).sum := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro Z hZc
  set l := C.instrs
  set S := suppZ Z l with hS
  have hmem := Operand.eval_mem (runOv_mem Z l) C.out
  by_cases hsmall : 3 * (C.out.supp S).card ≤ 2 * n
  · obtain ⟨A, hA⟩ := one_term hn _ _ hmem hsmall
    exact ⟨[(A, _, 1)], by simp, by simpa using hA, by simp⟩
  push_neg at hsmall
  -- the output is a gate with a large support
  obtain ⟨k, hk⟩ : ∃ k, C.out = Operand.gate k := by
    cases h : C.out with
    | var i => rw [h] at hsmall; simp [Operand.supp] at hsmall; omega
    | const r => rw [h] at hsmall; simp [Operand.supp] at hsmall
    | gate k => exact ⟨k, rfl⟩
  rw [hk] at hsmall hmem ⊢
  simp only [Operand.supp] at hsmall
  obtain ⟨v, hvZ, hvl, hv1, hv2⟩ := descend hn Z l k hsmall
  set Xv := S.getD v ∅ with hXvdef
  have hXv : Xv.Nonempty := by rw [← card_pos]; omega
  set q := (runOv (maskOv Z) l).getD v 0 with hq
  obtain ⟨H, -, hH⟩ := affine Z v hvZ q Xv hXv l hC (fun _ => rfl)
  obtain ⟨h1, h2, -⟩ := hH k
  rw [runOv_self Z v hvZ q l (fun _ => rfl)] at h1
  have hc : ((range l.length) \ insert v Z).card = c - 1 := by
    rw [Finset.sdiff_insert, card_erase_of_mem (by simp [hvl, hvZ]), hZc]
  have hc1 : 1 ≤ c := by
    rw [← hZc]; exact card_pos.2 ⟨v, by simp [hvl, hvZ]⟩
  obtain ⟨T, hT1, hT2, hT3⟩ := ih (c - 1) (by omega) (insert v Z) hc
  refine ⟨(Xv, q, H.getD k 0) :: T, by simp; omega, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · refine ⟨by show n ≤ 3 * Xv.card; omega, hv2, runOv_mem Z l v, ?_⟩
      refine supported_mono (coe_subset.2 ?_) h2
      intro i hi; simp only [mem_sdiff] at hi; simpa using hi.2
    · exact hT2 t ht
  · rw [hk] at hT3
    simp only [Operand.eval] at hT3 ⊢
    rw [h1, hT3]; simp [mul_comm]

/-- **Lemma SMC** (STATEMENTS.md item 15). -/
theorem smc (hn : 3 ≤ n) (C : SLP R n) (hC : C.SynML) :
    ∃ L ≤ C.size + 1, ∃ (A : Fin L → Finset (Fin n)) (g h : Fin L → MvPolynomial (Fin n) R),
      (∀ l, n ≤ 3 * (A l).card ∧ 3 * (A l).card ≤ 2 * n) ∧
      (∀ l, g l ∈ supported R (↑(A l) : Set (Fin n))) ∧
      (∀ l, h l ∈ supported R (↑((A l)ᶜ) : Set (Fin n))) ∧
      C.output = ∑ l, g l * h l := by
  obtain ⟨T, hT1, hT2, hT3⟩ := smc_aux hn C hC C.instrs.length ∅ (by simp)
  have hm : (maskOv (R := R) (n := n) ∅) = fun _ => none := by funext j; simp [maskOv]
  rw [hm, runOv_none] at hT3
  refine ⟨T.length, by simpa [SLP.size] using hT1, fun l => (T.get l).1, fun l => (T.get l).2.1,
    fun l => (T.get l).2.2, fun l => ⟨(hT2 _ (List.get_mem _ _)).1, (hT2 _ (List.get_mem _ _)).2.1⟩,
    fun l => (hT2 _ (List.get_mem _ _)).2.2.1, fun l => (hT2 _ (List.get_mem _ _)).2.2.2, ?_⟩
  rw [SLP.output, hT3]
  conv_lhs => rw [← List.ofFn_get T]
  rw [List.map_ofFn, Fin.sum_ofFn]
  rfl

end BP
