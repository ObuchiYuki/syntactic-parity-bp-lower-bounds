import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

/-!
# Definitions (STATEMENTS.md, section B)

All definitions used by the statements of the lemmas are in this file.

* `Label n`: edge labels, a constant or a literal.
* `PBP n`: parity branching programs on `n` variables (a finite multigraph with a rank function
  witnessing acyclicity).
* `PBP.IsPath`, `PBP.f` (the computed function, in `ZMod 2`), `PBP.count`,
  `PBP.ReadOnce` (syntactic read-once), `PBP.OnePlusK` (syntactic `(1,+k)`).
* `SLP R n`: straight-line programs (arithmetic circuits) over a commutative ring `R`,
  with formal-polynomial semantics; `SLP.AddMulOnly`, `SLP.SynML` (syntactic multilinearity).
* `anf F`: the multilinear representation of a function `F : (σ → Bool) → R`.
* `DependsOn`, `RankOneSum`: decompositions into sums of products over cuts.
-/

namespace BP

open MvPolynomial

/-! ## Labels -/

/-- Edge labels: a constant, or a literal (`pos = true`: `x_i`; `pos = false`: `¬ x_i`). -/
inductive Label (n : ℕ) : Type
  | const (c : Bool)
  | lit (i : Fin n) (pos : Bool)
  deriving DecidableEq

namespace Label

variable {n : ℕ}

/-- Value of a label at an assignment. -/
def eval : Label n → (Fin n → Bool) → Bool
  | const c, _ => c
  | lit i pos, a => if pos then a i else !(a i)

/-- The variable read by a label, if any. -/
def reads : Label n → Option (Fin n)
  | const _ => none
  | lit i _ => some i

end Label

/-! ## Parity branching programs -/

/-- A parity branching program on `n` variables: a finite directed multigraph (edges are their
own type) with labels, a source `s`, a sink `t`, and a rank function that strictly increases
along every edge (acyclicity). -/
structure PBP (n : ℕ) where
  V : Type
  [instFintypeV : Fintype V]
  [instDecEqV : DecidableEq V]
  E : Type
  [instFintypeE : Fintype E]
  src : E → V
  dst : E → V
  lab : E → Label n
  s : V
  t : V
  rank : V → ℕ
  rank_lt : ∀ e, rank (src e) < rank (dst e)

attribute [instance] PBP.instFintypeV PBP.instDecEqV PBP.instFintypeE

namespace PBP

variable {n : ℕ} (G : PBP n)

/-- `G.IsPath u v p`: the list of edges `p = [e₁, …, e_j]` is a path from `u` to `v`, i.e.
`src e₁ = u`, `dst eᵢ = src eᵢ₊₁`, `dst e_j = v`; the empty list is a path from `u` to `u`. -/
def IsPath : G.V → G.V → List G.E → Prop
  | u, v, [] => u = v
  | u, v, e :: p => G.src e = u ∧ IsPath (G.dst e) v p

/-- The path `p` is consistent with the assignment `a`: every label on it evaluates to true. -/
def Consistent (a : Fin n → Bool) (p : List G.E) : Prop :=
  ∀ e ∈ p, (G.lab e).eval a = true

/-- The function computed by `G`: the parity of the number of consistent `s → t` paths.
(The set is finite, see `BP.PBP.paths`; `Set.ncard` is used only for readability.) -/
noncomputable def f (a : Fin n → Bool) : ZMod 2 :=
  (({p | G.IsPath G.s G.t p ∧ G.Consistent a p} : Set (List G.E)).ncard : ZMod 2)

/-- Number of edges of `p` that read the variable `i`. -/
def count (p : List G.E) (i : Fin n) : ℕ :=
  p.countP (fun e => decide ((G.lab e).reads = some i))

/-- Syntactic read-once: on every `s → t` path (consistent or not) every variable is read at
most once. -/
def ReadOnce : Prop :=
  ∀ p, G.IsPath G.s G.t p → ∀ i, G.count p i ≤ 1

/-- Syntactic `(1,+k)`: on every `s → t` path at most `k` variables are read two or more
times. -/
def OnePlusK (k : ℕ) : Prop :=
  ∀ p, G.IsPath G.s G.t p → (Finset.univ.filter (fun i => 2 ≤ G.count p i)).card ≤ k

end PBP

/-! ## Straight-line programs (arithmetic circuits) -/

/-- An operand: an input variable, a constant, or (the value of) an earlier instruction. -/
inductive Operand (R : Type) (n : ℕ) : Type
  | var (i : Fin n)
  | const (r : R)
  | gate (j : ℕ)

/-- An instruction (a gate of fan-in 2). -/
inductive Instr (R : Type) (n : ℕ) : Type
  | add (x y : Operand R n)
  | sub (x y : Operand R n)
  | mul (x y : Operand R n)

/-- A straight-line program: a list of instructions and an output operand. Instruction `j` may
refer to the values of instructions `0, …, j-1`; a reference `gate j'` with `j' ≥ j` denotes `0`.
The size is the length of the list (inputs and constants are free). -/
structure SLP (R : Type) (n : ℕ) where
  instrs : List (Instr R n)
  out : Operand R n

section Semantics

variable {R : Type} [CommRing R] {n : ℕ}

/-- Value of an operand, given the values `vals` of the instructions computed so far. -/
noncomputable def Operand.eval (vals : List (MvPolynomial (Fin n) R)) :
    Operand R n → MvPolynomial (Fin n) R
  | var i => X i
  | const r => C r
  | gate j => vals.getD j 0

/-- Value of an instruction. -/
noncomputable def Instr.eval (vals : List (MvPolynomial (Fin n) R)) :
    Instr R n → MvPolynomial (Fin n) R
  | add x y => x.eval vals + y.eval vals
  | sub x y => x.eval vals - y.eval vals
  | mul x y => x.eval vals * y.eval vals

/-- The values of all instructions of a list, in order. -/
noncomputable def runInstrs (l : List (Instr R n)) : List (MvPolynomial (Fin n) R) :=
  l.foldl (fun vals ins => vals ++ [ins.eval vals]) []

namespace SLP

/-- Size: the number of instructions. -/
def size (C : SLP R n) : ℕ := C.instrs.length

/-- The output polynomial. -/
noncomputable def output (C : SLP R n) : MvPolynomial (Fin n) R :=
  C.out.eval (runInstrs C.instrs)

/-- Only `add` and `mul` instructions. -/
def AddMulOnly (C : SLP R n) : Prop :=
  ∀ ins ∈ C.instrs, (∃ x y, ins = Instr.add x y) ∨ (∃ x y, ins = Instr.mul x y)

/-- The output is the last instruction, or an input/constant when there are no instructions
(the normal form of STATEMENTS.md). -/
def OutLast (C : SLP R n) : Prop :=
  match C.out with
  | .gate j => j + 1 = C.instrs.length
  | _ => C.instrs = []

end SLP

end Semantics

section Support

variable {R : Type} {n : ℕ}

/-- The set of variables an operand depends on syntactically, given those of earlier
instructions. -/
def Operand.supp (ss : List (Finset (Fin n))) : Operand R n → Finset (Fin n)
  | var i => {i}
  | const _ => ∅
  | gate j => ss.getD j ∅

/-- The syntactic support of an instruction: union of those of its arguments. -/
def Instr.supp (ss : List (Finset (Fin n))) : Instr R n → Finset (Fin n)
  | add x y => x.supp ss ∪ y.supp ss
  | sub x y => x.supp ss ∪ y.supp ss
  | mul x y => x.supp ss ∪ y.supp ss

/-- Syntactic supports of all instructions of a list, in order. -/
def suppInstrs (l : List (Instr R n)) : List (Finset (Fin n)) :=
  l.foldl (fun ss ins => ss ++ [ins.supp ss]) []

/-- Syntactic multilinearity: at every multiplication the two arguments have disjoint syntactic
supports. -/
def SLP.SynML (C : SLP R n) : Prop :=
  ∀ (j : ℕ) (x y : Operand R n), C.instrs[j]? = some (Instr.mul x y) →
    Disjoint (x.supp (suppInstrs (C.instrs.take j))) (y.supp (suppInstrs (C.instrs.take j)))

end Support

/-! ## Multilinear representation -/

/-- The multilinear representation of `F : (σ → Bool) → R`:
`anf F = ∑_a F(a) ∏_i (if a i then X_i else 1 - X_i)`. -/
noncomputable def anf {R : Type} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : (σ → Bool) → R) : MvPolynomial σ R :=
  ∑ a : σ → Bool, C (F a) * ∏ i, (if a i then X i else 1 - X i)

/-! ## Rank-one-sum decompositions -/

/-- `g` depends only on the coordinates in `A`. -/
def DependsOn {R : Type} {n : ℕ} (g : (Fin n → Bool) → R) (A : Finset (Fin n)) : Prop :=
  ∀ a b : Fin n → Bool, (∀ i ∈ A, a i = b i) → g a = g b

/-- `F` is a sum of `L` products `g λ · h λ` with `g λ` depending only on the coordinates in
`A λ` and `h λ` only on the coordinates outside `A λ`. -/
def RankOneSum {R : Type} [CommRing R] {n : ℕ} (F : (Fin n → Bool) → R) (L : ℕ)
    (A : Fin L → Finset (Fin n)) : Prop :=
  ∃ g h : Fin L → (Fin n → Bool) → R,
    (∀ l, DependsOn (g l) (A l)) ∧ (∀ l, DependsOn (h l) (A l)ᶜ) ∧
    ∀ a, F a = ∑ l, g l a * h l a

/-! ## Sanity checks -/

example : (Label.lit (0 : Fin 2) false).eval (fun _ => true) = false := rfl
example : (Label.lit (1 : Fin 2) true).reads = some 1 := rfl
example : (Label.const (n := 3) true).eval (fun _ => false) = true := rfl

/-- The program `x₀ · x₁` as a straight-line program. -/
example : (SLP.mk [Instr.mul (Operand.var (0 : Fin 2)) (Operand.var 1)] (Operand.gate 0) :
    SLP (ZMod 2) 2).output = X 0 * X 1 := by
  simp [SLP.output, runInstrs, Operand.eval, Instr.eval]

/-- A reference to a later gate denotes `0`. -/
example : (SLP.mk [Instr.add (Operand.gate 5) (Operand.var (0 : Fin 1))] (Operand.gate 0) :
    SLP (ZMod 2) 1).output = X 0 := by
  simp [SLP.output, runInstrs, Operand.eval, Instr.eval]

example : suppInstrs [Instr.mul (Operand.var (0 : Fin 2)) (Operand.const (R := ℤ) 3)] = [{0}] := by
  simp [suppInstrs, Instr.supp, Operand.supp]

/-- The anf of a constant function on no variables. -/
example : anf (σ := Fin 0) (R := ZMod 2) (fun _ => 1) = 1 := by
  simp [anf]

/-- The one-edge program `s → t` labeled `x₀`. -/
def oneEdge : PBP 1 where
  V := Bool
  E := Unit
  src _ := false
  dst _ := true
  lab _ := Label.lit 0 true
  s := false
  t := true
  rank b := if b then 1 else 0
  rank_lt _ := by simp

example : oneEdge.IsPath false true [()] := by simp [PBP.IsPath, oneEdge]
example : oneEdge.ReadOnce := by
  intro p hp i
  match p, hp with
  | [], hp => simp [PBP.IsPath, oneEdge] at hp
  | [()], _ => exact List.countP_le_length.trans (Nat.le_refl _)
  | () :: () :: _, hp => simp [PBP.IsPath, oneEdge] at hp

end BP
