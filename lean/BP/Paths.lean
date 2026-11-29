import BP.Defs

/-!
# Finite path sets and path polynomials

* `PBP.paths u v`: the finite set of paths from `u` to `v`.
* `PBP.f_eq_sum`: `f_G a = ∑_{p ∈ paths s t} [p consistent with a]`.
* `PBP.sum_paths_of_ne`: the first-edge decomposition of sums over paths.
* `Label.poly`, `PBP.pathPoly`, `PBP.P`: label polynomials, path products, path sums.
* `Bounded p b`: every monomial of `p` has exponent `≤ b i` at every `i`.
-/

set_option linter.unusedSimpArgs false

namespace BP

open MvPolynomial Finset

/-! ## Bounded exponents -/

section Bounded

variable {R : Type} [CommRing R] {σ : Type}

/-- Every monomial of `p` has exponent at most `b i` in the variable `i`. -/
def Bounded (p : MvPolynomial σ R) (b : σ → ℕ) : Prop :=
  ∀ d ∈ p.support, ∀ i, d i ≤ b i

/-- Multilinear: all exponents at most `1`. -/
def Multilinear (p : MvPolynomial σ R) : Prop := Bounded p 1

lemma Bounded.mono {p : MvPolynomial σ R} {b b' : σ → ℕ} (h : Bounded p b) (hb : b ≤ b') :
    Bounded p b' := fun d hd i => (h d hd i).trans (hb i)

lemma Bounded.add {p q : MvPolynomial σ R} {b : σ → ℕ} (hp : Bounded p b) (hq : Bounded q b) :
    Bounded (p + q) b := by
  classical
  intro d hd i
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact hp d h i
  · exact hq d h i

lemma Bounded.sub {p q : MvPolynomial σ R} {b : σ → ℕ} (hp : Bounded p b) (hq : Bounded q b) :
    Bounded (p - q) b := by
  classical
  intro d hd i
  rcases Finset.mem_union.1 (support_sub σ p q hd) with h | h
  · exact hp d h i
  · exact hq d h i

lemma Bounded.mul {p q : MvPolynomial σ R} {b c : σ → ℕ} (hp : Bounded p b) (hq : Bounded q c) :
    Bounded (p * q) (b + c) := by
  classical
  intro d hd i
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul p q hd)
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact Nat.add_le_add (hp x hx i) (hq y hy i)

lemma bounded_zero (b : σ → ℕ) : Bounded (0 : MvPolynomial σ R) b := by
  intro d hd; simp at hd

lemma bounded_C (r : R) (b : σ → ℕ) : Bounded (C r : MvPolynomial σ R) b := by
  classical
  intro d hd i
  have := support_monomial_subset (R := R) (s := (0 : σ →₀ ℕ)) (a := r) (by rwa [← C_apply])
  simp at this; subst this; simp

lemma bounded_X [DecidableEq σ] (i : σ) : Bounded (X i : MvPolynomial σ R) (Pi.single i 1) := by
  classical
  intro d hd j
  have := support_monomial_subset (R := R) (s := Finsupp.single i 1) (a := (1 : R)) (by rwa [← X])
  simp at this; subst this
  by_cases h : j = i
  · subst h; simp
  · simp [Finsupp.single_apply, Pi.single_apply, h, Ne.symm h]

lemma Bounded.sum {ι : Type} (s : Finset ι) {p : ι → MvPolynomial σ R} {b : σ → ℕ}
    (h : ∀ j ∈ s, Bounded (p j) b) : Bounded (∑ j ∈ s, p j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Bounded.prod {ι : Type} (s : Finset ι) {p : ι → MvPolynomial σ R} {b : ι → σ → ℕ}
    (h : ∀ j ∈ s, Bounded (p j) (b j)) : Bounded (∏ j ∈ s, p j) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_C (σ := σ) (1 : R) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Bounded.C_mul {p : MvPolynomial σ R} {b : σ → ℕ} (r : R) (h : Bounded p b) :
    Bounded (C r * p) b := by
  have := (bounded_C (σ := σ) r 0).mul h
  simpa using this

end Bounded

/-- The Boolean point of `R^σ` given by `a`. -/
def boolPt {σ R : Type} [Zero R] [One R] (a : σ → Bool) : σ → R := fun i => if a i then 1 else 0

/-! ## Label polynomials -/

namespace Label

variable {n : ℕ} {R : Type} [CommRing R]

/-- The polynomial of a label: `0`, `1`, `X i` or `1 - X i`. -/
noncomputable def poly : Label n → MvPolynomial (Fin n) R
  | const c => if c then 1 else 0
  | lit i pos => if pos then X i else 1 - X i

lemma eval_poly (ℓ : Label n) (a : Fin n → Bool) :
    MvPolynomial.eval (boolPt (R := R) a) ℓ.poly = if ℓ.eval a then 1 else 0 := by
  cases ℓ with
  | const c => cases c <;> simp [poly, eval]
  | lit i pos => cases pos <;> cases h : a i <;> simp [poly, eval, boolPt, h]

lemma bounded_poly (ℓ : Label n) :
    Bounded (ℓ.poly : MvPolynomial (Fin n) R) (fun j => if ℓ.reads = some j then 1 else 0) := by
  cases ℓ with
  | const c => cases c <;> simp [poly] <;> first | exact bounded_C 1 _ | exact bounded_zero _
  | lit i pos =>
    have hb : (Pi.single i 1 : Fin n → ℕ) = fun j => if (lit i pos).reads = some j then 1 else 0 := by
      funext j; by_cases h : j = i
      · subst h; simp [reads]
      · simp [reads, Pi.single_apply, h, Ne.symm h]
    rw [← hb]
    cases pos
    · simp only [poly]
      exact ((bounded_C (σ := Fin n) (1 : R) 0).mono (by intro j; simp)).sub (bounded_X i)
    · exact bounded_X i

end Label

/-! ## Paths -/

namespace PBP

variable {n : ℕ} (G : PBP n)

instance (a : Fin n → Bool) (p : List G.E) : Decidable (G.Consistent a p) := by
  unfold Consistent; infer_instance

@[simp] lemma isPath_nil {u v : G.V} : G.IsPath u v [] ↔ u = v := Iff.rfl

@[simp] lemma isPath_cons {u v : G.V} {e : G.E} {p : List G.E} :
    G.IsPath u v (e :: p) ↔ G.src e = u ∧ G.IsPath (G.dst e) v p := Iff.rfl

lemma IsPath.rank_le {u v : G.V} {p : List G.E} (h : G.IsPath u v p) :
    G.rank u + p.length ≤ G.rank v := by
  induction p generalizing u with
  | nil => simp at h; simp [h]
  | cons e p ih =>
    rw [isPath_cons] at h
    have h1 := ih h.2
    have h2 := G.rank_lt e
    rw [h.1] at h2
    simp; omega

lemma IsPath.append {u v w : G.V} {p q : List G.E} (hp : G.IsPath u v p) (hq : G.IsPath v w q) :
    G.IsPath u w (p ++ q) := by
  induction p generalizing u with
  | nil => simp at hp; subst hp; simpa
  | cons e p ih =>
    rw [isPath_cons] at hp
    exact ⟨hp.1, ih hp.2⟩

lemma isPath_append {u w : G.V} {p q : List G.E} :
    G.IsPath u w (p ++ q) ↔ ∃ v, G.IsPath u v p ∧ G.IsPath v w q := by
  induction p generalizing u with
  | nil => simp
  | cons e p ih =>
    simp only [List.cons_append, isPath_cons, ih]
    constructor
    · rintro ⟨h1, v, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩
    · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨h1, v, h2, h3⟩

lemma IsPath.self_nil {u : G.V} {p : List G.E} (h : G.IsPath u u p) : p = [] := by
  have := h.rank_le
  cases p with
  | nil => rfl
  | cons e p => simp at this

open Classical in
/-- Paths of length at most `k` (fuel). -/
noncomputable def pathsN : ℕ → G.V → G.V → Finset (List G.E)
  | 0, u, v => if u = v then {[]} else ∅
  | k + 1, u, v => (if u = v then {[]} else ∅) ∪
      (univ.filter (fun e => G.src e = u)).biUnion
        (fun e => (pathsN k (G.dst e) v).map ⟨List.cons e, List.cons_injective⟩)

lemma mem_pathsN {k : ℕ} {u v : G.V} {p : List G.E} :
    p ∈ G.pathsN k u v ↔ G.IsPath u v p ∧ p.length ≤ k := by
  induction k generalizing u p with
  | zero =>
    cases p with
    | nil => by_cases h : u = v <;> simp [pathsN, h]
    | cons e p => by_cases h : u = v <;> simp [pathsN, h]
  | succ k ih =>
    cases p with
    | nil => by_cases h : u = v <;> simp [pathsN, h]
    | cons e p =>
      by_cases h : u = v <;> simp [pathsN, h, ih] <;> aesop

/-- The finite set of all paths from `u` to `v`. -/
noncomputable def paths (u v : G.V) : Finset (List G.E) := G.pathsN (G.rank v) u v

@[simp] lemma mem_paths {u v : G.V} {p : List G.E} : p ∈ G.paths u v ↔ G.IsPath u v p := by
  rw [paths, mem_pathsN]
  exact ⟨fun h => h.1, fun h => ⟨h, by have := h.rank_le; omega⟩⟩

lemma paths_self (u : G.V) : G.paths u u = {[]} := by
  ext p
  simp only [mem_paths, Finset.mem_singleton]
  exact ⟨fun h => h.self_nil, fun h => by subst h; simp⟩

/-- First-edge decomposition of a sum over paths. -/
lemma sum_paths_of_ne {M : Type} [AddCommMonoid M] {u v : G.V} (huv : u ≠ v)
    (w : List G.E → M) :
    ∑ p ∈ G.paths u v, w p =
      ∑ e ∈ univ.filter (fun e => G.src e = u), ∑ p ∈ G.paths (G.dst e) v, w (e :: p) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, mem_paths] at hx
    simpa using hx
  · intro x hx y hy hxy
    simp only [List.cons.injEq] at hxy
    exact Sigma.ext hxy.1 (heq_of_eq hxy.2)
  · intro p hp
    rw [mem_paths] at hp
    cases p with
    | nil => exact absurd hp huv
    | cons e q =>
      rw [isPath_cons] at hp
      exact ⟨⟨e, q⟩, by simpa using hp, rfl⟩
  · intro x hx; rfl

/-- `f_G` as a finite sum. -/
lemma f_eq_sum (a : Fin n → Bool) :
    G.f a = ∑ p ∈ G.paths G.s G.t, if G.Consistent a p then (1 : ZMod 2) else 0 := by
  classical
  have hset : ({p | G.IsPath G.s G.t p ∧ G.Consistent a p} : Set (List G.E)) =
      ↑((G.paths G.s G.t).filter (fun p => G.Consistent a p)) := by
    ext p; simp
  rw [f, hset, Set.ncard_coe_finset, Finset.natCast_card_filter]

/-! ## Path polynomials -/

variable {R : Type} [CommRing R]

/-- The product of the label polynomials along a list of edges. -/
noncomputable def pathPoly (p : List G.E) : MvPolynomial (Fin n) R :=
  (p.map (fun e => (G.lab e).poly)).prod

/-- The path sum `P u = ∑_{p : u → t} ∏_{e ∈ p} ℓ_e`. -/
noncomputable def P (u : G.V) : MvPolynomial (Fin n) R :=
  ∑ p ∈ G.paths u G.t, G.pathPoly p

lemma P_t : G.P (R := R) G.t = 1 := by
  simp [P, paths_self, pathPoly]

lemma P_of_ne {u : G.V} (hu : u ≠ G.t) :
    G.P (R := R) u = ∑ e ∈ univ.filter (fun e => G.src e = u), (G.lab e).poly * G.P (G.dst e) := by
  rw [P, sum_paths_of_ne G hu]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [P, Finset.mul_sum]
  rfl

lemma eval_pathPoly (a : Fin n → Bool) (p : List G.E) :
    eval (boolPt (R := R) a) (G.pathPoly p) = if G.Consistent a p then 1 else 0 := by
  classical
  induction p with
  | nil => simp [pathPoly, Consistent]
  | cons e p ih =>
    have : G.pathPoly (R := R) (e :: p) = (G.lab e).poly * G.pathPoly p := by
      simp [pathPoly]
    rw [this, map_mul, ih, Label.eval_poly]
    have hc : G.Consistent a (e :: p) ↔ (G.lab e).eval a = true ∧ G.Consistent a p :=
      List.forall_mem_cons
    by_cases h1 : (G.lab e).eval a = true <;> by_cases h2 : G.Consistent a p <;>
      simp only [hc, h1, h2] <;> simp

lemma eval_P_s (a : Fin n → Bool) :
    eval (boolPt (R := ZMod 2) a) (G.P G.s) = G.f a := by
  rw [P, map_sum, f_eq_sum]
  exact Finset.sum_congr rfl fun p _ => G.eval_pathPoly a p

lemma count_cons (e : G.E) (p : List G.E) (i : Fin n) :
    G.count (e :: p) i = (if (G.lab e).reads = some i then 1 else 0) + G.count p i := by
  simp [count, List.countP_cons]
  split_ifs <;> omega

lemma bounded_pathPoly (p : List G.E) :
    Bounded (G.pathPoly (R := R) p) (fun i => G.count p i) := by
  induction p with
  | nil =>
    have := bounded_C (σ := Fin n) (1 : R) 0
    simp only [map_one] at this
    simp only [pathPoly, List.map_nil, List.prod_nil]
    exact this.mono (fun i => by simp [count])
  | cons e p ih =>
    have : G.pathPoly (R := R) (e :: p) = (G.lab e).poly * G.pathPoly p := by
      simp [pathPoly]
    rw [this]
    refine ((Label.bounded_poly (G.lab e)).mul ih).mono ?_
    intro i; simp [count_cons]

end PBP

end BP
