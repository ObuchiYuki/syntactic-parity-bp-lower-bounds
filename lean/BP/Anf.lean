import BP.Paths
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Facts about the multilinear representation `anf`

* `anf_multilinear`: `anf F` is multilinear.
* `eval_anf`: `anf F` agrees with `F` on Boolean points.
* `eq_of_multilinear`: over a domain, a multilinear polynomial is determined by its values on
  Boolean points.
* `eq_anf_of_multilinear`: hence a multilinear polynomial agreeing with `F` is `anf F`.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace BP

open MvPolynomial Finset

variable {R : Type} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

lemma anf_multilinear (F : (σ → Bool) → R) : Multilinear (anf F) := by
  unfold Multilinear anf
  refine Bounded.sum _ fun a _ => Bounded.C_mul _ ?_
  have h := Bounded.prod (R := R) (univ : Finset σ)
    (p := fun i => if a i then X i else 1 - X i) (b := fun i => Pi.single i 1) ?_
  · refine h.mono ?_
    intro j
    simp [Finset.sum_apply, Pi.single_apply]
  · intro i _
    by_cases h : a i
    · simp [h]; exact bounded_X i
    · simp [h]; exact ((bounded_C (σ := σ) (1 : R) 0).mono (by intro j; simp)).sub (bounded_X i)

lemma eval_anf [Nontrivial R] (F : (σ → Bool) → R) (a : σ → Bool) :
    eval (boolPt a) (anf F) = F a := by
  unfold anf
  rw [map_sum]
  have key : ∀ b : σ → Bool,
      eval (boolPt a) (C (F b) * ∏ i, (if b i then X i else 1 - X i)) =
        if b = a then F a else 0 := by
    intro b
    rw [map_mul, eval_C, map_prod]
    have hprod : ∏ i, eval (boolPt a) (if b i then X i else 1 - X i : MvPolynomial σ R) =
        ∏ i, (if b i = a i then (1 : R) else 0) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hb : b i <;> cases ha : a i <;> simp [boolPt, hb, ha]
    rw [hprod, Finset.prod_boole]
    by_cases h : b = a
    · subst h; simp
    · have : ¬ ∀ i ∈ (univ : Finset σ), b i = a i := fun h' => h (funext fun i => h' i (mem_univ i))
      rw [if_neg this, if_neg h, mul_zero]
  simp_rw [key]
  simp

/-- A multilinear polynomial over a domain vanishing on all Boolean points is zero. -/
lemma eq_zero_of_multilinear [IsDomain R] (p : MvPolynomial σ R) (hp : Multilinear p)
    (h : ∀ a : σ → Bool, eval (boolPt a) p = 0) : p = 0 := by
  classical
  refine eq_zero_of_eval_zero_at_prod_finset p (fun _ => {0, 1}) ?_ ?_
  · intro i
    rw [Finset.card_pair zero_ne_one]
    rw [degreeOf_lt_iff (by norm_num)]
    intro b hb
    have := hp b hb i
    simp at this; omega
  · intro x hx
    have hx' : x = boolPt (fun i => decide (x i = 1)) := by
      funext i
      rcases (by simpa using hx i : x i = 0 ∨ x i = 1) with h0 | h1
      · simp [boolPt, h0]
      · simp [boolPt, h1]
    rw [hx']
    exact h _

lemma eq_of_multilinear [IsDomain R] (p q : MvPolynomial σ R) (hp : Multilinear p)
    (hq : Multilinear q) (h : ∀ a : σ → Bool, eval (boolPt a) p = eval (boolPt a) q) :
    p = q := by
  have := eq_zero_of_multilinear (p - q) (hp.sub hq) (fun a => by simp [h a])
  exact sub_eq_zero.1 this

lemma eq_anf_of_multilinear [IsDomain R] (p : MvPolynomial σ R) (hp : Multilinear p)
    (F : (σ → Bool) → R) (h : ∀ a : σ → Bool, eval (boolPt a) p = F a) : p = anf F :=
  eq_of_multilinear p (anf F) hp (anf_multilinear F) (fun a => by rw [h a, eval_anf])

end BP
