import BP.Anf

/-!
# Lemma LOW (STATEMENTS.md item 14)

If `F a = 0` whenever `a` has fewer than `N` ones, then every monomial of `anf F` has degree at
least `N`, and the degree-`N` homogeneous component of `anf F` is
`∑_{|S| = N} F(1_S) ∏_{i ∈ S} X_i`. Stated for any commutative ring `R` and any function
`F : (σ → Bool) → R` (strengthening the `{0,1}`-valued, field version); the Boolean version is
`low_component_bool`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace BP

open MvPolynomial Finset

variable {R : Type} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The number of ones of `a`. -/
def wt (a : σ → Bool) : ℕ := (univ.filter (fun i => a i = true)).card

/-- The exponent vector `∑_{i ∈ s} e_i`. -/
noncomputable def indS (s : Finset σ) : σ →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1

lemma prod_X_eq (s : Finset σ) : (∏ i ∈ s, X i : MvPolynomial σ R) = monomial (indS s) 1 := by
  rw [indS, monomial_sum_one]; rfl

lemma degree_indS (s : Finset σ) : (indS s).degree = s.card := by
  simp [indS, map_sum, Finsupp.degree_single]

lemma indS_apply (s : Finset σ) (j : σ) : indS s j = if j ∈ s then 1 else 0 := by
  simp [indS, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma degree_le_of_le {d e : σ →₀ ℕ} (h : d ≤ e) : d.degree ≤ e.degree := by
  have := add_tsub_cancel_of_le h
  rw [← this, map_add]; omega

/-- The remaining factor of an anf term. -/
noncomputable def Qf (a : σ → Bool) : MvPolynomial σ R :=
  ∏ i ∈ univ.filter (fun i => ¬ a i = true), (1 - X i)

lemma coeff_zero_Qf (a : σ → Bool) : (Qf (R := R) a).coeff 0 = 1 := by
  rw [← constantCoeff_eq, Qf, map_prod]
  simp

lemma term_eq (a : σ → Bool) :
    (∏ i, (if a i then X i else 1 - X i) : MvPolynomial σ R) =
      monomial (indS (univ.filter (fun i => a i = true))) 1 * Qf a := by
  rw [Finset.prod_ite, prod_X_eq, Qf]

lemma coeff_term (a : σ → Bool) (d : σ →₀ ℕ) :
    (∏ i, (if a i then X i else 1 - X i) : MvPolynomial σ R).coeff d =
      if indS (univ.filter (fun i => a i = true)) ≤ d then
        (Qf (R := R) a).coeff (d - indS (univ.filter (fun i => a i = true))) else 0 := by
  rw [term_eq, coeff_monomial_mul', one_mul]

lemma coeff_zero_poly (d : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff d = 0 := rfl

lemma coeff_term_eq_zero (a : σ → Bool) (d : σ →₀ ℕ) (h : d.degree < wt a) :
    (∏ i, (if a i then X i else 1 - X i) : MvPolynomial σ R).coeff d = 0 := by
  rw [coeff_term, if_neg]
  intro hle
  have := degree_le_of_le hle
  rw [degree_indS] at this
  unfold wt at h; omega

/-- **Lemma LOW**, first part: no monomial of degree less than `N`. -/
theorem low_support (F : (σ → Bool) → R) (N : ℕ) (hF : ∀ a, wt a < N → F a = 0) :
    ∀ d ∈ (anf F).support, N ≤ d.degree := by
  intro d hd
  by_contra hlt
  push_neg at hlt
  rw [mem_support_iff] at hd
  apply hd
  rw [anf, coeff_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [coeff_C_mul]
  by_cases ha : wt a < N
  · rw [hF a ha, zero_mul]
  · rw [coeff_term_eq_zero a d (by omega), mul_zero]

lemma homog_term (a : σ → Bool) (N : ℕ) (hN : N ≤ wt a) :
    homogeneousComponent N (∏ i, (if a i then X i else 1 - X i) : MvPolynomial σ R) =
      if wt a = N then (∏ i ∈ univ.filter (fun i => a i = true), X i) else 0 := by
  ext d
  rw [coeff_homogeneousComponent, coeff_term]
  set s := univ.filter (fun i => a i = true)
  have hs : s.card = wt a := rfl
  by_cases hw : wt a = N
  · rw [if_pos hw, prod_X_eq, coeff_monomial]
    by_cases hd : indS s = d
    · subst hd
      rw [if_pos (by rw [degree_indS]; omega), if_pos le_rfl, if_pos rfl, tsub_self,
        coeff_zero_Qf]
    · rw [if_neg hd]
      by_cases hdeg : d.degree = N
      · rw [if_pos hdeg]
        by_cases hle : indS s ≤ d
        · exfalso
          have h1 := add_tsub_cancel_of_le hle
          have h2 : (d - indS s).degree = 0 := by
            have := congrArg Finsupp.degree h1
            rw [map_add, degree_indS] at this; omega
          rw [Finsupp.degree_eq_zero_iff] at h2
          rw [h2, add_zero] at h1
          exact hd h1
        · rw [if_neg hle]
      · rw [if_neg hdeg]
  · rw [if_neg hw]; simp only [coeff_zero_poly]
    by_cases hdeg : d.degree = N
    · rw [if_pos hdeg, if_neg]
      intro hle
      have := degree_le_of_le hle
      rw [degree_indS] at this; omega
    · rw [if_neg hdeg]

/-- **Lemma LOW**, second part: the degree-`N` homogeneous component. -/
theorem low_component (F : (σ → Bool) → R) (N : ℕ) (hF : ∀ a, wt a < N → F a = 0) :
    homogeneousComponent N (anf F) =
      ∑ S ∈ univ.filter (fun S : Finset σ => S.card = N),
        C (F (fun i => decide (i ∈ S))) * ∏ i ∈ S, X i := by
  have step1 : homogeneousComponent N (anf F) =
      ∑ a ∈ univ.filter (fun a : σ → Bool => wt a = N),
        C (F a) * ∏ i ∈ univ.filter (fun i => a i = true), X i := by
    rw [anf, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [C_mul', map_smul, ← C_mul']
    by_cases ha : wt a < N
    · rw [hF a ha, map_zero, zero_mul]; simp
    · rw [homog_term a N (by omega)]
      split_ifs <;> simp
  rw [step1]
  refine Finset.sum_nbij' (fun a => univ.filter (fun i => a i = true))
    (fun S i => decide (i ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_filter] at ha
    rw [mem_filter]
    exact ⟨mem_univ _, ha.2⟩
  · intro S hS
    rw [mem_filter] at hS
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    replace hS := hS.2
    have : univ.filter (fun i => decide (i ∈ S) = true) = S := by ext; simp
    rw [wt, this]; exact hS
  · intro a _; funext i; simp
  · intro S _; ext i; simp
  · intro a _
    have : (fun i => decide (i ∈ univ.filter (fun i => a i = true))) = a := by funext i; simp
    rw [this]

/-- **Lemma LOW**, Boolean form: for `f : {0,1}^σ → {0,1}` vanishing below weight `N`, the
degree-`N` component of its multilinear representation is `∑_{|S| = N, f(1_S) = 1} ∏_{i∈S} X_i`. -/
theorem low_component_bool (f : (σ → Bool) → Bool) (N : ℕ)
    (hf : ∀ a, wt a < N → f a = false) :
    homogeneousComponent N (anf (fun a => if f a then (1 : R) else 0)) =
      ∑ S ∈ univ.filter (fun S : Finset σ => S.card = N ∧ f (fun i => decide (i ∈ S)) = true),
        ∏ i ∈ S, X i := by
  rw [low_component _ N (fun a ha => by simp [hf a ha]), Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h1 : S.card = N <;> by_cases h2 : f (fun i => decide (i ∈ S)) = true <;> simp [h1, h2]

end BP
