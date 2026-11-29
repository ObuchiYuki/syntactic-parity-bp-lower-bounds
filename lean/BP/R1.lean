import BP.Paths

/-!
# Lemma R1 (STATEMENTS.md item 12)

For a syntactic read-once program `G`, any `W` and `1 ≤ m ≤ |W|`, `f_G` is a sum of
`L ≤ max 1 S` products `g λ · h λ` over cuts `A λ` with `|A λ ∩ W| = m` (over `ZMod 2`).

Deviation: STATEMENTS.md says `L ≤ S`. This fails for the edgeless program with `s = t`
(`S = 0`, `f ≡ 1`, see `r1_bound_needs_max`); for `S ≥ 1` the bound is `L ≤ S`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace BP

open Finset

namespace PBP

variable {n : ℕ} (G : PBP n)

/-! ## Cutting paths at the edge leaving a predecessor-closed set -/

section Cut

variable (U : G.V → Prop) [DecidablePred U] (hU : ∀ e, U (G.dst e) → U (G.src e))
include hU

lemma IsPath.pred_closed {x y : G.V} {p : List G.E} (h : G.IsPath x y p) (hy : U y) : U x := by
  induction p generalizing x with
  | nil => simp at h; rwa [h]
  | cons e q ih =>
    rw [isPath_cons] at h
    rw [← h.1]; exact hU e (ih h.2)

lemma exists_split {u v : G.V} {p : List G.E} (h : G.IsPath u v p) (hu : U u) (hv : ¬ U v) :
    ∃ p₁ e p₂, p = p₁ ++ e :: p₂ ∧ G.IsPath u (G.src e) p₁ ∧ U (G.src e) ∧ ¬ U (G.dst e) ∧
      G.IsPath (G.dst e) v p₂ := by
  induction p generalizing u with
  | nil => simp at h; subst h; exact absurd hu hv
  | cons e q ih =>
    rw [isPath_cons] at h
    by_cases hd : U (G.dst e)
    · obtain ⟨p₁, e', p₂, rfl, h1, h2, h3, h4⟩ := ih h.2 hd
      exact ⟨e :: p₁, e', p₂, rfl, ⟨h.1, h1⟩, h2, h3, h4⟩
    · exact ⟨[], e, q, rfl, by simp [h.1], h.1 ▸ hu, hd, h.2⟩

lemma split_unique {u : G.V} {p₁ p₂ q₁ q₂ : List G.E} {e f : G.E}
    (hp : G.IsPath u (G.src e) p₁) (hq : G.IsPath u (G.src f) q₁)
    (he : U (G.src e)) (he' : ¬ U (G.dst e)) (hf : U (G.src f)) (hf' : ¬ U (G.dst f))
    (heq : p₁ ++ e :: p₂ = q₁ ++ f :: q₂) : p₁ = q₁ ∧ e = f ∧ p₂ = q₂ := by
  rcases List.append_eq_append_iff.1 heq with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · cases a' with
    | nil => simp at h2; exact ⟨by simp, h2.1, h2.2⟩
    | cons x a'' =>
      simp at h2
      obtain ⟨rfl, -⟩ := h2
      obtain ⟨w, hw1, hw2⟩ := (G.isPath_append).1 hq
      rw [isPath_cons] at hw2
      exact absurd (hw2.2.pred_closed G U hU hf) he'
  · cases c' with
    | nil => simp at h2; exact ⟨by simp, h2.1.symm, h2.2.symm⟩
    | cons x c'' =>
      simp at h2
      obtain ⟨rfl, -⟩ := h2
      obtain ⟨w, hw1, hw2⟩ := (G.isPath_append).1 hp
      rw [isPath_cons] at hw2
      exact absurd (hw2.2.pred_closed G U hU he) hf'

/-- Sum over paths classified by the unique edge leaving `U`. -/
lemma sum_paths_cut {M : Type} [AddCommMonoid M] {u v : G.V} (hu : U u) (hv : ¬ U v)
    (w : List G.E → M) :
    ∑ p ∈ G.paths u v, w p =
      ∑ e ∈ univ.filter (fun e => U (G.src e) ∧ ¬ U (G.dst e)),
        ∑ p₁ ∈ G.paths u (G.src e), ∑ p₂ ∈ G.paths (G.dst e) v, w (p₁ ++ e :: p₂) := by
  simp_rw [← Finset.sum_product']
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.2.1 ++ x.1 :: x.2.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_product, mem_paths] at hx
    rw [mem_paths]
    exact hx.2.1.append G (by rw [isPath_cons]; exact ⟨rfl, hx.2.2⟩)
  · intro x hx y hy hxy
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_product, mem_paths] at hx hy
    obtain ⟨h1, h2, h3⟩ := split_unique G U hU hx.2.1 hy.2.1 hx.1.1 hx.1.2 hy.1.1 hy.1.2 hxy
    obtain ⟨e, p₁, p₂⟩ := x
    obtain ⟨f, q₁, q₂⟩ := y
    simp only at h1 h2 h3
    subst h1 h2 h3; rfl
  · intro p hp
    rw [mem_paths] at hp
    obtain ⟨p₁, e, p₂, rfl, h1, h2, h3, h4⟩ := exists_split G U hU hp hu hv
    exact ⟨⟨e, p₁, p₂⟩, by simp [h1, h2, h3, h4], rfl⟩
  · intro x _; rfl

end Cut

/-! ## Variables read before and after a vertex -/

/-- Variables read on a list of edges. -/
noncomputable def pvars (p : List G.E) : Finset (Fin n) :=
  univ.filter (fun i => ∃ e ∈ p, (G.lab e).reads = some i)

/-- Variables read on some `s → u` path. -/
noncomputable def Vpre (u : G.V) : Finset (Fin n) := (G.paths G.s u).biUnion G.pvars

/-- Variables read on some `v → t` path. -/
noncomputable def Vpost (v : G.V) : Finset (Fin n) := (G.paths v G.t).biUnion G.pvars

lemma one_le_count {p : List G.E} {i : Fin n} (h : i ∈ G.pvars p) : 1 ≤ G.count p i := by
  simp only [pvars, mem_filter, mem_univ, true_and] at h
  obtain ⟨e, he, hr⟩ := h
  exact List.countP_pos_iff.2 ⟨e, he, by simpa using hr⟩

lemma pre_post_disjoint (hG : G.ReadOnce) (v : G.V) : Disjoint (G.Vpre v) (G.Vpost v) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [Vpre, Vpost, mem_biUnion, mem_paths] at h1 h2
  obtain ⟨p₁, hp₁, hi₁⟩ := h1
  obtain ⟨p₂, hp₂, hi₂⟩ := h2
  have := hG (p₁ ++ p₂) (hp₁.append G hp₂) i
  rw [count, List.countP_append] at this
  have a1 := G.one_le_count hi₁
  have a2 := G.one_le_count hi₂
  unfold count at a1 a2
  omega

lemma Vpre_mono (e : G.E) : G.Vpre (G.src e) ⊆ G.Vpre (G.dst e) := by
  intro i hi
  simp only [Vpre, mem_biUnion, mem_paths] at hi ⊢
  obtain ⟨p, hp, hi⟩ := hi
  refine ⟨p ++ [e], hp.append G (by simp), ?_⟩
  simp only [pvars, mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨e', he', h⟩ := hi
  exact ⟨e', List.mem_append_left _ he', h⟩

lemma Vpre_s : G.Vpre G.s = ∅ := by
  simp [Vpre, paths_self, pvars]

lemma pvars_cons (e : G.E) (p : List G.E) :
    G.pvars (e :: p) = G.pvars [e] ∪ G.pvars p := by
  ext i; simp [pvars]

lemma pvars_append (p q : List G.E) : G.pvars (p ++ q) = G.pvars p ∪ G.pvars q := by
  ext i; simp [pvars, or_and_right, exists_or]

lemma Vpre_src_union_subset (e : G.E) (h : (G.paths G.s (G.src e)).Nonempty) :
    G.Vpre (G.src e) ∪ G.pvars [e] ⊆ G.Vpre (G.dst e) := by
  refine union_subset (G.Vpre_mono e) ?_
  obtain ⟨p, hp⟩ := h
  rw [mem_paths] at hp
  intro i hi
  simp only [Vpre, mem_biUnion, mem_paths]
  exact ⟨p ++ [e], hp.append G (by simp), by rw [pvars_append]; exact mem_union_right _ hi⟩

/-! ## Forward and backward counts and their dependence sets -/

/-- Indicator of consistency. -/
noncomputable def ind (a : Fin n → Bool) (p : List G.E) : ZMod 2 := if G.Consistent a p then 1 else 0

/-- Parity of consistent `s → u` paths. -/
noncomputable def Fwd (u : G.V) (a : Fin n → Bool) : ZMod 2 := ∑ p ∈ G.paths G.s u, G.ind a p

/-- Parity of consistent `v → t` paths. -/
noncomputable def Bwd (v : G.V) (a : Fin n → Bool) : ZMod 2 := ∑ p ∈ G.paths v G.t, G.ind a p

lemma label_eval_congr (ℓ : Label n) {a b : Fin n → Bool}
    (h : ∀ i, ℓ.reads = some i → a i = b i) : ℓ.eval a = ℓ.eval b := by
  cases ℓ with
  | const c => rfl
  | lit i pos => simp [Label.eval, h i rfl]

lemma ind_congr (p : List G.E) {a b : Fin n → Bool} (h : ∀ i ∈ G.pvars p, a i = b i) :
    G.ind a p = G.ind b p := by
  have : G.Consistent a p ↔ G.Consistent b p := by
    unfold Consistent
    refine forall₂_congr fun e he => ?_
    rw [label_eval_congr (G.lab e) (fun i hi => h i (by simp [pvars]; exact ⟨e, he, hi⟩))]
  simp [ind, this]

lemma ind_append_cons (a : Fin n → Bool) (p₁ : List G.E) (e : G.E) (p₂ : List G.E) :
    G.ind a (p₁ ++ e :: p₂) = G.ind a p₁ * G.ind a [e] * G.ind a p₂ := by
  have h : G.Consistent a (p₁ ++ e :: p₂) ↔
      G.Consistent a p₁ ∧ G.Consistent a [e] ∧ G.Consistent a p₂ := by
    simp only [Consistent, List.forall_mem_append, List.forall_mem_cons, List.mem_singleton,
      forall_eq, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  by_cases h1 : G.Consistent a p₁ <;> by_cases h2 : G.Consistent a [e] <;>
    by_cases h3 : G.Consistent a p₂ <;> simp [ind, h, h1, h2, h3]

lemma Fwd_dep (u : G.V) : DependsOn (G.Fwd u) (G.Vpre u) := by
  intro a b h
  refine Finset.sum_congr rfl fun p hp => G.ind_congr p fun i hi => h i ?_
  simp only [Vpre, mem_biUnion]; exact ⟨p, hp, hi⟩

lemma Bwd_dep (v : G.V) : DependsOn (G.Bwd v) (G.Vpost v) := by
  intro a b h
  refine Finset.sum_congr rfl fun p hp => G.ind_congr p fun i hi => h i ?_
  simp only [Vpost, mem_biUnion]; exact ⟨p, hp, hi⟩

lemma f_eq_Fwd (a : Fin n → Bool) : G.f a = G.Fwd G.t a := G.f_eq_sum a

end PBP

section DependsOnLemmas
variable {n : ℕ}

lemma DependsOn.mono {R : Type} {g : (Fin n → Bool) → R} {A B : Finset (Fin n)}
    (h : DependsOn g A) (hAB : A ⊆ B) : DependsOn g B :=
  fun a b hab => h a b fun i hi => hab i (hAB hi)

lemma dependsOn_const {R : Type} (c : R) (A : Finset (Fin n)) :
    DependsOn (fun _ : Fin n → Bool => c) A := fun _ _ _ => rfl

lemma DependsOn.mul {R : Type} [CommRing R] {g h : (Fin n → Bool) → R} {A : Finset (Fin n)}
    (hg : DependsOn g A) (hh : DependsOn h A) : DependsOn (fun a => g a * h a) A :=
  fun a b hab => by simp only [hg a b hab, hh a b hab]

end DependsOnLemmas

/-! ## Choosing the cut -/

lemma exists_extend (A B W : Finset (Fin n)) (m : ℕ) (hAB : Disjoint A B)
    (hA : (A ∩ W).card ≤ m) (hB : (B ∩ W).card + m ≤ W.card) :
    ∃ A', A ⊆ A' ∧ Disjoint A' B ∧ (A' ∩ W).card = m := by
  classical
  set pool := W \ (A ∪ B)
  have hpool : W.card ≤ pool.card + (A ∩ W).card + (B ∩ W).card := by
    have hsub : W ⊆ pool ∪ (A ∩ W) ∪ (B ∩ W) := by
      intro i hi
      by_cases h1 : i ∈ A
      · simp [hi, h1]
      · by_cases h2 : i ∈ B
        · simp [hi, h2]
        · simp [pool, hi, h1, h2]
    calc W.card ≤ (pool ∪ (A ∩ W) ∪ (B ∩ W)).card := card_le_card hsub
      _ ≤ (pool ∪ (A ∩ W)).card + (B ∩ W).card := card_union_le _ _
      _ ≤ pool.card + (A ∩ W).card + (B ∩ W).card := by
        have := card_union_le pool (A ∩ W); omega
  obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := pool) (n := m - (A ∩ W).card)
    (by omega)
  refine ⟨A ∪ X, subset_union_left, ?_, ?_⟩
  · rw [disjoint_union_left]
    refine ⟨hAB, Finset.disjoint_left.2 fun i hi hiB => ?_⟩
    have := hX hi; simp [pool] at this; exact this.2.2 hiB
  · have hdisj : Disjoint (A ∩ W) X := Finset.disjoint_left.2 fun i hi hiX => by
      have := hX hiX; simp [pool] at this; exact this.2.1 (mem_inter.1 hi).1
    have : (A ∪ X) ∩ W = (A ∩ W) ∪ X := by
      ext i; constructor
      · intro h; simp only [mem_inter, mem_union] at h ⊢
        rcases h.1 with h1 | h1
        · exact Or.inl ⟨h1, h.2⟩
        · exact Or.inr h1
      · intro h; simp only [mem_inter, mem_union] at h ⊢
        rcases h with h | h
        · exact ⟨Or.inl h.1, h.2⟩
        · exact ⟨Or.inr h, by have := hX h; simp [pool] at this; exact this.1⟩
    rw [this, card_union_of_disjoint hdisj, hXc]; omega

/-- Repackaging a finite sum of products indexed by a finset as a `RankOneSum`. -/
lemma rankOneSum_of_finset {R : Type} [CommRing R] {ι : Type} (s : Finset ι)
    (F : (Fin n → Bool) → R) (g h : ι → (Fin n → Bool) → R) (A : ι → Finset (Fin n))
    (hg : ∀ i ∈ s, DependsOn (g i) (A i)) (hh : ∀ i ∈ s, DependsOn (h i) (A i)ᶜ)
    (hF : ∀ a, F a = ∑ i ∈ s, g i a * h i a) :
    ∃ A' : Fin s.card → Finset (Fin n), RankOneSum F s.card A' ∧ ∀ l, ∃ i ∈ s, A' l = A i := by
  classical
  let eq := s.equivFin
  refine ⟨fun l => A (eq.symm l).1, ⟨fun l => g (eq.symm l).1, fun l => h (eq.symm l).1,
    fun l => hg _ (eq.symm l).2, fun l => hh _ (eq.symm l).2, fun a => ?_⟩,
    fun l => ⟨(eq.symm l).1, (eq.symm l).2, rfl⟩⟩
  rw [hF a, ← Finset.sum_coe_sort s]
  exact (Fintype.sum_equiv eq _ _ (fun x => by simp)).trans rfl

/-- **Lemma R1** (STATEMENTS.md item 12), with `L ≤ max 1 S`. -/
theorem r1 {n : ℕ} (G : PBP n) (hG : G.ReadOnce) (W : Finset (Fin n)) (m : ℕ) (hm1 : 1 ≤ m)
    (hmW : m ≤ W.card) :
    ∃ L ≤ max 1 (Fintype.card G.E), ∃ A : Fin L → Finset (Fin n),
      RankOneSum G.f L A ∧ ∀ l, (A l ∩ W).card = m := by
  classical
  by_cases hcase : (G.Vpre G.t ∩ W).card < m
  · -- Case 1: one term
    obtain ⟨A', hA1, -, hA3⟩ := exists_extend (G.Vpre G.t) ∅ W m (by simp) hcase.le (by simpa)
    obtain ⟨A, hA, hAl⟩ := rankOneSum_of_finset (Finset.univ : Finset Unit) G.f
      (fun _ => G.f) (fun _ _ => 1) (fun _ => A')
      (fun _ _ => fun a b h => by
        rw [G.f_eq_Fwd a, G.f_eq_Fwd b]; exact G.Fwd_dep G.t a b fun i hi => h i (hA1 hi))
      (fun _ _ => dependsOn_const 1 _) (fun a => by simp)
    refine ⟨_, by simp, A, hA, fun l => ?_⟩
    obtain ⟨i, -, hi⟩ := hAl l
    rw [hi, hA3]
  · -- Case 2: classify paths by the edge leaving `U = {φ < m}`
    push_neg at hcase
    let U : G.V → Prop := fun u => (G.Vpre u ∩ W).card < m
    have hU : ∀ e, U (G.dst e) → U (G.src e) := fun e h =>
      lt_of_le_of_lt (card_le_card (inter_subset_inter_right (G.Vpre_mono e))) h
    have hs : U G.s := by simp [U, G.Vpre_s]; omega
    have ht : ¬ U G.t := by simp [U]; omega
    set Ecut := univ.filter (fun e => U (G.src e) ∧ ¬ U (G.dst e))
    -- the cut sets
    let A0 : G.E → Finset (Fin n) := fun e =>
      if (G.paths G.s (G.src e)).Nonempty then G.Vpre (G.src e) ∪ G.pvars [e] else ∅
    have hA0sub : ∀ e, A0 e ⊆ G.Vpre (G.dst e) := by
      intro e; by_cases h : (G.paths G.s (G.src e)).Nonempty
      · simp only [A0, if_pos h]; exact G.Vpre_src_union_subset e h
      · simp [A0, h]
    have hA0W : ∀ e ∈ Ecut, (A0 e ∩ W).card ≤ m := by
      intro e he
      simp only [Ecut, mem_filter, mem_univ, true_and, U] at he
      by_cases h : (G.paths G.s (G.src e)).Nonempty
      · simp only [A0, if_pos h, union_inter_distrib_right]
        refine (card_union_le _ _).trans ?_
        have : (G.pvars [e] ∩ W).card ≤ 1 := by
          refine (card_le_card inter_subset_left).trans ?_
          rw [Finset.card_le_one]
          intro i hi j hj
          simp [PBP.pvars] at hi hj; rw [hi] at hj; exact Option.some_injective _ hj
        omega
      · simp [A0, h]
    have hBW : ∀ e ∈ Ecut, (G.Vpost (G.dst e) ∩ W).card + m ≤ W.card := by
      intro e he
      simp only [Ecut, mem_filter, mem_univ, true_and, U, not_lt] at he
      have hd := G.pre_post_disjoint hG (G.dst e)
      have : (G.Vpost (G.dst e) ∩ W).card + (G.Vpre (G.dst e) ∩ W).card ≤ W.card := by
        rw [← card_union_of_disjoint (Finset.disjoint_of_subset_left inter_subset_left
          (Finset.disjoint_of_subset_right inter_subset_left hd.symm))]
        exact card_le_card (union_subset inter_subset_right inter_subset_right)
      omega
    have hext : ∀ e ∈ Ecut, ∃ A', A0 e ⊆ A' ∧ Disjoint A' (G.Vpost (G.dst e)) ∧
        (A' ∩ W).card = m := fun e he =>
      exists_extend _ _ W m (Finset.disjoint_of_subset_left (hA0sub e)
        (G.pre_post_disjoint hG (G.dst e))) (hA0W e he) (hBW e he)
    choose! Acut hAc1 hAc2 hAc3 using hext
    -- the products
    let g : G.E → (Fin n → Bool) → ZMod 2 := fun e a => G.Fwd (G.src e) a * G.ind a [e]
    let h : G.E → (Fin n → Bool) → ZMod 2 := fun e a => G.Bwd (G.dst e) a
    have hgdep : ∀ e ∈ Ecut, DependsOn (g e) (Acut e) := by
      intro e he
      refine DependsOn.mono ?_ (hAc1 e he)
      by_cases hne : (G.paths G.s (G.src e)).Nonempty
      · simp only [A0, if_pos hne]
        refine DependsOn.mul (DependsOn.mono (G.Fwd_dep _) subset_union_left) ?_
        intro a b hab
        exact G.ind_congr [e] fun i hi => hab i (mem_union_right _ hi)
      · have h0 : ∀ a, g e a = 0 := by
          intro a
          simp only [g, PBP.Fwd, Finset.not_nonempty_iff_eq_empty.1 hne, sum_empty, zero_mul]
        intro a b _; rw [h0, h0]
    have hhdep : ∀ e ∈ Ecut, DependsOn (h e) (Acut e)ᶜ := by
      intro e he
      refine DependsOn.mono (G.Bwd_dep _) ?_
      intro i hi
      rw [mem_compl]
      exact Finset.disjoint_right.1 (hAc2 e he) hi
    have hsum : ∀ a, G.f a = ∑ e ∈ Ecut, g e a * h e a := by
      intro a
      rw [G.f_eq_Fwd, PBP.Fwd, G.sum_paths_cut U hU hs ht]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [g, h, PBP.Fwd, PBP.Bwd, Finset.sum_mul, Finset.mul_sum, G.ind_append_cons]
      exact Finset.sum_comm
    obtain ⟨A, hA, hAl⟩ := rankOneSum_of_finset Ecut G.f g h Acut hgdep hhdep hsum
    refine ⟨Ecut.card, (card_le_univ _).trans (le_max_right _ _), A, hA, fun l => ?_⟩
    obtain ⟨e, he, hel⟩ := hAl l
    rw [hel, hAc3 e he]

/-- The `max 1` in `r1` is needed: the edgeless program with `s = t` computes `1`, which is not
a sum of zero terms. -/
lemma r1_bound_needs_max :
    ∃ G : PBP 1, Fintype.card G.E = 0 ∧ ¬ ∃ A : Fin 0 → Finset (Fin 1), RankOneSum G.f 0 A := by
  refine ⟨⟨Unit, Empty, Empty.elim, Empty.elim, Empty.elim, (), (), fun _ => 0,
    fun e => e.elim⟩, by simp, ?_⟩
  rintro ⟨A, g, h, -, -, hF⟩
  have := hF (fun _ => true)
  rw [PBP.f_eq_sum, PBP.paths_self] at this
  simp [PBP.Consistent] at this

/-- **Lemma R1**, corollary shape: `W = univ`, `m = ⌊n/2⌋`, `n ≥ 2`: every cut is balanced. -/
theorem r1_balanced {n : ℕ} (G : PBP n) (hG : G.ReadOnce) (hn : 2 ≤ n) :
    ∃ L ≤ max 1 (Fintype.card G.E), ∃ A : Fin L → Finset (Fin n),
      RankOneSum G.f L A ∧ ∀ l, n ≤ 3 * (A l).card ∧ n ≤ 3 * (n - (A l).card) := by
  obtain ⟨L, hL, A, hA, hm⟩ := r1 G hG univ (n / 2) (by omega) (by simp; omega)
  refine ⟨L, hL, A, hA, fun l => ?_⟩
  have := hm l
  rw [inter_univ] at this
  omega

end BP
