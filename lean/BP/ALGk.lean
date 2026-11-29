import BP.ALGkCirc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Lemma ALG-k′ (STATEMENTS.md item 17), for programs

For a syntactic `(1,+k)` parity branching program with `S` edges there is a straight-line program
over `ZMod 2` (add and mul only) of length at most `(n+1)^k · 3^(k+1) · (3S+2)` whose output is
`anf f_G`. (The proof gives `3^k`; we prove the sharper bound `(n+1)^k · 3^k · (3S+2)`.)

Core identity: `Δ_i (X_i^a m) = 0` for `a ≤ 1` and `(X_i + X_i^a) m` for `a ≥ 2` (`delta_fac`);
`ML_k P = ∑_{|T| ≤ k} Δ_T P` is multilinear and agrees with `P` on `{0,1}^n` when every monomial
of `P` has at most `k` exponents `≥ 2` (Lemma ML).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace BP

open MvPolynomial Finset

variable {n : ℕ}

local notation "P2" => MvPolynomial (Fin n) (ZMod 2)

lemma two_eq_zero_P2 : (2 : P2) = 0 := by
  rw [show (2 : P2) = C 2 from (map_ofNat C 2).symm, show (2 : ZMod 2) = 0 from rfl, map_zero]

lemma sub_X_ne {i j : Fin n} (c : ZMod 2) (h : j ≠ i) : sub i c (X j : P2) = X j := by
  simp [sub, h]

lemma sub_X_self (i : Fin n) (c : ZMod 2) : sub i c (X i : P2) = C c := by
  simp [sub]

lemma sub_C (i : Fin n) (c r : ZMod 2) : sub i c (C r : P2) = C r := by
  simp [sub]

/-! ## Linearity of `Δ` -/

lemma delta_add (i : Fin n) (p q : P2) : delta i (p + q) = delta i p + delta i q := by
  simp only [delta, map_add]; ring

lemma delta_C_mul (i : Fin n) (r : ZMod 2) (p : P2) : delta i (C r * p) = C r * delta i p := by
  simp only [delta, map_mul, sub_C]; ring

lemma delta_zero (i : Fin n) : delta i (0 : P2) = 0 := by simp [delta]

lemma deltaL_add (L : List (Fin n)) (p q : P2) : deltaL L (p + q) = deltaL L p + deltaL L q := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [deltaL, ih, delta_add]

lemma deltaL_C_mul (L : List (Fin n)) (r : ZMod 2) (p : P2) :
    deltaL L (C r * p) = C r * deltaL L p := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [deltaL, ih, delta_C_mul]

lemma deltaL_zero (L : List (Fin n)) : deltaL L (0 : P2) = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [deltaL, ih, delta_zero]

lemma deltaL_sum {ι : Type} (s : Finset ι) (L : List (Fin n)) (F : ι → P2) :
    deltaL L (∑ x ∈ s, F x) = ∑ x ∈ s, deltaL L (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deltaL_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, deltaL_add, ih]

/-! ## `Δ` on products of one-variable factors -/

/-- The factor at `j`: `X_j + X_j^{a_j}` if `j ∈ T`, else `X_j^{a_j}`. -/
noncomputable def fac (a : Fin n → ℕ) (T : Finset (Fin n)) (j : Fin n) : P2 :=
  if j ∈ T then X j + X j ^ a j else X j ^ a j

lemma sub_fac_ne (a : Fin n → ℕ) (T : Finset (Fin n)) {i j : Fin n} (c : ZMod 2) (h : j ≠ i) :
    sub i c (fac a T j) = fac a T j := by
  unfold fac; split_ifs <;> simp [map_add, map_pow, sub_X_ne c h]

lemma delta_fac (a : Fin n → ℕ) (T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T) :
    delta i (∏ j, fac a T j) = if 2 ≤ a i then ∏ j, fac a (insert i T) j else 0 := by
  set R := ∏ j ∈ univ.erase i, fac a T j with hRdef
  have hsplit : ∀ T' : Finset (Fin n), ∏ j, fac a T' j = fac a T' i * ∏ j ∈ univ.erase i, fac a T' j :=
    fun T' => (mul_prod_erase univ _ (mem_univ i)).symm
  have hsubR : ∀ c, sub i c R = R := by
    intro c; rw [map_prod]
    exact prod_congr rfl fun j hj => sub_fac_ne a T c (ne_of_mem_erase hj)
  have hR' : ∏ j ∈ univ.erase i, fac a (insert i T) j = R := by
    refine prod_congr rfl fun j hj => ?_
    have := ne_of_mem_erase hj
    simp [fac, this]
  rw [hsplit, hsplit, hR']
  simp only [← hRdef]
  have hfi : fac a T i = X i ^ a i := by simp [fac, hi]
  have hfi' : fac a (insert i T) i = X i + X i ^ a i := by simp [fac]
  rw [hfi, hfi']
  simp only [delta, map_mul, map_pow, sub_X_self, hsubR]
  have h2 := two_eq_zero_P2 (n := n)
  rcases Nat.lt_or_ge (a i) 2 with ha | ha
  · rw [if_neg (by omega)]
    interval_cases h : a i
    · simp only [pow_zero, map_one]
      linear_combination (R + X i * R) * h2
    · simp only [pow_one, map_zero, map_one]
      linear_combination (X i * R) * h2
  · rw [if_pos ha]
    have h0 : (C 0 : P2) ^ a i = 0 := by rw [map_zero]; exact zero_pow (by omega)
    rw [h0, map_one, one_pow]
    ring

lemma deltaL_fac (a : Fin n → ℕ) (L : List (Fin n)) (hL : L.Nodup) :
    deltaL L (∏ j, fac a ∅ j) = if ∀ i ∈ L, 2 ≤ a i then ∏ j, fac a L.toFinset j else 0 := by
  induction L with
  | nil => simp [deltaL]
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    simp only [deltaL, ih hL.2]
    by_cases hc : ∀ i ∈ L, 2 ≤ a i
    · rw [if_pos hc, delta_fac a _ i (by simpa using hL.1)]
      by_cases hi : 2 ≤ a i
      · rw [if_pos hi, if_pos (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hi
          · exact hc x hx), List.toFinset_cons]
      · rw [if_neg hi, if_neg (fun h => hi (h i (by simp)))]
    · rw [if_neg hc, delta_zero, if_neg (fun h => hc fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ## The operator `ML_k` -/

/-- `ML_k Q = ∑_{|T| ≤ k} Δ_T Q`. -/
noncomputable def MLk (k : ℕ) (Q : P2) : P2 :=
  ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card ≤ k), deltaL (T.sort (· ≤ ·)) Q

/-- The monomial `∏ X_j^{a_j}`. -/
noncomputable def mono (a : Fin n → ℕ) : P2 := ∏ j, X j ^ a j

lemma mono_eq_fac (a : Fin n → ℕ) : mono a = ∏ j, fac a ∅ j := by simp [mono, fac]

lemma deltaT_mono (a : Fin n → ℕ) (T : Finset (Fin n)) :
    deltaL (T.sort (· ≤ ·)) (mono a) = if ∀ i ∈ T, 2 ≤ a i then ∏ j, fac a T j else 0 := by
  rw [mono_eq_fac, deltaL_fac a _ (sort_nodup _ _), sort_toFinset]
  simp only [mem_sort]

lemma eval_bool_mem (b : Fin n → Bool) (j : Fin n) :
    (boolPt b j : ZMod 2) = 0 ∨ (boolPt b j : ZMod 2) = 1 := by
  unfold boolPt; split_ifs <;> simp

lemma eval_MLk_mono (k : ℕ) (a : Fin n → ℕ) (b : Fin n → Bool) :
    eval (boolPt b) (MLk k (mono a)) = eval (boolPt b) (mono a) := by
  rw [MLk, map_sum, ← add_sum_erase _ _ (by simp : (∅ : Finset (Fin n)) ∈ _)]
  have h0 : deltaL ((∅ : Finset (Fin n)).sort (· ≤ ·)) (mono a) = mono a := by simp [deltaL]
  rw [h0]
  conv_rhs => rw [← add_zero (eval (boolPt b) (mono a))]
  congr 1
  refine sum_eq_zero fun T hT => ?_
  have hT0 : T ≠ ∅ := ne_of_mem_erase hT
  rw [deltaT_mono]
  split_ifs with hc
  · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hT0
    rw [map_prod]
    refine prod_eq_zero (mem_univ i) ?_
    simp only [fac, if_pos hi, map_add, map_pow, eval_X]
    have := hc i hi
    rcases eval_bool_mem b i with h | h <;> rw [h]
    · rw [zero_pow (by omega)]; simp
    · rw [one_pow]; rfl
  · simp

lemma mono_mem_X_pow_bounded (j : Fin n) (e : ℕ) (he : e ≤ 1) :
    Bounded (X j ^ e : P2) (Pi.single j 1) := by
  interval_cases e
  · simpa using (bounded_C (σ := Fin n) (1 : ZMod 2) 0).mono (fun _ => Nat.zero_le _)
  · simpa using bounded_X (R := ZMod 2) j

lemma MLk_mono_multilinear (k : ℕ) (a : Fin n → ℕ)
    (ha : (univ.filter (fun i => 2 ≤ a i)).card ≤ k) : Multilinear (MLk k (mono a)) := by
  classical
  set Qd := univ.filter (fun i => 2 ≤ a i)
  have hterm : ∀ T, deltaL (T.sort (· ≤ ·)) (mono a) =
      if T ⊆ Qd then ∏ j, fac a T j else 0 := by
    intro T; rw [deltaT_mono]
    congr 1; apply propext; constructor
    · intro h i hi; simpa [Qd] using h i hi
    · intro h i hi; simpa [Qd] using h hi
  have hsum : MLk k (mono a) = ∑ T ∈ Qd.powerset, ∏ j, fac a T j := by
    rw [MLk]; simp_rw [hterm]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T; simp only [mem_filter, mem_univ, true_and, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨(card_le_card h).trans ha, h⟩⟩
  have hsplit : ∀ T ∈ Qd.powerset, ∏ j, fac a T j =
      ((∏ j ∈ T, (X j + X j ^ a j)) * ∏ j ∈ Qd \ T, X j ^ a j) * ∏ j ∈ Qdᶜ, X j ^ a j := by
    intro T hT
    rw [mem_powerset] at hT
    rw [← prod_mul_prod_compl Qd]
    congr 1
    · rw [show (∏ j ∈ Qd, fac a T j) = ∏ j ∈ Qd, (if j ∈ T then X j + X j ^ a j else X j ^ a j)
        from rfl, prod_ite]
      congr 1
      · congr 1; ext j; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
      · congr 1; ext j; simp [mem_sdiff]
    · refine prod_congr rfl fun j hj => ?_
      have : j ∉ T := fun h => (mem_compl.1 hj) (hT h)
      simp [fac, this]
  have hval : MLk k (mono a) = (∏ j ∈ Qd, X j) * ∏ j ∈ Qdᶜ, X j ^ a j := by
    rw [hsum, sum_congr rfl hsplit, ← sum_mul, ← prod_add]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    linear_combination (X j ^ a j) * two_eq_zero_P2 (n := n)
  rw [hval]
  have hb : (fun i => 1) = ∑ j ∈ Qd, (Pi.single j 1 : Fin n → ℕ) + ∑ j ∈ Qdᶜ, Pi.single j 1 := by
    rw [sum_add_sum_compl]; funext i; simp [Finset.sum_apply, Pi.single_apply]
  unfold Multilinear
  have : (1 : Fin n → ℕ) = fun _ => 1 := rfl
  rw [this, hb]
  refine (Bounded.prod Qd fun j _ => bounded_X j).mul (Bounded.prod Qdᶜ fun j hj => ?_)
  refine mono_mem_X_pow_bounded j (a j) ?_
  have : ¬ 2 ≤ a j := by simpa [Qd] using hj
  omega

/-! ## Lemma ML -/

lemma monomial_eq_mono (d : Fin n →₀ ℕ) (r : ZMod 2) : monomial d r = C r * mono (⇑d) := by
  rw [monomial_eq, mono, Finsupp.prod_fintype]
  intro i; simp

/-- **Lemma ML.** If every monomial of `P` has at most `k` exponents `≥ 2`, then `ML_k P` is
multilinear and agrees with `P` on Boolean points. -/
lemma lemma_ML (k : ℕ) (P : P2)
    (hP : ∀ d ∈ P.support, (univ.filter (fun i => 2 ≤ d i)).card ≤ k) :
    Multilinear (MLk k P) ∧ ∀ b : Fin n → Bool, eval (boolPt b) (MLk k P) = eval (boolPt b) P := by
  have hexp : P = ∑ d ∈ P.support, C (P.coeff d) * mono (⇑d) := by
    conv_lhs => rw [as_sum P]
    exact sum_congr rfl fun d _ => monomial_eq_mono d _
  have hML : MLk k P = ∑ d ∈ P.support, C (P.coeff d) * MLk k (mono (⇑d)) := by
    conv_lhs => rw [hexp, MLk]
    simp_rw [deltaL_sum, deltaL_C_mul]
    rw [sum_comm]
    simp_rw [← mul_sum]
    rfl
  constructor
  · rw [hML]
    exact Bounded.sum _ fun d hd => Bounded.C_mul _ (MLk_mono_multilinear k d (hP d hd))
  · intro b
    rw [hML]
    conv_rhs => rw [hexp]
    simp only [map_sum, map_mul, eval_C, eval_MLk_mono]

/-! ## Lemma ALG-k′ -/

lemma PBP.P_s_rereads {G : PBP n} {k : ℕ} (hG : G.OnePlusK k) :
    ∀ d ∈ (G.P (R := ZMod 2) G.s).support, (univ.filter (fun i => 2 ≤ d i)).card ≤ k := by
  classical
  intro d hd
  rw [PBP.P] at hd
  obtain ⟨p, hp, hdp⟩ := Finset.mem_biUnion.1 (support_sum hd)
  have hb := G.bounded_pathPoly (R := ZMod 2) p d hdp
  refine (card_le_card ?_).trans (hG p ((PBP.mem_paths G).1 hp))
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.trans (hb i)

lemma card_small_sets (k : ℕ) :
    (univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card ≤ (n + 1) ^ k := by
  classical
  let φ : (Fin k → Option (Fin n)) → Finset (Fin n) := fun f => univ.biUnion fun j => (f j).toFinset
  have hsub : univ.filter (fun T : Finset (Fin n) => T.card ≤ k) ⊆ univ.image φ := by
    intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun j => T.toList[j.1]?, ?_⟩
    ext x
    simp only [φ, mem_biUnion, mem_univ, true_and, Option.mem_toFinset, Option.mem_def]
    constructor
    · rintro ⟨j, hj⟩
      exact (mem_toList).1 (List.mem_of_getElem? hj)
    · intro hx
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ((mem_toList).2 hx)
      have hlt : m < T.toList.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
      rw [length_toList] at hlt
      exact ⟨⟨m, by omega⟩, hm⟩
  calc _ ≤ (univ.image φ).card := card_le_card hsub
    _ ≤ (univ : Finset (Fin k → Option (Fin n))).card := card_image_le
    _ = (n + 1) ^ k := by simp

/-- **Lemma ALG-k′**, sharp form (`3^k` in place of `3^(k+1)`): for a syntactic `(1,+k)` program with
`S` edges there is an add/mul straight-line program over `ZMod 2` of length at most
`(n+1)^k · 3^(k+1) · (3S+2)` with output `anf f_G`. -/
theorem alg_k'_sharp (G : PBP n) (k : ℕ) (hG : G.OnePlusK k) :
    ∃ C : SLP (ZMod 2) n, C.AddMulOnly ∧ C.OutLast ∧
      C.size ≤ (n + 1) ^ k * 3 ^ k * (3 * Fintype.card G.E + 2) ∧
      C.output = anf G.f := by
  set g := 3 * Fintype.card G.E
  set P := G.P (R := ZMod 2) G.s
  have hP : Reach g {P} := G.reach_P_s
  obtain ⟨hml, hev⟩ := lemma_ML k P (PBP.P_s_rereads hG)
  have heq : MLk k P = anf G.f :=
    eq_anf_of_multilinear _ hml G.f fun b => by rw [hev, G.eval_P_s]
  set Ts := univ.filter (fun T : Finset (Fin n) => T.card ≤ k)
  have hR := reach_finsum Ts (fun T => deltaL (T.sort (· ≤ ·)) P)
    (fun T => 3 ^ (T.sort (· ≤ ·)).length * (g + 2) - 2)
    (fun T _ => reach_deltaL hP _)
  have hcost : ∑ T ∈ Ts, (3 ^ (T.sort (· ≤ ·)).length * (g + 2) - 2 + 1) ≤
      (n + 1) ^ k * 3 ^ k * (g + 2) := by
    calc _ ≤ ∑ T ∈ Ts, 3 ^ k * (g + 2) := by
          refine sum_le_sum fun T hT => ?_
          simp only [Ts, mem_filter, mem_univ, true_and] at hT
          rw [length_sort]
          have h1 : 3 ^ T.card ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hT
          have h2 : 1 ≤ 3 ^ T.card := Nat.one_le_pow _ _ (by norm_num)
          have : 3 ^ T.card * (g + 2) ≤ 3 ^ k * (g + 2) := Nat.mul_le_mul_right _ h1
          have : 2 ≤ 3 ^ T.card * (g + 2) := by nlinarith
          omega
      _ = Ts.card * (3 ^ k * (g + 2)) := by rw [sum_const, smul_eq_mul]
      _ ≤ (n + 1) ^ k * (3 ^ k * (g + 2)) := Nat.mul_le_mul_right _ (card_small_sets k)
      _ = (n + 1) ^ k * 3 ^ k * (g + 2) := by ring
  have := (hR.mono hcost le_rfl).toSLP
  rw [← heq]
  exact this

/-- **Lemma ALG-k′** (STATEMENTS.md item 17), programs: for a syntactic `(1,+k)` program with
`S` edges there is an add/mul straight-line program over `ZMod 2` of length at most
`(n+1)^k · 3^(k+1) · (3S+2)` with output `anf f_G`. -/
theorem alg_k' (G : PBP n) (k : ℕ) (hG : G.OnePlusK k) :
    ∃ C : SLP (ZMod 2) n, C.AddMulOnly ∧ C.OutLast ∧
      C.size ≤ (n + 1) ^ k * 3 ^ (k + 1) * (3 * Fintype.card G.E + 2) ∧
      C.output = anf G.f := by
  obtain ⟨C, h1, h2, h3, h4⟩ := alg_k'_sharp G k hG
  refine ⟨C, h1, h2, h3.trans ?_, h4⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by norm_num)))

end BP
