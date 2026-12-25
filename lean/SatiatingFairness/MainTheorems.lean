import SatiatingFairness.Basic

universe u v

namespace SatiatingFairness

open LOF Classical

section Helpers

variable {K : Type u} [LinearOrderedField K]

theorem filter_length_le_of_imp {α : Type v} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x with
    | true =>
      have hq : q x = true := h x (List.mem_cons_self ..) hp
      simp [hp, hq]
      omega
    | false =>
      cases hq : q x with
      | true => simp [hp, hq]; omega
      | false => simp [hp, hq]; omega

theorem filter_length_lt_of_imp {α : Type v} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    {k : α} (hk : k ∈ l) (hpk : p k = false) (hqk : q k = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    have hrest : ∀ y ∈ xs, p y = true → q y = true :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases List.mem_cons.mp hk with
    | inl heq =>
      subst heq
      have hle := filter_length_le_of_imp xs p q hrest
      simp [hpk, hqk]
      omega
    | inr hmem =>
      have hlt := ih hrest hmem
      cases hp : p x with
      | true =>
        have hq : q x = true := h x (List.mem_cons_self ..) hp
        simp [hp, hq]
        omega
      | false =>
        cases hq : q x with
        | true => simp [hp, hq]; omega
        | false => simp [hp, hq]; omega

theorem filter_eq_of_eq {α : Type v} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) :
    l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [List.filter_cons, hx, hxs]

theorem filter_length_le_length {α : Type v} (l : List α) (p : α → Bool) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

theorem posAgents_eq_of_iff {n m : Nat} {v : Fin n → Valuation K m} {A B : Allocation n m}
    (h : ∀ j : Fin n, ((0 : K) < v j (Allocation.bundle A j)) ↔ ((0 : K) < v j (Allocation.bundle B j))) :
    posAgents v A = posAgents v B := by
  apply filter_eq_of_eq
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp [h j]

theorem posCount_le_of_imp {n m : Nat} {v : Fin n → Valuation K m} {A B : Allocation n m}
    (h : ∀ j : Fin n, (0 : K) < v j (Allocation.bundle A j) → (0 : K) < v j (Allocation.bundle B j)) :
    posCount v A ≤ posCount v B := by
  apply filter_length_le_of_imp
  intro j _ hj
  simp only [decide_eq_true_eq] at hj ⊢
  exact h j hj

theorem posCount_lt_of_imp {n m : Nat} {v : Fin n → Valuation K m} {A B : Allocation n m}
    (h : ∀ j : Fin n, (0 : K) < v j (Allocation.bundle A j) → (0 : K) < v j (Allocation.bundle B j))
    {k : Fin n} (hA : ¬ (0 : K) < v k (Allocation.bundle A k))
    (hB : (0 : K) < v k (Allocation.bundle B k)) :
    posCount v A < posCount v B := by
  apply filter_length_lt_of_imp (k := k)
  · intro j _ hj
    simp only [decide_eq_true_eq] at hj ⊢
    exact h j hj
  · exact List.mem_finRange k
  · simp [hA]
  · simp [hB]

/-- Extracting two distinct agents `i ≠ j` from `posProd` over `posAgents`. -/
theorem posProd_extract_pair {n m : Nat} {v : Fin n → Valuation K m} {A : Allocation n m}
    {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ posAgents v A) (hj : j ∈ posAgents v A) :
    posProd v A =
      v i (Allocation.bundle A i) *
        (v j (Allocation.bundle A j) *
          listProd (((posAgents v A).filter (fun x => decide (x ≠ i))).filter (fun x => decide (x ≠ j)))
            (fun x => v x (Allocation.bundle A x))) := by
  unfold posProd
  rw [listProd_erase_mul (nodup_posAgents v A) hi]
  have hnd1 : ((posAgents v A).filter (fun x => decide (x ≠ i))).Nodup :=
    (nodup_posAgents v A).filter _
  have hj1 : j ∈ (posAgents v A).filter (fun x => decide (x ≠ i)) := by
    simp [List.mem_filter, hj, hij.symm]
  rw [listProd_erase_mul hnd1 hj1]


theorem filter_length_add_not {α : Type v} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

theorem length_filter_ne_finRange (n : Nat) (i : Fin n) :
    ((List.finRange n).filter (fun j => decide (j ≠ i))).length + 1 = n := by
  have hcard := List.length_finRange (n := n)
  have hsplit := filter_length_add_not (List.finRange n) (fun j => decide (j ≠ i))
  have hsingle : ((List.finRange n).filter (fun j => !decide (j ≠ i))) = [i] := by
    have hnd := List.nodup_finRange n
    have hsub : ∀ x ∈ (List.finRange n).filter (fun j => !decide (j ≠ i)), x = i := by
      intro x hx
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hx
      exact hx.2
    have hin : i ∈ (List.finRange n).filter (fun j => !decide (j ≠ i)) := by
      simp [List.mem_filter, List.mem_finRange]
    have hndf := hnd.filter (fun j => !decide (j ≠ i))
    cases hf : (List.finRange n).filter (fun j => !decide (j ≠ i)) with
    | nil => rw [hf] at hin; cases hin
    | cons x xs =>
      rw [hf] at hsub hndf
      have hxi : x = i := hsub x (List.mem_cons_self ..)
      subst hxi
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hyi : y = x := hsub y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst hyi
        exact False.elim ((List.nodup_cons.mp hndf).1 (List.mem_cons_self ..))
  rw [hsingle, List.length_singleton, hcard] at hsplit
  exact hsplit

end Helpers

section MainProofs

variable {K : Type u} [LinearOrderedField K] {n m : Nat}

/-! ### Theorem 1: MNW implies Pareto Optimality (PO) -/

/-- **Theorem 1 (`MNW => PO`).** For any profile of non-negative valuations over a linearly
    ordered field `K`, every Maximum Nash Welfare allocation is Pareto-optimal. -/
theorem mnw_is_po {v : Fin n → Valuation K m}
    (hnn : ∀ i S, (0 : K) ≤ v i S)
    {A : Allocation n m} (hA : IsMNW v A) :
    IsPO v A := by
  intro B ⟨hle, k, hlt⟩
  have himp : ∀ j : Fin n, (0 : K) < v j (Allocation.bundle A j) → (0 : K) < v j (Allocation.bundle B j) :=
    fun j hj => lt_of_lt_of_le hj (hle j)
  by_cases hk : (0 : K) < v k (Allocation.bundle A k)
  · have hcnt_le : posCount v A ≤ posCount v B := posCount_le_of_imp himp
    cases hA B with
    | inl hB_lt => omega
    | inr hBeq =>
      have hsame_pos : ∀ j : Fin n,
          ((0 : K) < v j (Allocation.bundle A j)) ↔ ((0 : K) < v j (Allocation.bundle B j)) := by
        intro j
        constructor
        · exact himp j
        · intro hjB
          apply Classical.byContradiction; intro hjA
          have hstrict := posCount_lt_of_imp himp hjA hjB
          omega
      have hagents_eq : posAgents v A = posAgents v B := posAgents_eq_of_iff hsame_pos
      have hprod_lt : posProd v A < posProd v B := by
        unfold posProd
        rw [← hagents_eq]
        apply listProd_lt_listProd
        · intro x hx; exact mem_posAgents.mp hx
        · intro x _; exact hle x
        · exact mem_posAgents.mpr hk
        · exact hlt
      exact not_le_of_lt hprod_lt hBeq.2
  · have hkB : (0 : K) < v k (Allocation.bundle B k) :=
      lt_of_le_of_lt (hnn k (Allocation.bundle A k)) hlt
    have hcnt_lt : posCount v A < posCount v B := posCount_lt_of_imp himp hk hkB
    cases hA B with
    | inl hB_lt => omega
    | inr hBeq => omega

/-! ### Core Structural Lemmas (Positive-Marginal Filtering `G_i^+`) -/

/-- The set `G_i^+(A)` of goods external to agent `i`'s bundle having strictly positive
    marginal value for `i` when added to `A_i`. -/
noncomputable def posExtGoods (vi : Valuation K m) (S : Bundle m) : Bundle m :=
  fun g => !S g && decide ((0 : K) < marginalSingle vi g S)

theorem mem_posExtGoods {vi : Valuation K m} {S : Bundle m} {g : Fin m} :
    posExtGoods vi S g = true ↔ S g = false ∧ (0 : K) < marginalSingle vi g S := by
  simp [posExtGoods]

/-- **Lemma A (`G_i^+` truncation).** For any submodular valuation `v_i` and any bundle `T`
    disjoint from `S`,
    `v_i(T | S) ≤ ∑_{g ∈ T ∩ G_i^+(S)} v_i(g | S)`. -/
theorem lemmaA_posExt_truncation {vi : Valuation K m} (hsm : IsSubmodular vi)
    {T S : Bundle m} (hdisj : Bundle.Disjoint T S) :
    marginal vi T S ≤
      listSum (Bundle.elems (Bundle.inter T (posExtGoods vi S))) (fun g => marginalSingle vi g S) := by
  have h1 := submodular_marginal_le_sum hsm hdisj
  have hfilt : Bundle.elems (Bundle.inter T (posExtGoods vi S)) =
      (Bundle.elems T).filter (fun g => decide ((0 : K) < marginalSingle vi g S)) := by
    simp only [Bundle.elems, List.filter_filter]
    apply filter_eq_of_eq
    intro g _
    cases hTg : T g with
    | false => simp [Bundle.inter, hTg]
    | true =>
      have hSg : S g = false := hdisj g hTg
      simp [Bundle.inter, posExtGoods, hTg, hSg]
  rw [hfilt]
  have hsplit := listSum_filter_add_filter_not (Bundle.elems T)
    (fun g => decide ((0 : K) < marginalSingle vi g S)) (fun g => marginalSingle vi g S)
  have hnonpos : listSum ((Bundle.elems T).filter (fun g => !decide ((0 : K) < marginalSingle vi g S)))
      (fun g => marginalSingle vi g S) ≤ 0 := by
    have hle : listSum ((Bundle.elems T).filter (fun g => !decide ((0 : K) < marginalSingle vi g S)))
        (fun g => marginalSingle vi g S) ≤
        listSum ((Bundle.elems T).filter (fun g => !decide ((0 : K) < marginalSingle vi g S)))
          (fun _ => (0 : K)) := by
      apply listSum_le_listSum
      intro g hg
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hg
      cases le_or_gt (marginalSingle vi g S) 0 with
      | inl h => exact h
      | inr hgt => exact False.elim (hg.2 hgt)
    have hzero : listSum ((Bundle.elems T).filter (fun g => !decide ((0 : K) < marginalSingle vi g S)))
        (fun _ => (0 : K)) = 0 := by
      rw [listSum_const, mul_zero]
    rw [hzero] at hle
    exact hle
  have h2 : listSum (Bundle.elems T) (fun g => marginalSingle vi g S) ≤
      listSum ((Bundle.elems T).filter (fun g => decide ((0 : K) < marginalSingle vi g S)))
        (fun g => marginalSingle vi g S) := by
    rw [← hsplit]
    have hadd := LinearOrderedField.add_le_add_left hnonpos
      (listSum ((Bundle.elems T).filter (fun g => decide ((0 : K) < marginalSingle vi g S)))
        (fun g => marginalSingle vi g S))
    rw [add_zero] at hadd
    exact hadd
  exact LinearOrderedField.le_trans h1 h2

/-- **Lemma B (Positive-marginal owners belong to `N_e`).** Under any MNW allocation `A` for
    non-negative valuations, if `g ∈ G_i^+(A_i)`, then its owner `j = A(g)` has `v_j(A_j) > 0`. -/
theorem lemmaB_owner_in_posAgents {v : Fin n → Valuation K m}
    (hnn : ∀ k S, (0 : K) ≤ v k S)
    {A : Allocation n m} (hA : IsMNW v A)
    {i : Fin n} {g : Fin m} (hg : posExtGoods (v i) (Allocation.bundle A i) g = true) :
    (0 : K) < v (A g) (Allocation.bundle A (A g)) := by
  have ⟨hgi_false, hmg_pos⟩ := mem_posExtGoods.mp hg
  have hne : A g ≠ i := by
    intro heq
    simp [Allocation.bundle, heq] at hgi_false
  let B := Allocation.transfer A g i
  have hBi : v i (Allocation.bundle B i) = v i (Bundle.insert g (Allocation.bundle A i)) := by
    simp [B, Allocation.bundle_transfer_target]
  have hAi_lt : v i (Allocation.bundle A i) < v i (Allocation.bundle B i) := by
    rw [hBi]
    exact sub_pos.mp hmg_pos
  have hBi_pos : (0 : K) < v i (Allocation.bundle B i) :=
    lt_of_le_of_lt (hnn i (Allocation.bundle A i)) hAi_lt
  apply Classical.byContradiction; intro hnotpos
  have hj_zero : v (A g) (Allocation.bundle A (A g)) ≤ 0 := by
    cases le_or_gt (v (A g) (Allocation.bundle A (A g))) 0 with
    | inl h => exact h
    | inr h => exact False.elim (hnotpos h)
  have himp : ∀ k : Fin n, (0 : K) < v k (Allocation.bundle A k) → (0 : K) < v k (Allocation.bundle B k) := by
    intro k hk
    by_cases hki : k = i
    · subst hki; exact hBi_pos
    · by_cases hkj : k = A g
      · subst hkj; exact False.elim (hnotpos hk)
      · rw [Allocation.bundle_transfer_other A g hki hkj]; exact hk
  by_cases hi_pos : (0 : K) < v i (Allocation.bundle A i)
  · by_cases hjB_pos : (0 : K) < v (A g) (Allocation.bundle B (A g))
    · have hlt := posCount_lt_of_imp himp hnotpos hjB_pos
      cases hA B with
      | inl h => omega
      | inr h => omega
    · have hsame : ∀ k : Fin n,
          ((0 : K) < v k (Allocation.bundle A k)) ↔ ((0 : K) < v k (Allocation.bundle B k)) := by
        intro k
        constructor
        · exact himp k
        · intro hkB
          by_cases hki : k = i
          · subst hki; exact hi_pos
          · by_cases hkj : k = A g
            · subst hkj; exact False.elim (hjB_pos hkB)
            · rw [Allocation.bundle_transfer_other A g hki hkj] at hkB; exact hkB
      have hagents_eq : posAgents v A = posAgents v B := posAgents_eq_of_iff hsame
      have hcnt_eq : posCount v B = posCount v A := by
        unfold posCount; rw [hagents_eq]
      have hprod_lt : posProd v A < posProd v B := by
        unfold posProd
        rw [← hagents_eq]
        apply listProd_lt_listProd
        · intro k hk; exact mem_posAgents.mp hk
        · intro k hk
          by_cases hki : k = i
          · subst hki; exact le_of_lt hAi_lt
          · by_cases hkj : k = A g
            · subst hkj; exact False.elim (hnotpos (mem_posAgents.mp hk))
            · rw [Allocation.bundle_transfer_other A g hki hkj]; exact LinearOrderedField.le_refl _
        · exact mem_posAgents.mpr hi_pos
        · exact hAi_lt
      cases hA B with
      | inl h => omega
      | inr h => exact not_le_of_lt hprod_lt h.2
  · have hlt := posCount_lt_of_imp himp hi_pos hBi_pos
    cases hA B with
    | inl h => omega
    | inr h => omega

/-- **Lemma C.1 (Pairwise MNW swap trade-off).** For `i ∈ N_e(A)`, `g ∈ G_i^+(A_i)`, and
    `j = A(g)` (which belongs to `N_e(A) \ {i}` by Lemma B):
    (1) `v_i(A_i ∪ {g}) · v_j(A_j \ {g}) ≤ v_i(A_i) · v_j(A_j)`,
    (2) `0 < v_j(A_j) - v_j(A_j \ {g})`,
    (3) `v_i(g | A_i) · (v_j(A_j) - Δ) ≤ Δ · v_i(A_i)` and
        `v_i(g | A_i) · v_j(A_j) ≤ v_i(A_i ∪ {g}) · Δ`, where `Δ = v_j(A_j) - v_j(A_j \ {g})`. -/
theorem lemmaC_tradeoff {v : Fin n → Valuation K m}
    (hnn : ∀ k S, (0 : K) ≤ v k S)
    {A : Allocation n m} (hA : IsMNW v A)
    {i : Fin n} (hi_pos : (0 : K) < v i (Allocation.bundle A i))
    {g : Fin m} (hg : posExtGoods (v i) (Allocation.bundle A i) g = true) :
    let j := A g
    let Δ := v j (Allocation.bundle A j) - v j (Bundle.erase g (Allocation.bundle A j))
    (0 : K) < Δ ∧
    marginalSingle (v i) g (Allocation.bundle A i) * v j (Bundle.erase g (Allocation.bundle A j)) ≤
      Δ * v i (Allocation.bundle A i) ∧
    marginalSingle (v i) g (Allocation.bundle A i) * v j (Allocation.bundle A j) ≤
      v i (Bundle.insert g (Allocation.bundle A i)) * Δ := by
  intro j Δ
  have ⟨hgi_false, hmg_pos⟩ := mem_posExtGoods.mp hg
  have hij : i ≠ j := by
    intro heq
    simp [j, Allocation.bundle, heq] at hgi_false
  have hj_pos : (0 : K) < v j (Allocation.bundle A j) := lemmaB_owner_in_posAgents hnn hA hg
  have hAi_lt : v i (Allocation.bundle A i) < v i (Bundle.insert g (Allocation.bundle A i)) :=
    sub_pos.mp hmg_pos
  have hAi_ins_pos : (0 : K) < v i (Bundle.insert g (Allocation.bundle A i)) :=
    lt_trans hi_pos hAi_lt
  have hprod_le : v i (Bundle.insert g (Allocation.bundle A i)) *
      v j (Bundle.erase g (Allocation.bundle A j)) ≤
      v i (Allocation.bundle A i) * v j (Allocation.bundle A j) := by
    cases lt_or_ge (0 : K) (v j (Bundle.erase g (Allocation.bundle A j))) with
    | inr hle0 =>
      have hzero : v j (Bundle.erase g (Allocation.bundle A j)) = 0 :=
        LinearOrderedField.le_antisymm hle0 (hnn j _)
      rw [hzero, mul_zero]
      exact le_of_lt (mul_pos hi_pos hj_pos)
    | inl hjerase_pos =>
      let B := Allocation.transfer A g i
      have hBi : Allocation.bundle B i = Bundle.insert g (Allocation.bundle A i) :=
        Allocation.bundle_transfer_target A g i
      have hBj : Allocation.bundle B j = Bundle.erase g (Allocation.bundle A j) :=
        Allocation.bundle_transfer_source A g hij.symm
      have hsame : ∀ k : Fin n,
          ((0 : K) < v k (Allocation.bundle A k)) ↔ ((0 : K) < v k (Allocation.bundle B k)) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hBi, hi_pos, hAi_ins_pos]
        · by_cases hkj : k = j
          · subst hkj; simp [hBj, hj_pos, hjerase_pos]
          · rw [Allocation.bundle_transfer_other A g hki hkj]
      have hagents_eq : posAgents v A = posAgents v B := posAgents_eq_of_iff hsame
      have hcnt_eq : posCount v B = posCount v A := by
        unfold posCount; rw [hagents_eq]
      have hmnw_prod : posProd v B ≤ posProd v A := by
        cases hA B with
        | inl h => omega
        | inr h => exact h.2
      have hiA : i ∈ posAgents v A := mem_posAgents.mpr hi_pos
      have hjA : j ∈ posAgents v A := mem_posAgents.mpr hj_pos
      have hiB : i ∈ posAgents v B := hagents_eq ▸ hiA
      have hjB : j ∈ posAgents v B := hagents_eq ▸ hjA
      rw [posProd_extract_pair hij hiB hjB, posProd_extract_pair hij hiA hjA] at hmnw_prod
      rw [← hagents_eq, hBi, hBj] at hmnw_prod
      let rest := ((posAgents v A).filter (fun x => decide (x ≠ i))).filter (fun x => decide (x ≠ j))
      have hrest_eq : listProd rest (fun x => v x (Allocation.bundle B x)) =
          listProd rest (fun x => v x (Allocation.bundle A x)) := by
        apply listProd_congr
        intro x hx
        simp only [rest, List.mem_filter, decide_eq_true_eq] at hx
        rw [Allocation.bundle_transfer_other A g hx.1.2 hx.2]
      have hrest_pos : (0 : K) < listProd rest (fun x => v x (Allocation.bundle A x)) := by
        apply listProd_pos
        intro x hx
        simp only [rest, List.mem_filter] at hx
        exact mem_posAgents.mp hx.1.1
      rw [hrest_eq, ← LinearOrderedField.mul_assoc, ← LinearOrderedField.mul_assoc] at hmnw_prod
      exact le_of_mul_le_mul_right hmnw_prod hrest_pos
  have hΔ_pos : (0 : K) < Δ := by
    apply sub_pos.mpr
    cases lt_or_ge (v j (Bundle.erase g (Allocation.bundle A j))) (v j (Allocation.bundle A j)) with
    | inl h => exact h
    | inr hge =>
      have h1 : v i (Allocation.bundle A i) * v j (Allocation.bundle A j) <
          v i (Bundle.insert g (Allocation.bundle A i)) * v j (Allocation.bundle A j) :=
        mul_lt_mul_of_pos_right hAi_lt hj_pos
      have h2 : v i (Bundle.insert g (Allocation.bundle A i)) * v j (Allocation.bundle A j) ≤
          v i (Bundle.insert g (Allocation.bundle A i)) * v j (Bundle.erase g (Allocation.bundle A j)) :=
        mul_le_mul_of_nonneg_left hge (le_of_lt hAi_ins_pos)
      exact False.elim (not_lt_of_le hprod_le (lt_of_lt_of_le h1 h2))
  have hform1 : marginalSingle (v i) g (Allocation.bundle A i) *
      v j (Bundle.erase g (Allocation.bundle A j)) ≤ Δ * v i (Allocation.bundle A i) := by
    have hexp : v i (Bundle.insert g (Allocation.bundle A i)) =
        v i (Allocation.bundle A i) + marginalSingle (v i) g (Allocation.bundle A i) := by
      simp only [marginalSingle]
      rw [LinearOrderedField.add_comm, sub_add_cancel]
    have h1 := hprod_le
    rw [hexp, add_mul] at h1
    have h2 := add_le_add_right h1 (-(v i (Allocation.bundle A i) * v j (Bundle.erase g (Allocation.bundle A j))))
    have hL : v i (Allocation.bundle A i) * v j (Bundle.erase g (Allocation.bundle A j)) +
        marginalSingle (v i) g (Allocation.bundle A i) * v j (Bundle.erase g (Allocation.bundle A j)) +
        -(v i (Allocation.bundle A i) * v j (Bundle.erase g (Allocation.bundle A j))) =
        marginalSingle (v i) g (Allocation.bundle A i) * v j (Bundle.erase g (Allocation.bundle A j)) := by
      rw [LinearOrderedField.add_comm (v i (Allocation.bundle A i) * _),
          LinearOrderedField.add_assoc, LinearOrderedField.add_neg_cancel, add_zero]
    have hR : v i (Allocation.bundle A i) * v j (Allocation.bundle A j) +
        -(v i (Allocation.bundle A i) * v j (Bundle.erase g (Allocation.bundle A j))) =
        Δ * v i (Allocation.bundle A i) := by
      rw [← LinearOrderedField.sub_eq_add_neg, ← mul_sub, LinearOrderedField.mul_comm]
    rw [hL, hR] at h2
    exact h2
  have hform2 : marginalSingle (v i) g (Allocation.bundle A i) * v j (Allocation.bundle A j) ≤
      v i (Bundle.insert g (Allocation.bundle A i)) * Δ := by
    have hadd := add_le_add_right hform1 (marginalSingle (v i) g (Allocation.bundle A i) * Δ)
    have hL : marginalSingle (v i) g (Allocation.bundle A i) * v j (Bundle.erase g (Allocation.bundle A j)) +
        marginalSingle (v i) g (Allocation.bundle A i) * Δ =
        marginalSingle (v i) g (Allocation.bundle A i) * v j (Allocation.bundle A j) := by
      rw [← LinearOrderedField.mul_add]
      congr 1
      simp only [Δ]
      rw [LinearOrderedField.add_comm, sub_add_cancel]
    have hR : Δ * v i (Allocation.bundle A i) + marginalSingle (v i) g (Allocation.bundle A i) * Δ =
        v i (Bundle.insert g (Allocation.bundle A i)) * Δ := by
      rw [LinearOrderedField.mul_comm Δ (v i (Allocation.bundle A i)), ← add_mul]
      congr 1
      simp only [marginalSingle]
      rw [LinearOrderedField.add_comm, sub_add_cancel]
    rw [hL, hR] at hadd
    exact hadd
  exact ⟨hΔ_pos, hform1, hform2⟩

/-- **Lemma C.2 (Non-negative subset backward marginal budget).** For any satiating submodular
    valuation `v_j` and any subset `S ⊆ A_j`,
    `∑_{g ∈ S} (v_j(A_j) - v_j(A_j \ {g})) ≤ v_j(A_j)`. -/
theorem lemmaC_backward_budget {vj : Valuation K m} (hvj : IsSatiatingSubmodular vj)
    {S Aj : Bundle m} (hsub : Bundle.Subset S Aj) :
    listSum (Bundle.elems S) (fun g => vj Aj - vj (Bundle.erase g Aj)) ≤ vj Aj := by
  have h1 := submodular_backward_sum_le hvj.submodular hsub
  have h2 : vj Aj - vj (Bundle.sdiff Aj S) ≤ vj Aj := by
    rw [sub_le_iff_le_add]
    have hadd := LinearOrderedField.add_le_add_left (hvj.nonneg (Bundle.sdiff Aj S)) (vj Aj)
    rw [add_zero] at hadd
    exact hadd
  exact LinearOrderedField.le_trans h1 h2

/-- **Lemma D (At most one positive-marginal item per donor for `i ∉ N_e`).** If `v` is
    satiating submodular, `A` is MNW, `v_i(A_i) = 0`, and `a, b ∈ G_i^+(A_i)` belong to the
    same donor `A(a) = A(b)`, then `a = b`. -/
theorem lemmaD_at_most_one_per_donor {v : Fin n → Valuation K m}
    (hv : ∀ k, IsSatiatingSubmodular (v k))
    {A : Allocation n m} (hA : IsMNW v A)
    {i : Fin n} (hi_not_pos : ¬ (0 : K) < v i (Allocation.bundle A i))
    {a b : Fin m}
    (ha : posExtGoods (v i) (Allocation.bundle A i) a = true)
    (hb : posExtGoods (v i) (Allocation.bundle A i) b = true)
    (hsame : A a = A b) :
    a = b := by
  apply Classical.byContradiction; intro hab
  let j := A a
  have hj_pos : (0 : K) < v j (Allocation.bundle A j) :=
    lemmaB_owner_in_posAgents (fun k => (hv k).nonneg) hA ha
  have herase_zero : ∀ g : Fin m,
      posExtGoods (v i) (Allocation.bundle A i) g = true → A g = j →
      v j (Bundle.erase g (Allocation.bundle A j)) = 0 := by
    intro g hg hgj
    have ⟨hgi_false, hmg_pos⟩ := mem_posExtGoods.mp hg
    have hne : j ≠ i := by
      intro heq
      have : A g = i := hgj.trans heq
      simp [Allocation.bundle, this] at hgi_false
    cases lt_or_ge (0 : K) (v j (Bundle.erase g (Allocation.bundle A j))) with
    | inr hle0 => exact LinearOrderedField.le_antisymm hle0 ((hv j).nonneg _)
    | inl hjerase_pos =>
      let B := Allocation.transfer A g i
      have hBi : Allocation.bundle B i = Bundle.insert g (Allocation.bundle A i) :=
        Allocation.bundle_transfer_target A g i
      have hBj : Allocation.bundle B j = Bundle.erase g (Allocation.bundle A j) := by
        rw [← hgj]
        exact Allocation.bundle_transfer_source A g (hgj ▸ hne)
      have hBi_pos : (0 : K) < v i (Allocation.bundle B i) := by
        rw [hBi]
        exact lt_of_le_of_lt ((hv i).nonneg _) (sub_pos.mp hmg_pos)
      have himp : ∀ k : Fin n,
          (0 : K) < v k (Allocation.bundle A k) → (0 : K) < v k (Allocation.bundle B k) := by
        intro k hk
        by_cases hki : k = i
        · subst hki; exact hBi_pos
        · by_cases hkj : k = j
          · subst hkj; rw [hBj]; exact hjerase_pos
          · rw [Allocation.bundle_transfer_other A g hki (hgj ▸ hkj)]; exact hk
      have hlt := posCount_lt_of_imp himp hi_not_pos hBi_pos
      cases hA B with
      | inl h => omega
      | inr h => omega
  have hja : v j (Bundle.erase a (Allocation.bundle A j)) = 0 := herase_zero a ha rfl
  have hjb : v j (Bundle.erase b (Allocation.bundle A j)) = 0 := herase_zero b hb hsame.symm
  have hsm := (hv j).submodular (Bundle.erase a (Allocation.bundle A j))
    (Bundle.erase b (Allocation.bundle A j))
  rw [Bundle.erase_union_erase hab, Bundle.erase_inter_erase, hja, hjb, add_zero] at hsm
  have hpos : (0 : K) < v j (Allocation.bundle A j) +
      v j (Bundle.erase a (Bundle.erase b (Allocation.bundle A j))) :=
    add_pos_of_pos_of_nonneg hj_pos ((hv j).nonneg _)
  exact not_le_of_lt hpos hsm

/-! ### Theorem 2: MNW implies MEF1 for Satiating Submodular Goods -/

/-- **Theorem 2 (`MNW => MEF1`).** For any profile of satiating submodular valuations over a
    linearly ordered field `K`, every Maximum Nash Welfare allocation satisfies `MEF1`. -/
theorem mnw_is_mef1 {v : Fin n → Valuation K m}
    (hv : ∀ k, IsSatiatingSubmodular (v k))
    {A : Allocation n m} (hA : IsMNW v A) :
    IsMEF1 v A := by
  intro i j ⟨g0, hg0⟩
  by_cases hij : i = j
  · subst hij
    refine ⟨g0, hg0, ?_⟩
    simp only [marginal, Bundle.union_erase_self, sub_self]
    exact (hv i).nonneg _
  · let Sj : Bundle m := Bundle.inter (Allocation.bundle A j) (posExtGoods (v i) (Allocation.bundle A i))
    cases hSlist : Bundle.elems Sj with
    | nil =>
      refine ⟨g0, hg0, ?_⟩
      have hdisj : Bundle.Disjoint (Bundle.erase g0 (Allocation.bundle A j)) (Allocation.bundle A i) := by
        intro g hg
        simp only [Bundle.erase, Bool.and_eq_true] at hg
        exact Allocation.bundle_disjoint A (Ne.symm hij) g hg.2
      have htrunc := lemmaA_posExt_truncation (hv i).submodular hdisj
      have hempty : Bundle.elems (Bundle.inter (Bundle.erase g0 (Allocation.bundle A j))
          (posExtGoods (v i) (Allocation.bundle A i))) = [] := by
        cases hL : Bundle.elems (Bundle.inter (Bundle.erase g0 (Allocation.bundle A j))
            (posExtGoods (v i) (Allocation.bundle A i))) with
        | nil => rfl
        | cons x xs =>
          have hx : x ∈ Bundle.elems (Bundle.inter (Bundle.erase g0 (Allocation.bundle A j))
              (posExtGoods (v i) (Allocation.bundle A i))) := by rw [hL]; exact List.mem_cons_self ..
          have hx' := Bundle.mem_elems.mp hx
          simp only [Bundle.inter, Bundle.erase, Bool.and_eq_true] at hx'
          have hxS : x ∈ Bundle.elems Sj :=
            Bundle.mem_elems.mpr (by simp [Sj, Bundle.inter, hx'.1.2, hx'.2])
          rw [hSlist] at hxS
          cases hxS
      rw [hempty, listSum_nil] at htrunc
      exact LinearOrderedField.le_trans htrunc ((hv i).nonneg _)
    | cons a rest =>
      cases rest with
      | nil =>
        have ha_mem : a ∈ Bundle.elems Sj := by rw [hSlist]; exact List.mem_cons_self ..
        have ha_S := Bundle.mem_elems.mp ha_mem
        simp only [Sj, Bundle.inter, Bool.and_eq_true] at ha_S
        refine ⟨a, ha_S.1, ?_⟩
        have hdisj : Bundle.Disjoint (Bundle.erase a (Allocation.bundle A j)) (Allocation.bundle A i) := by
          intro g hg
          simp only [Bundle.erase, Bool.and_eq_true] at hg
          exact Allocation.bundle_disjoint A (Ne.symm hij) g hg.2
        have htrunc := lemmaA_posExt_truncation (hv i).submodular hdisj
        have hempty : Bundle.elems (Bundle.inter (Bundle.erase a (Allocation.bundle A j))
            (posExtGoods (v i) (Allocation.bundle A i))) = [] := by
          cases hL : Bundle.elems (Bundle.inter (Bundle.erase a (Allocation.bundle A j))
              (posExtGoods (v i) (Allocation.bundle A i))) with
          | nil => rfl
          | cons x xs =>
            have hx : x ∈ Bundle.elems (Bundle.inter (Bundle.erase a (Allocation.bundle A j))
                (posExtGoods (v i) (Allocation.bundle A i))) := by rw [hL]; exact List.mem_cons_self ..
            have hx' := Bundle.mem_elems.mp hx
            simp only [Bundle.inter, Bundle.erase, Bool.and_eq_true, decide_eq_true_eq] at hx'
            have hxS : x ∈ Bundle.elems Sj :=
              Bundle.mem_elems.mpr (by simp [Sj, Bundle.inter, hx'.1.2, hx'.2])
            rw [hSlist, List.mem_singleton] at hxS
            exact False.elim (hx'.1.1 hxS)
        rw [hempty, listSum_nil] at htrunc
        exact LinearOrderedField.le_trans htrunc ((hv i).nonneg _)
      | cons b rest' =>
        -- |Sj| ≥ 2: both a and b are distinct elements of G_i^+ ∩ A_j, so i ∈ N_e by Lemma D!
        have hnd : (Bundle.elems Sj).Nodup := Bundle.nodup_elems Sj
        have hab : a ≠ b := by
          rw [hSlist] at hnd
          have ⟨hanot, _⟩ := List.nodup_cons.mp hnd
          intro heq; subst heq; exact hanot (List.mem_cons_self ..)
        have haS : Sj a = true := Bundle.mem_elems.mp (by rw [hSlist]; exact List.mem_cons_self ..)
        have hbS : Sj b = true := Bundle.mem_elems.mp (by rw [hSlist]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [Sj, Bundle.inter, Bool.and_eq_true] at haS hbS
        have hAa : A a = j := by simpa [Allocation.bundle] using haS.1
        have hAb : A b = j := by simpa [Allocation.bundle] using hbS.1
        have hi_pos : (0 : K) < v i (Allocation.bundle A i) := by
          apply Classical.byContradiction; intro hi_not
          exact hab (lemmaD_at_most_one_per_donor hv hA hi_not haS.2 hbS.2 (hAa.trans hAb.symm))
        let Δ : Fin m → K := fun g =>
          v j (Allocation.bundle A j) - v j (Bundle.erase g (Allocation.bundle A j))
        have hSne : Bundle.elems Sj ≠ [] := by rw [hSlist]; intro h; cases h
        obtain ⟨gstar, hgstar_mem, hgstar_max⟩ := exists_max_of_nonempty (Bundle.elems Sj) hSne Δ
        have hgstar_S : Sj gstar = true := Bundle.mem_elems.mp hgstar_mem
        simp only [Sj, Bundle.inter, Bool.and_eq_true] at hgstar_S
        refine ⟨gstar, hgstar_S.1, ?_⟩
        have hdisj : Bundle.Disjoint (Bundle.erase gstar (Allocation.bundle A j)) (Allocation.bundle A i) := by
          intro g hg
          simp only [Bundle.erase, Bool.and_eq_true] at hg
          exact Allocation.bundle_disjoint A (Ne.symm hij) g hg.2
        have htrunc := lemmaA_posExt_truncation (hv i).submodular hdisj
        let U : List (Fin m) := (Bundle.elems Sj).filter (fun x => decide (x ≠ gstar))
        have hU_eq : Bundle.elems (Bundle.inter (Bundle.erase gstar (Allocation.bundle A j))
            (posExtGoods (v i) (Allocation.bundle A i))) = U := by
          simp only [U, Sj, Bundle.elems, List.filter_filter]
          apply filter_eq_of_eq
          intro x _
          simp [Bundle.inter, Bundle.erase, Bool.and_left_comm, Bool.and_comm]
        rw [hU_eq] at htrunc
        -- Prove ∑_{g ∈ U} v_i(g | A_i) ≤ v_i(A_i) without any division!
        have hSj_sub : Bundle.Subset Sj (Allocation.bundle A j) := by
          intro g hg; simp [Sj, Bundle.inter] at hg; exact hg.1
        have hbudget : listSum (Bundle.elems Sj) Δ ≤ v j (Allocation.bundle A j) :=
          lemmaC_backward_budget (hv j) hSj_sub
        rw [listSum_erase_add hnd hgstar_mem Δ] at hbudget
        -- So Δ gstar + listSum U Δ ≤ v_j(A_j), hence listSum U Δ ≤ v_j(A_j) - Δ gstar.
        have hΔ_pos_all : ∀ g ∈ Bundle.elems Sj, (0 : K) < Δ g := by
          intro g hg
          have hgS := Bundle.mem_elems.mp hg
          simp only [Sj, Bundle.inter, Bool.and_eq_true] at hgS
          have hAg : A g = j := by simpa [Allocation.bundle] using hgS.1
          have htr := lemmaC_tradeoff (fun k => (hv k).nonneg) hA hi_pos hgS.2
          simpa [Δ, hAg] using htr.1
        -- U is non-empty because |Sj| ≥ 2 (either a ≠ gstar or b ≠ gstar).
        have hU_has_elem : ∃ u ∈ U, True := by
          by_cases h1 : a ≠ gstar
          · exact ⟨a, List.mem_filter.mpr ⟨by rw [hSlist]; exact List.mem_cons_self .., decide_eq_true h1⟩, trivial⟩
          · have h2 : b ≠ gstar := by
              intro hb_eq
              apply hab
              have ha_eq : a = gstar := Classical.byContradiction h1
              exact ha_eq.trans hb_eq.symm
            exact ⟨b, List.mem_filter.mpr ⟨by rw [hSlist]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), decide_eq_true h2⟩, trivial⟩
        obtain ⟨u0, hu0_mem, _⟩ := hU_has_elem
        have hΔU_pos : (0 : K) < listSum U Δ := by
          apply listSum_pos_of_mem
          · intro g hg
            exact le_of_lt (hΔ_pos_all g (List.mem_filter.mp hg).1)
          · exact hu0_mem
          · exact hΔ_pos_all u0 (List.mem_filter.mp hu0_mem).1
        -- For every g ∈ U: v_i(g | A_i) * (listSum U Δ) ≤ Δ g * v_i(A_i).
        have hterm : ∀ g ∈ U,
            marginalSingle (v i) g (Allocation.bundle A i) * listSum U Δ ≤
              Δ g * v i (Allocation.bundle A i) := by
          intro g hg
          have hg_mem := (List.mem_filter.mp hg).1
          have hgS := Bundle.mem_elems.mp hg_mem
          simp only [Sj, Bundle.inter, Bool.and_eq_true] at hgS
          have hAg : A g = j := by simpa [Allocation.bundle] using hgS.1
          have hmg_pos : (0 : K) < marginalSingle (v i) g (Allocation.bundle A i) :=
            (mem_posExtGoods.mp hgS.2).2
          have htr := lemmaC_tradeoff (fun k => (hv k).nonneg) hA hi_pos hgS.2
          have htr1 : marginalSingle (v i) g (Allocation.bundle A i) *
              v j (Bundle.erase g (Allocation.bundle A j)) ≤
              Δ g * v i (Allocation.bundle A i) := by
            simpa [Δ, hAg] using htr.2.1
          -- Show listSum U Δ ≤ v_j(A_j \ {g}) = v_j(A_j) - Δ g
          have hΔg_le : Δ g ≤ Δ gstar := hgstar_max g hg_mem
          have hsum_le_sub : listSum U Δ ≤ v j (Bundle.erase g (Allocation.bundle A j)) := by
            have hsub1 : listSum U Δ ≤ v j (Allocation.bundle A j) - Δ gstar := by
              rw [le_sub_iff_add_le, LinearOrderedField.add_comm]
              exact hbudget
            have hsub2 : v j (Allocation.bundle A j) - Δ gstar ≤ v j (Allocation.bundle A j) - Δ g :=
              sub_le_sub_left hΔg_le (v j (Allocation.bundle A j))
            have heq_erase : v j (Allocation.bundle A j) - Δ g = v j (Bundle.erase g (Allocation.bundle A j)) := by
              simp only [Δ, LinearOrderedField.sub_eq_add_neg, neg_add, neg_neg]
              rw [← LinearOrderedField.add_assoc, LinearOrderedField.add_neg_cancel, LinearOrderedField.zero_add]
            rw [heq_erase] at hsub2
            exact LinearOrderedField.le_trans hsub1 hsub2
          exact LinearOrderedField.le_trans
            (mul_le_mul_of_nonneg_left hsum_le_sub (le_of_lt hmg_pos)) htr1
        have hsum_mul : listSum U (fun g => marginalSingle (v i) g (Allocation.bundle A i)) * listSum U Δ ≤
            listSum U Δ * v i (Allocation.bundle A i) := by
          rw [listSum_mul_right, listSum_mul_right]
          exact listSum_le_listSum hterm
        rw [LinearOrderedField.mul_comm (listSum U Δ) (v i (Allocation.bundle A i))] at hsum_mul
        have hsum_le : listSum U (fun g => marginalSingle (v i) g (Allocation.bundle A i)) ≤
            v i (Allocation.bundle A i) :=
          le_of_mul_le_mul_right hsum_mul hΔU_pos
        exact LinearOrderedField.le_trans htrunc hsum_le

/-! ### Theorem 3: MEF1 implies PROP1 for Satiating Submodular Goods -/

/-- Telescoping union of a list of disjoint agent bundles onto a base bundle `T`. -/
def unionBundles (A : Allocation n m) : List (Fin n) → Bundle m → Bundle m
  | [], T => T
  | j :: js, T => Bundle.union (Allocation.bundle A j) (unionBundles A js T)

theorem unionBundles_mem (A : Allocation n m) (l : List (Fin n)) (T : Bundle m) (g : Fin m) :
    unionBundles A l T g = true ↔ A g ∈ l ∨ T g = true := by
  induction l with
  | nil => simp [unionBundles]
  | cons j js ih =>
    simp only [unionBundles, Bundle.union, Allocation.bundle, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl h1 => exact Or.inl (Or.inl h1)
      | inr h2 =>
        cases h2 with
        | inl h3 => exact Or.inl (Or.inr h3)
        | inr h4 => exact Or.inr h4
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl h2 => exact Or.inl h2
        | inr h3 => exact Or.inr (Or.inl h3)
      | inr h4 => exact Or.inr (Or.inr h4)

theorem unionBundles_other_agents (A : Allocation n m) (i : Fin n) :
    unionBundles A ((List.finRange n).filter (fun j => decide (j ≠ i))) (Allocation.bundle A i) =
      Bundle.full := by
  funext g
  simp only [Bundle.full]
  apply (unionBundles_mem A _ _ g).mpr
  by_cases hgi : A g = i
  · exact Or.inr (by simp [Allocation.bundle, hgi])
  · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hgi⟩)

/-- Submodular telescoping over a list of distinct agents disjoint from `A_i`. -/
theorem submodular_unionBundles_sub_le {vi : Valuation K m} (hsm : IsSubmodular vi)
    (A : Allocation n m) (i : Fin n) (l : List (Fin n)) (hnd : l.Nodup)
    (hnoti : ∀ j ∈ l, j ≠ i) :
    vi (unionBundles A l (Allocation.bundle A i)) - vi (Allocation.bundle A i) ≤
      listSum l (fun j => marginal vi (Allocation.bundle A j) (Allocation.bundle A i)) := by
  induction l with
  | nil =>
    simp [unionBundles, listSum, sub_self, LinearOrderedField.le_refl]
  | cons j js ih =>
    have ⟨hjnot, hnd_js⟩ := List.nodup_cons.mp hnd
    have hih := ih hnd_js (fun x hx => hnoti x (List.mem_cons_of_mem _ hx))
    have hsub : Bundle.Subset (Allocation.bundle A i) (unionBundles A js (Allocation.bundle A i)) := by
      intro g hg
      exact (unionBundles_mem A js _ g).mpr (Or.inr hg)
    have hdisj : Bundle.Disjoint (Allocation.bundle A j) (unionBundles A js (Allocation.bundle A i)) := by
      intro g hg
      have hAg : A g = j := by simpa [Allocation.bundle] using hg
      cases hc : unionBundles A js (Allocation.bundle A i) g with
      | false => rfl
      | true =>
        cases (unionBundles_mem A js _ g).mp hc with
        | inl hmem => rw [hAg] at hmem; exact False.elim (hjnot hmem)
        | inr hAi =>
          have hAgi : A g = i := by simpa [Allocation.bundle] using hAi
          exact False.elim (hnoti j (List.mem_cons_self ..) (hAg.symm.trans hAgi))
    have hstep : marginal vi (Allocation.bundle A j) (unionBundles A js (Allocation.bundle A i)) ≤
        marginal vi (Allocation.bundle A j) (Allocation.bundle A i) :=
      submodular_marginal_antitone hsm hsub hdisj
    have htele : vi (unionBundles A (j :: js) (Allocation.bundle A i)) - vi (Allocation.bundle A i) =
        marginal vi (Allocation.bundle A j) (unionBundles A js (Allocation.bundle A i)) +
        (vi (unionBundles A js (Allocation.bundle A i)) - vi (Allocation.bundle A i)) := by
      simp only [unionBundles, marginal]
      rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
          LinearOrderedField.sub_eq_add_neg]
      rw [LinearOrderedField.add_assoc,
          ← LinearOrderedField.add_assoc (-vi (unionBundles A js (Allocation.bundle A i))),
          neg_add_cancel, LinearOrderedField.zero_add]
    rw [htele, listSum_cons]
    exact add_le_add hstep hih

/-- **Theorem 3 (`MEF1 => PROP1`).** For any `n ≥ 1` and any profile of satiating submodular
    valuations over a linearly ordered field `K`, every `MEF1` allocation is `PROP1`. -/
theorem mef1_implies_prop1 (hn : 0 < n) {v : Fin n → Valuation K m}
    (hv : ∀ k, IsSatiatingSubmodular (v k))
    {A : Allocation n m} (hmef1 : IsMEF1 v A) :
    IsPROP1 v A := by
  rw [isPROP1_iff_mul hn]
  intro i
  let others : List (Fin n) := (List.finRange n).filter (fun j => decide (j ≠ i))
  have hothers_nd : others.Nodup := (List.nodup_finRange n).filter _
  have hothers_noti : ∀ j ∈ others, j ≠ i := fun j hj => by
    simp only [others, List.mem_filter, decide_eq_true_eq] at hj
    exact hj.2
  have hothers_len : others.length + 1 = n := length_filter_ne_finRange n i
  have htele := submodular_unionBundles_sub_le (hv i).submodular A i others hothers_nd hothers_noti
  rw [unionBundles_other_agents A i] at htele
  -- For each j ∈ others with A_j ≠ ∅, choose g_j ∈ A_j witnessing MEF1.
  let nonEmptyOthers : List (Fin n) :=
    others.filter (fun j => decide (∃ g : Fin m, Allocation.bundle A j g = true))
  -- Build witness list G of goods g_j ∈ A_j for j ∈ nonEmptyOthers
  let pickGood (j : Fin n) : Option (Fin m) :=
    if h : ∃ g : Fin m, Allocation.bundle A j g = true then
      some (Classical.choose (hmef1 i j h))
    else none
  have hpick_spec : ∀ j ∈ others, ∀ g : Fin m, pickGood j = some g →
      Allocation.bundle A j g = true ∧
      Allocation.bundle A i g = false ∧
      marginal (v i) (Allocation.bundle A j) (Allocation.bundle A i) ≤
        v i (Bundle.insert g (Allocation.bundle A i)) := by
    intro j hj g hpg
    simp only [pickGood] at hpg
    split at hpg
    · rename_i hex
      have hspec := Classical.choose_spec (hmef1 i j hex)
      have hg_eq : Classical.choose (hmef1 i j hex) = g := Option.some.inj hpg
      rw [hg_eq] at hspec
      have hgj : Allocation.bundle A j g = true := hspec.1
      have hji : j ≠ i := hothers_noti j hj
      have hgi : Allocation.bundle A i g = false := Allocation.bundle_disjoint A hji g hgj
      have hAj_eq : Allocation.bundle A j =
          Bundle.union (Bundle.erase g (Allocation.bundle A j)) (Bundle.singleton g) := by
        funext h
        by_cases hh : h = g
        · subst hh; simp [Bundle.union, Bundle.erase, Bundle.singleton, hgj]
        · simp [Bundle.union, Bundle.erase, Bundle.singleton, hh]
      have hdisj1 : Bundle.Disjoint (Bundle.erase g (Allocation.bundle A j)) (Bundle.singleton g) := by
        intro h hh
        simp only [Bundle.erase, Bool.and_eq_true, decide_eq_true_eq] at hh
        simp [Bundle.singleton, hh.1]
      have hdisj2 : Bundle.Disjoint (Bundle.singleton g) (Allocation.bundle A i) := by
        intro h hh
        have : h = g := by simpa [Bundle.singleton] using hh
        subst this; exact hgi
      have hcl2 := submodular_marginal_union_le (hv i).submodular hdisj1 hdisj2
      rw [← hAj_eq, marginal_singleton] at hcl2
      have hle := add_le_add_right hspec.2 (marginalSingle (v i) g (Allocation.bundle A i))
      have heq : v i (Allocation.bundle A i) + marginalSingle (v i) g (Allocation.bundle A i) =
          v i (Bundle.insert g (Allocation.bundle A i)) := by
        simp only [marginalSingle]
        rw [LinearOrderedField.add_comm, sub_add_cancel]
      rw [heq] at hle
      exact ⟨hgj, hgi, LinearOrderedField.le_trans hcl2 hle⟩
    · cases hpg
  let G : List (Fin m) := others.filterMap pickGood
  cases hG : G with
  | nil =>
    -- Every j ∈ others has empty bundle, so v_i(A_j | A_i) = 0 for all j ∈ others.
    left
    have hsum0 : listSum others (fun j => marginal (v i) (Allocation.bundle A j) (Allocation.bundle A i)) = 0 := by
      have hcongr : listSum others (fun j => marginal (v i) (Allocation.bundle A j) (Allocation.bundle A i)) =
          listSum others (fun _ => (0 : K)) := by
        apply listSum_congr
        intro j hj
        have hnone : pickGood j = none := by
          cases hp : pickGood j with
          | none => rfl
          | some g =>
            have hg_mem : g ∈ G := List.mem_filterMap.mpr ⟨j, hj, hp⟩
            rw [hG] at hg_mem; cases hg_mem
        have hempty : Allocation.bundle A j = Bundle.empty := by
          funext g
          cases hbg : Allocation.bundle A j g with
          | false => rfl
          | true =>
            have hex : ∃ x : Fin m, Allocation.bundle A j x = true := ⟨g, hbg⟩
            simp [pickGood, hex] at hnone
        rw [hempty, marginal_empty]
      rw [hcongr, listSum_const, mul_zero]
    rw [hsum0] at htele
    have hle1 : v i Bundle.full ≤ v i (Allocation.bundle A i) := by
      have := sub_le_iff_le_add.mp htele
      rw [LinearOrderedField.zero_add] at this
      exact this
    have h1_le_n : (1 : K) ≤ natCast K n := by
      rw [← natCast_one]
      exact natCast_le_natCast hn
    have hle2 : v i (Allocation.bundle A i) ≤ v i (Allocation.bundle A i) * natCast K n := by
      have hmul := mul_le_mul_of_nonneg_left h1_le_n ((hv i).nonneg (Allocation.bundle A i))
      rw [mul_one] at hmul
      exact hmul
    exact LinearOrderedField.le_trans hle1 hle2
  | cons g0 gs =>
    have hGne : G ≠ [] := by rw [hG]; intro h; cases h
    obtain ⟨gstar, hgstar_mem, hgstar_max⟩ :=
      exists_max_of_nonempty G hGne (fun g => marginalSingle (v i) g (Allocation.bundle A i))
    obtain ⟨jstar, hjstar_mem, hjstar_pick⟩ := List.mem_filterMap.mp hgstar_mem
    have ⟨_, hgstar_noti, _⟩ := hpick_spec jstar hjstar_mem gstar hjstar_pick
    cases le_or_gt (marginalSingle (v i) gstar (Allocation.bundle A i)) 0 with
    | inl hle0 =>
      left
      have hterm : ∀ j ∈ others,
          marginal (v i) (Allocation.bundle A j) (Allocation.bundle A i) ≤ v i (Allocation.bundle A i) := by
        intro j hj
        cases hp : pickGood j with
        | none =>
          have hempty : Allocation.bundle A j = Bundle.empty := by
            funext g
            cases hbg : Allocation.bundle A j g with
            | false => rfl
            | true =>
              have hex : ∃ x : Fin m, Allocation.bundle A j x = true := ⟨g, hbg⟩
              simp [pickGood, hex] at hp
          rw [hempty, marginal_empty]
          exact (hv i).nonneg _
        | some g =>
          have ⟨_, _, hbound⟩ := hpick_spec j hj g hp
          have hg_in_G : g ∈ G := List.mem_filterMap.mpr ⟨j, hj, hp⟩
          have hmg_le : marginalSingle (v i) g (Allocation.bundle A i) ≤ 0 :=
            LinearOrderedField.le_trans (hgstar_max g hg_in_G) hle0
          have hins_le : v i (Bundle.insert g (Allocation.bundle A i)) ≤ v i (Allocation.bundle A i) := by
            have h1 := sub_le_iff_le_add.mp hmg_le
            rw [LinearOrderedField.zero_add] at h1
            exact h1
          exact LinearOrderedField.le_trans hbound hins_le
      have hsum_le : listSum others (fun j => marginal (v i) (Allocation.bundle A j) (Allocation.bundle A i)) ≤
          natCast K others.length * v i (Allocation.bundle A i) := by
        rw [← listSum_const]
        exact listSum_le_listSum hterm
      have hfull := sub_le_iff_le_add.mp (LinearOrderedField.le_trans htele hsum_le)
      have hcast_n : natCast K n = natCast K others.length + 1 := by
        rw [← natCast_succ, hothers_len]
      have hcomb : natCast K others.length * v i (Allocation.bundle A i) + v i (Allocation.bundle A i) =
          v i (Allocation.bundle A i) * natCast K n := by
        rw [hcast_n, LinearOrderedField.mul_add, mul_one,
            LinearOrderedField.mul_comm (v i (Allocation.bundle A i))]
      rw [hcomb] at hfull
      exact hfull
    | inr hpos =>
      right
      refine ⟨gstar, hgstar_noti, ?_⟩
      have hAi_le_ins : v i (Allocation.bundle A i) ≤ v i (Bundle.insert gstar (Allocation.bundle A i)) :=
        le_of_lt (sub_pos.mp hpos)
      have hterm : ∀ j ∈ others,
          marginal (v i) (Allocation.bundle A j) (Allocation.bundle A i) ≤
            v i (Bundle.insert gstar (Allocation.bundle A i)) := by
        intro j hj
        cases hp : pickGood j with
        | none =>
          have hempty : Allocation.bundle A j = Bundle.empty := by
            funext g
            cases hbg : Allocation.bundle A j g with
            | false => rfl
            | true =>
              have hex : ∃ x : Fin m, Allocation.bundle A j x = true := ⟨g, hbg⟩
              simp [pickGood, hex] at hp
          rw [hempty, marginal_empty]
          exact LinearOrderedField.le_trans ((hv i).nonneg _) hAi_le_ins
        | some g =>
          have ⟨_, _, hbound⟩ := hpick_spec j hj g hp
          have hg_in_G : g ∈ G := List.mem_filterMap.mpr ⟨j, hj, hp⟩
          have hmg_le := hgstar_max g hg_in_G
          have hins_le : v i (Bundle.insert g (Allocation.bundle A i)) ≤
              v i (Bundle.insert gstar (Allocation.bundle A i)) := by
            have h1 := add_le_add_right hmg_le (v i (Allocation.bundle A i))
            simpa [marginalSingle, sub_add_cancel] using h1
          exact LinearOrderedField.le_trans hbound hins_le
      have hsum_le : listSum others (fun j => marginal (v i) (Allocation.bundle A j) (Allocation.bundle A i)) ≤
          natCast K others.length * v i (Bundle.insert gstar (Allocation.bundle A i)) := by
        rw [← listSum_const]
        exact listSum_le_listSum hterm
      have hfull := sub_le_iff_le_add.mp (LinearOrderedField.le_trans htele hsum_le)
      have hfull2 := LinearOrderedField.le_trans hfull
        (LinearOrderedField.add_le_add_left hAi_le_ins
          (natCast K others.length * v i (Bundle.insert gstar (Allocation.bundle A i))))
      have hcast_n : natCast K n = natCast K others.length + 1 := by
        rw [← natCast_succ, hothers_len]
      have hcomb : natCast K others.length * v i (Bundle.insert gstar (Allocation.bundle A i)) +
          v i (Bundle.insert gstar (Allocation.bundle A i)) =
          v i (Bundle.insert gstar (Allocation.bundle A i)) * natCast K n := by
        rw [hcast_n, LinearOrderedField.mul_add, mul_one,
            LinearOrderedField.mul_comm (v i (Bundle.insert gstar (Allocation.bundle A i)))]
      rw [hcomb] at hfull2
      exact hfull2

/-! ### Theorem 4: Direct Proof of `MNW => PROP1` with Sharp Bounds -/

/-- Partitioning a sum over goods in `G_i^+` by their owning agent in `posAgents v A`. -/
theorem sum_posExtGoods_by_owner {v : Fin n → Valuation K m}
    (hnn : ∀ k S, (0 : K) ≤ v k S)
    {A : Allocation n m} (hA : IsMNW v A) (i : Fin n) (f : Fin m → K) :
    listSum (Bundle.elems (posExtGoods (v i) (Allocation.bundle A i))) f =
    listSum ((posAgents v A).filter (fun j => decide (j ≠ i))) (fun j =>
      listSum (Bundle.elems (Bundle.inter (Allocation.bundle A j)
        (posExtGoods (v i) (Allocation.bundle A i)))) f) := by
  let Gi := posExtGoods (v i) (Allocation.bundle A i)
  let donors := (posAgents v A).filter (fun j => decide (j ≠ i))
  have hinner : ∀ j : Fin n,
      listSum (Bundle.elems (Bundle.inter (Allocation.bundle A j) Gi)) f =
      listSum (Bundle.elems Gi) (fun g => if A g = j then f g else 0) := by
    intro j
    have hfilt : Bundle.elems (Bundle.inter (Allocation.bundle A j) Gi) =
        (Bundle.elems Gi).filter (fun g => decide (A g = j)) := by
      simp only [Bundle.elems, List.filter_filter]
      apply filter_eq_of_eq
      intro g _
      simp [Bundle.inter, Allocation.bundle]
    rw [hfilt, listSum_filter_eq_sum_ite]
    apply listSum_congr
    intro g _
    by_cases h : A g = j <;> simp [h]
  have hcongr : listSum donors (fun j =>
      listSum (Bundle.elems (Bundle.inter (Allocation.bundle A j) Gi)) f) =
      listSum donors (fun j => listSum (Bundle.elems Gi) (fun g => if A g = j then f g else 0)) :=
    listSum_congr (fun j _ => hinner j)
  rw [hcongr, listSum_swap]
  symm
  apply listSum_congr
  intro g hg
  have hgGi : Gi g = true := Bundle.mem_elems.mp hg
  have hgi_false : Allocation.bundle A i g = false := (mem_posExtGoods.mp hgGi).1
  have hAg_ne_i : A g ≠ i := by
    intro heq; simp [Allocation.bundle, heq] at hgi_false
  have hAg_pos : (0 : K) < v (A g) (Allocation.bundle A (A g)) :=
    lemmaB_owner_in_posAgents hnn hA hgGi
  have hAg_mem : A g ∈ donors :=
    List.mem_filter.mpr ⟨mem_posAgents.mpr hAg_pos, decide_eq_true hAg_ne_i⟩
  have hnd : donors.Nodup := (nodup_posAgents v A).filter _
  rw [listSum_erase_add hnd hAg_mem]
  simp only [↓reduceIte]
  have hrest0 : listSum (donors.filter (fun x => decide (x ≠ A g)))
      (fun j => if A g = j then f g else 0) = 0 := by
    have hc : listSum (donors.filter (fun x => decide (x ≠ A g)))
        (fun j => if A g = j then f g else 0) =
        listSum (donors.filter (fun x => decide (x ≠ A g))) (fun _ => (0 : K)) := by
      apply listSum_congr
      intro j hj
      simp only [List.mem_filter, decide_eq_true_eq] at hj
      simp [Ne.symm hj.2]
    rw [hc, listSum_const, mul_zero]
  rw [hrest0, add_zero]

/-- **Theorem 4 (Direct Sharp `MNW => PROP1`).** For every `n ≥ 1`, every satiating submodular
    profile `v`, every MNW allocation `A`, and every agent `i`:
    - either `v_i(M) ≤ v_i(A_i)` (already proportional without adding any good),
    - or there exists `g* ∉ A_i` with `v_i(A_i) < v_i(A_i ∪ {g*})` such that:
      (1) `v_i(M) < n · v_i(A_i ∪ {g*})` (strict inequality!), and
      (2) if `v_i(A_i) = 0`, then `v_i(M) ≤ (n - 1) · v_i(A_i ∪ {g*})`. -/
theorem mnw_is_prop1_sharp (hn : 0 < n) {v : Fin n → Valuation K m}
    (hv : ∀ k, IsSatiatingSubmodular (v k))
    {A : Allocation n m} (hA : IsMNW v A) (i : Fin n) :
    v i Bundle.full ≤ v i (Allocation.bundle A i) ∨
    ∃ gstar : Fin m,
      Allocation.bundle A i gstar = false ∧
      v i (Allocation.bundle A i) < v i (Bundle.insert gstar (Allocation.bundle A i)) ∧
      v i Bundle.full < v i (Bundle.insert gstar (Allocation.bundle A i)) * natCast K n ∧
      (v i (Allocation.bundle A i) = 0 →
        v i Bundle.full ≤ v i (Bundle.insert gstar (Allocation.bundle A i)) * natCast K (n - 1)) := by
  let Gi := posExtGoods (v i) (Allocation.bundle A i)
  have hcomp_disj : Bundle.Disjoint (Bundle.sdiff Bundle.full (Allocation.bundle A i)) (Allocation.bundle A i) := by
    intro g hg; simp [Bundle.sdiff] at hg; exact hg.2
  have htrunc := lemmaA_posExt_truncation (hv i).submodular hcomp_disj
  have hun : Bundle.union (Bundle.sdiff Bundle.full (Allocation.bundle A i)) (Allocation.bundle A i) =
      Bundle.full := by
    funext g
    cases hAi : Allocation.bundle A i g <;> simp [Bundle.union, Bundle.sdiff, Bundle.full, hAi]
  have hinter : Bundle.inter (Bundle.sdiff Bundle.full (Allocation.bundle A i))
      (posExtGoods (v i) (Allocation.bundle A i)) = Gi := by
    funext g
    cases hGi : Gi g with
    | false => simp [Gi, Bundle.inter, hGi]
    | true =>
      have hAi : Allocation.bundle A i g = false := (mem_posExtGoods.mp hGi).1
      simp [Gi, Bundle.inter, Bundle.sdiff, Bundle.full, hGi, hAi]
  simp only [marginal, hun, hinter] at htrunc
  -- htrunc : v i full - v i (A_i) ≤ listSum (elems Gi) (marginalSingle v_i · A_i)
  cases hGlist : Bundle.elems Gi with
  | nil =>
    left
    rw [hGlist, listSum_nil] at htrunc
    have h1 := sub_le_iff_le_add.mp htrunc
    rw [LinearOrderedField.zero_add] at h1
    exact h1
  | cons g0 gs =>
    right
    have hGne : Bundle.elems Gi ≠ [] := by rw [hGlist]; intro h; cases h
    obtain ⟨gstar, hgstar_mem, hgstar_max⟩ :=
      exists_max_of_nonempty (Bundle.elems Gi) hGne (fun g => marginalSingle (v i) g (Allocation.bundle A i))
    have hgstar_Gi : Gi gstar = true := Bundle.mem_elems.mp hgstar_mem
    have ⟨hgstar_noti, hgstar_mpos⟩ := mem_posExtGoods.mp hgstar_Gi
    have hgstar_lt : v i (Allocation.bundle A i) < v i (Bundle.insert gstar (Allocation.bundle A i)) :=
      sub_pos.mp hgstar_mpos
    have hgstar_pos : (0 : K) < v i (Bundle.insert gstar (Allocation.bundle A i)) :=
      lt_of_le_of_lt ((hv i).nonneg _) hgstar_lt
    refine ⟨gstar, hgstar_noti, hgstar_lt, ?_, ?_⟩
    · -- Part (1): strict bound v_i(M) < v_i(A_i ∪ {g*}) * n
      let donors := (posAgents v A).filter (fun j => decide (j ≠ i))
      have hdonors_len : donors.length + 1 ≤ n := by
        have hsub_len : donors.length ≤ ((List.finRange n).filter (fun j => decide (j ≠ i))).length := by
          unfold donors posAgents
          rw [List.filter_filter]
          apply filter_length_le_of_imp
          intro x _ hx
          simp only [Bool.and_eq_true] at hx
          exact hx.1
        have hlen_noti : ((List.finRange n).filter (fun j => decide (j ≠ i))).length + 1 = n := length_filter_ne_finRange n i
        omega
      rw [sum_posExtGoods_by_owner (fun k => (hv k).nonneg) hA i] at htrunc
      -- Bound each donor's inner sum by v_i(A_i ∪ {g*})!
      have hdonor_bound : ∀ j ∈ donors,
          listSum (Bundle.elems (Bundle.inter (Allocation.bundle A j) Gi))
            (fun g => marginalSingle (v i) g (Allocation.bundle A i)) ≤
          v i (Bundle.insert gstar (Allocation.bundle A i)) := by
        intro j hj
        have hj_pos : (0 : K) < v j (Allocation.bundle A j) :=
          mem_posAgents.mp (List.mem_filter.mp hj).1
        by_cases hi_pos : (0 : K) < v i (Allocation.bundle A i)
        · -- Case 1: i ∈ N_e(A). Multiply by v_j(A_j) > 0 and use Lemma C.1 + C.2!
          let Sj := Bundle.inter (Allocation.bundle A j) Gi
          let Δ : Fin m → K := fun g =>
            v j (Allocation.bundle A j) - v j (Bundle.erase g (Allocation.bundle A j))
          have hmul : listSum (Bundle.elems Sj) (fun g => marginalSingle (v i) g (Allocation.bundle A i)) *
              v j (Allocation.bundle A j) ≤
              v i (Bundle.insert gstar (Allocation.bundle A i)) * v j (Allocation.bundle A j) := by
            rw [listSum_mul_right]
            have hstep1 : listSum (Bundle.elems Sj)
                (fun g => marginalSingle (v i) g (Allocation.bundle A i) * v j (Allocation.bundle A j)) ≤
                listSum (Bundle.elems Sj)
                  (fun g => v i (Bundle.insert gstar (Allocation.bundle A i)) * Δ g) := by
              apply listSum_le_listSum
              intro g hg
              have hgS := Bundle.mem_elems.mp hg
              simp only [Sj, Bundle.inter, Bool.and_eq_true] at hgS
              have hAg : A g = j := by simpa [Allocation.bundle] using hgS.1
              have htr := lemmaC_tradeoff (fun k => (hv k).nonneg) hA hi_pos hgS.2
              have hΔpos : (0 : K) < Δ g := by simpa [Δ, hAg] using htr.1
              have htr2 : marginalSingle (v i) g (Allocation.bundle A i) * v j (Allocation.bundle A j) ≤
                  v i (Bundle.insert g (Allocation.bundle A i)) * Δ g := by
                simpa [Δ, hAg] using htr.2.2
              have hins_le : v i (Bundle.insert g (Allocation.bundle A i)) ≤
                  v i (Bundle.insert gstar (Allocation.bundle A i)) := by
                have hmg := hgstar_max g (Bundle.mem_elems.mpr hgS.2)
                have h1 := add_le_add_right hmg (v i (Allocation.bundle A i))
                simpa [marginalSingle, sub_add_cancel] using h1
              exact LinearOrderedField.le_trans htr2 (mul_le_mul_of_nonneg_right hins_le (le_of_lt hΔpos))
            rw [← listSum_mul_left] at hstep1
            have hSj_sub : Bundle.Subset Sj (Allocation.bundle A j) := by
              intro g hg; simp [Sj, Bundle.inter] at hg; exact hg.1
            have hbud := lemmaC_backward_budget (hv j) hSj_sub
            exact LinearOrderedField.le_trans hstep1
              (mul_le_mul_of_nonneg_left hbud (le_of_lt hgstar_pos))
          exact le_of_mul_le_mul_right hmul hj_pos
        · -- Case 2: i ∉ N_e(A). By Lemma D, |Sj| ≤ 1!
          let Sj := Bundle.inter (Allocation.bundle A j) Gi
          cases hSj : Bundle.elems Sj with
          | nil =>
            rw [listSum_nil]
            exact le_of_lt hgstar_pos
          | cons a rest =>
            cases rest with
            | nil =>
              simp only [listSum, add_zero]
              have haS := Bundle.mem_elems.mp (by rw [hSj]; exact List.mem_cons_self ..)
              simp only [Sj, Bundle.inter, Bool.and_eq_true] at haS
              have hmg_le := hgstar_max a (Bundle.mem_elems.mpr haS.2)
              have hi0 : v i (Allocation.bundle A i) = 0 :=
                LinearOrderedField.le_antisymm
                  (match le_or_gt (v i (Allocation.bundle A i)) 0 with
                   | Or.inl h => h
                   | Or.inr h => False.elim (hi_pos h))
                  ((hv i).nonneg _)
              have heq : marginalSingle (v i) gstar (Allocation.bundle A i) =
                  v i (Bundle.insert gstar (Allocation.bundle A i)) := by
                simp [marginalSingle, hi0, sub_zero]
              rw [heq] at hmg_le
              exact hmg_le
            | cons b rest' =>
              have hnd := Bundle.nodup_elems Sj
              rw [hSj] at hnd
              have hab : a ≠ b := by
                intro heq; subst heq
                exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self ..)
              have haS := Bundle.mem_elems.mp (by rw [hSj]; exact List.mem_cons_self ..)
              have hbS := Bundle.mem_elems.mp (by rw [hSj]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
              simp only [Sj, Bundle.inter, Bool.and_eq_true] at haS hbS
              have hAa : A a = j := by simpa [Allocation.bundle] using haS.1
              have hAb : A b = j := by simpa [Allocation.bundle] using hbS.1
              exact False.elim (hab (lemmaD_at_most_one_per_donor hv hA hi_pos haS.2 hbS.2 (hAa.trans hAb.symm)))
      have hsum_le : listSum donors (fun j =>
          listSum (Bundle.elems (Bundle.inter (Allocation.bundle A j) Gi))
            (fun g => marginalSingle (v i) g (Allocation.bundle A i))) ≤
          natCast K donors.length * v i (Bundle.insert gstar (Allocation.bundle A i)) := by
        rw [← listSum_const]
        exact listSum_le_listSum hdonor_bound
      have hfull_le := sub_le_iff_le_add.mp (LinearOrderedField.le_trans htrunc hsum_le)
      have hfull_lt : v i Bundle.full <
          natCast K donors.length * v i (Bundle.insert gstar (Allocation.bundle A i)) +
            v i (Bundle.insert gstar (Allocation.bundle A i)) :=
        lt_of_le_of_lt hfull_le (add_lt_add_left hgstar_lt _)
      have hcomb : natCast K donors.length * v i (Bundle.insert gstar (Allocation.bundle A i)) +
          v i (Bundle.insert gstar (Allocation.bundle A i)) =
          v i (Bundle.insert gstar (Allocation.bundle A i)) * natCast K (donors.length + 1) := by
        rw [natCast_succ, LinearOrderedField.mul_add, mul_one,
            LinearOrderedField.mul_comm (v i (Bundle.insert gstar (Allocation.bundle A i)))]
      rw [hcomb] at hfull_lt
      have hlen_cast : natCast K (donors.length + 1) ≤ natCast K n := natCast_le_natCast hdonors_len
      exact lt_of_lt_of_le hfull_lt (mul_le_mul_of_nonneg_left hlen_cast (le_of_lt hgstar_pos))
    · -- Part (2): when v_i(A_i) = 0, sharp (n - 1) bound!
      intro hi0
      have hi_not_pos : ¬ (0 : K) < v i (Allocation.bundle A i) := by
        rw [hi0]; exact lt_irrefl 0
      let donors := (posAgents v A).filter (fun j => decide (j ≠ i))
      have hdonors_le : donors.length ≤ n - 1 := by
        have hsub_len : donors.length ≤ ((List.finRange n).filter (fun j => decide (j ≠ i))).length := by
          unfold donors posAgents
          rw [List.filter_filter]
          apply filter_length_le_of_imp
          intro x _ hx
          simp only [Bool.and_eq_true] at hx
          exact hx.1
        have hlen_noti : ((List.finRange n).filter (fun j => decide (j ≠ i))).length + 1 = n := length_filter_ne_finRange n i
        omega
      rw [hi0, sub_zero, sum_posExtGoods_by_owner (fun k => (hv k).nonneg) hA i] at htrunc
      have hdonor_bound : ∀ j ∈ donors,
          listSum (Bundle.elems (Bundle.inter (Allocation.bundle A j) Gi))
            (fun g => marginalSingle (v i) g (Allocation.bundle A i)) ≤
          v i (Bundle.insert gstar (Allocation.bundle A i)) := by
        intro j _
        let Sj := Bundle.inter (Allocation.bundle A j) Gi
        cases hSj : Bundle.elems Sj with
        | nil => rw [listSum_nil]; exact le_of_lt hgstar_pos
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [listSum, add_zero]
            have haS := Bundle.mem_elems.mp (by rw [hSj]; exact List.mem_cons_self ..)
            simp only [Sj, Bundle.inter, Bool.and_eq_true] at haS
            have hmg_le := hgstar_max a (Bundle.mem_elems.mpr haS.2)
            have heq : marginalSingle (v i) gstar (Allocation.bundle A i) =
                v i (Bundle.insert gstar (Allocation.bundle A i)) := by
              simp [marginalSingle, hi0, sub_zero]
            rw [heq] at hmg_le
            exact hmg_le
          | cons b rest' =>
            have hnd := Bundle.nodup_elems Sj
            rw [hSj] at hnd
            have hab : a ≠ b := by
              intro heq; subst heq
              exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self ..)
            have haS := Bundle.mem_elems.mp (by rw [hSj]; exact List.mem_cons_self ..)
            have hbS := Bundle.mem_elems.mp (by rw [hSj]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            simp only [Sj, Bundle.inter, Bool.and_eq_true] at haS hbS
            have hAa : A a = j := by simpa [Allocation.bundle] using haS.1
            have hAb : A b = j := by simpa [Allocation.bundle] using hbS.1
            exact False.elim (hab (lemmaD_at_most_one_per_donor hv hA hi_not_pos haS.2 hbS.2 (hAa.trans hAb.symm)))
      have hsum_le : listSum donors (fun j =>
          listSum (Bundle.elems (Bundle.inter (Allocation.bundle A j) Gi))
            (fun g => marginalSingle (v i) g (Allocation.bundle A i))) ≤
          natCast K donors.length * v i (Bundle.insert gstar (Allocation.bundle A i)) := by
        rw [← listSum_const]
        exact listSum_le_listSum hdonor_bound
      have hle1 := LinearOrderedField.le_trans htrunc hsum_le
      rw [LinearOrderedField.mul_comm] at hle1
      exact LinearOrderedField.le_trans hle1
        (mul_le_mul_of_nonneg_left (natCast_le_natCast hdonors_le) (le_of_lt hgstar_pos))

/-- **Corollary (`MNW => PROP1`).** Every MNW allocation for satiating submodular goods
    satisfies `PROP1` (proved both directly from Theorem 4 and indirectly via Theorems 2 and 3). -/
theorem mnw_is_prop1 (hn : 0 < n) {v : Fin n → Valuation K m}
    (hv : ∀ k, IsSatiatingSubmodular (v k))
    {A : Allocation n m} (hA : IsMNW v A) :
    IsPROP1 v A := by
  rw [isPROP1_iff_mul hn]
  intro i
  cases mnw_is_prop1_sharp hn hv hA i with
  | inl hle =>
    left
    have h1_le_n : (1 : K) ≤ natCast K n := by
      rw [← natCast_one]; exact natCast_le_natCast hn
    have hle2 : v i (Allocation.bundle A i) ≤ v i (Allocation.bundle A i) * natCast K n := by
      have hmul := mul_le_mul_of_nonneg_left h1_le_n ((hv i).nonneg (Allocation.bundle A i))
      rw [mul_one] at hmul
      exact hmul
    exact LinearOrderedField.le_trans hle hle2
  | inr h =>
    obtain ⟨gstar, hnoti, _, hlt, _⟩ := h
    exact Or.inr ⟨gstar, hnoti, le_of_lt hlt⟩

/-! ### Main Compatibility Theorem (Affirmative Resolution of Andersen et al., AAAI 2026, Section 7 Open Problem #1) -/

/-- **Main Compatibility Theorem.** For every `n ≥ 1`, every finite set of `m` goods, and
    every profile of satiating submodular valuations over any linearly ordered field `K`,
    there exists a complete allocation `A` that is simultaneously Pareto-optimal (`PO`),
    marginally envy-free up to one good (`MEF1`), and proportional up to one good (`PROP1`). -/
theorem exists_prop1_mef1_po (hn : 0 < n) (v : Fin n → Valuation K m)
    (hv : ∀ k, IsSatiatingSubmodular (v k)) :
    ∃ A : Allocation n m, IsPO v A ∧ IsMEF1 v A ∧ IsPROP1 v A := by
  obtain ⟨A, hA⟩ := exists_mnw hn v
  exact ⟨A, mnw_is_po (fun k => (hv k).nonneg) hA, mnw_is_mef1 hv hA, mnw_is_prop1 hn hv hA⟩

end MainProofs

end SatiatingFairness
