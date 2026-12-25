import SatiatingFairness.OrderedField

universe u

namespace SatiatingFairness

open LOF

/-- A bundle of goods from a ground set of size `m`, represented by its indicator function. -/
abbrev Bundle (m : Nat) := Fin m → Bool

namespace Bundle

variable {m : Nat}

def empty : Bundle m := fun _ => false
def full : Bundle m := fun _ => true
def singleton (g : Fin m) : Bundle m := fun h => decide (h = g)
def insert (g : Fin m) (S : Bundle m) : Bundle m := fun h => decide (h = g) || S h
def erase (g : Fin m) (S : Bundle m) : Bundle m := fun h => decide (h ≠ g) && S h
def union (S T : Bundle m) : Bundle m := fun h => S h || T h
def inter (S T : Bundle m) : Bundle m := fun h => S h && T h
def sdiff (S T : Bundle m) : Bundle m := fun h => S h && !T h

def Subset (S T : Bundle m) : Prop := ∀ g : Fin m, S g = true → T g = true
def Disjoint (S T : Bundle m) : Prop := ∀ g : Fin m, S g = true → T g = false

def elems (S : Bundle m) : List (Fin m) := (List.finRange m).filter S
def card (S : Bundle m) : Nat := (elems S).length

theorem mem_elems {S : Bundle m} {g : Fin m} : g ∈ elems S ↔ S g = true := by
  simp [elems, List.mem_filter, List.mem_finRange]

theorem nodup_elems (S : Bundle m) : (elems S).Nodup :=
  (List.nodup_finRange m).filter S

theorem subset_refl (S : Bundle m) : Subset S S := fun _ h => h

theorem subset_trans {A B C : Bundle m} (h1 : Subset A B) (h2 : Subset B C) : Subset A C :=
  fun g hg => h2 g (h1 g hg)

theorem disjoint_symm {S T : Bundle m} (h : Disjoint S T) : Disjoint T S := by
  intro g hg
  cases hS : S g with
  | false => rfl
  | true =>
    have := h g hS
    rw [hg] at this
    cases this

theorem union_comm (S T : Bundle m) : union S T = union T S := by
  funext g; simp [union, Bool.or_comm]

theorem union_assoc (A B C : Bundle m) : union (union A B) C = union A (union B C) := by
  funext g; simp [union, Bool.or_assoc]

theorem union_empty (S : Bundle m) : union S empty = S := by
  funext g; simp [union, empty]

theorem empty_union (S : Bundle m) : union empty S = S := by
  funext g; simp [union, empty]

theorem insert_eq_union_singleton (g : Fin m) (S : Bundle m) :
    insert g S = union (singleton g) S := rfl

theorem insert_comm (a b : Fin m) (S : Bundle m) :
    insert a (insert b S) = insert b (insert a S) := by
  funext h; simp [insert, Bool.or_left_comm]

theorem insert_of_mem {g : Fin m} {S : Bundle m} (hg : S g = true) : insert g S = S := by
  funext h
  by_cases hh : h = g
  · subst hh; simp [insert, hg]
  · simp [insert, hh]

theorem erase_of_not_mem {g : Fin m} {S : Bundle m} (hg : S g = false) : erase g S = S := by
  funext h
  by_cases hh : h = g
  · subst hh; simp [erase, hg]
  · simp [erase, hh]

theorem insert_erase {g : Fin m} {S : Bundle m} (hg : S g = true) :
    insert g (erase g S) = S := by
  funext h
  by_cases hh : h = g
  · subst hh; simp [insert, erase, hg]
  · simp [insert, erase, hh]

theorem erase_insert {g : Fin m} {S : Bundle m} (hg : S g = false) :
    erase g (insert g S) = S := by
  funext h
  by_cases hh : h = g
  · subst hh; simp [insert, erase, hg]
  · simp [insert, erase, hh]

theorem union_erase_self (g : Fin m) (S : Bundle m) : union (erase g S) S = S := by
  funext h
  by_cases hh : h = g
  · subst hh; simp [union, erase]
  · simp [union, erase]

theorem erase_union_erase {a b : Fin m} {S : Bundle m} (hab : a ≠ b) :
    union (erase a S) (erase b S) = S := by
  funext h
  by_cases ha : h = a
  · subst ha; simp [union, erase, hab]
  · simp [union, erase, ha]

theorem erase_inter_erase (a b : Fin m) (S : Bundle m) :
    inter (erase a S) (erase b S) = erase a (erase b S) := by
  funext h
  simp [inter, erase, Bool.and_left_comm, Bool.and_assoc]

theorem insert_union (g : Fin m) (S T : Bundle m) :
    union (insert g S) T = insert g (union S T) := by
  funext h; simp [union, insert, Bool.or_assoc]

theorem union_insert (g : Fin m) (S T : Bundle m) :
    union S (insert g T) = insert g (union S T) := by
  funext h; simp [union, insert, Bool.or_left_comm]

theorem subset_union_left (S T : Bundle m) : Subset S (union S T) := by
  intro g hg; simp [union, hg]

theorem subset_union_right (S T : Bundle m) : Subset T (union S T) := by
  intro g hg; simp [union, hg]

theorem subset_insert (g : Fin m) (S : Bundle m) : Subset S (insert g S) := by
  intro h hh; simp [insert, hh]

theorem subset_erase_of_subset_not_mem {S T : Bundle m} {g : Fin m}
    (hsub : Subset S T) (hg : S g = false) : Subset S (erase g T) := by
  intro h hh
  have hne : h ≠ g := fun heq => by subst heq; rw [hg] at hh; cases hh
  simp [erase, hne, hsub h hh]

theorem union_sdiff_of_subset {S A : Bundle m} (hsub : Subset S A) :
    union S (sdiff A S) = A := by
  funext h
  cases hS : S h with
  | true => simp [union, sdiff, hS, hsub h hS]
  | false => simp [union, sdiff, hS]

/-- Union of a list of goods with a base bundle `R`. -/
def insertList : List (Fin m) → Bundle m → Bundle m
  | [], R => R
  | g :: gs, R => insert g (insertList gs R)

theorem insertList_mem {l : List (Fin m)} {R : Bundle m} {h : Fin m} :
    insertList l R h = true ↔ h ∈ l ∨ R h = true := by
  induction l with
  | nil => simp [insertList]
  | cons g gs ih =>
    simp only [insertList, insert, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]
    constructor
    · intro h1
      cases h1 with
      | inl heq => exact Or.inl (Or.inl heq)
      | inr h2 =>
        cases h2 with
        | inl hmem => exact Or.inl (Or.inr hmem)
        | inr hR => exact Or.inr hR
    · intro h1
      cases h1 with
      | inl hmem =>
        cases hmem with
        | inl heq => exact Or.inl heq
        | inr hgs => exact Or.inr (Or.inl hgs)
      | inr hR => exact Or.inr (Or.inr hR)

theorem insertList_elems (S R : Bundle m) : insertList (elems S) R = union S R := by
  funext h
  apply Bool.eq_iff_iff.mpr
  rw [insertList_mem, mem_elems]
  simp [union]

end Bundle

/-- A valuation function assigns a scalar in `K` to each bundle of `m` goods. -/
abbrev Valuation (K : Type u) (m : Nat) := Bundle m → K

section Valuations

variable {K : Type u} [LinearOrderedField K] {m : Nat}

/-- Marginal value of adding bundle `T` to bundle `S`: `v(T ∪ S) - v(S)`. -/
def marginal (v : Valuation K m) (T S : Bundle m) : K :=
  v (Bundle.union T S) - v S

/-- Marginal value of adding a single good `g` to bundle `S`: `v(S ∪ {g}) - v(S)`. -/
def marginalSingle (v : Valuation K m) (g : Fin m) (S : Bundle m) : K :=
  v (Bundle.insert g S) - v S

/-- Submodularity: `v(S ∪ T) + v(S ∩ T) ≤ v(S) + v(T)` for all bundles `S, T`. -/
def IsSubmodular (v : Valuation K m) : Prop :=
  ∀ S T : Bundle m, v (Bundle.union S T) + v (Bundle.inter S T) ≤ v S + v T

/-- A satiating submodular valuation (Andersen et al., AAAI 2026): normalized (`v(∅) = 0`),
    non-negative (`v(S) ≥ 0` for all `S`), and submodular, with marginals allowed to have
    arbitrary sign (non-monotone). -/
structure IsSatiatingSubmodular (v : Valuation K m) : Prop where
  empty_eq_zero : v Bundle.empty = 0
  nonneg : ∀ S : Bundle m, (0 : K) ≤ v S
  submodular : IsSubmodular v

theorem marginal_empty (v : Valuation K m) (S : Bundle m) :
    marginal v Bundle.empty S = 0 := by
  simp [marginal, Bundle.empty_union, sub_self]

theorem marginal_singleton (v : Valuation K m) (g : Fin m) (S : Bundle m) :
    marginal v (Bundle.singleton g) S = marginalSingle v g S := rfl

/-- Diminishing marginals for a single good (requires only submodularity, no monotonicity). -/
theorem submodular_marginalSingle_antitone {v : Valuation K m} (hv : IsSubmodular v)
    {S T : Bundle m} (hsub : Bundle.Subset S T) {g : Fin m} (hg : T g = false) :
    marginalSingle v g T ≤ marginalSingle v g S := by
  have hun : Bundle.union (Bundle.insert g S) T = Bundle.insert g T := by
    funext h
    by_cases hh : h = g
    · subst hh; simp [Bundle.union, Bundle.insert]
    · cases hS : S h with
      | true => simp [Bundle.union, Bundle.insert, hh, hS, hsub h hS]
      | false => simp [Bundle.union, Bundle.insert, hh, hS]
  have hin : Bundle.inter (Bundle.insert g S) T = S := by
    funext h
    by_cases hh : h = g
    · subst hh
      have hSh : S h = false := by
        cases hS : S h with
        | false => rfl
        | true => have := hsub h hS; rw [hg] at this; cases this
      simp [Bundle.inter, Bundle.insert, hg, hSh]
    · cases hS : S h with
      | true => simp [Bundle.inter, Bundle.insert, hh, hS, hsub h hS]
      | false => simp [Bundle.inter, Bundle.insert, hh, hS]
  have hsm := hv (Bundle.insert g S) T
  rw [hun, hin] at hsm
  simp only [marginalSingle]
  rw [sub_le_iff_le_add]
  have h1 := add_le_add_right hsm (-v S)
  have hr : v (Bundle.insert g T) + v S + (-v S) = v (Bundle.insert g T) := by
    rw [← LinearOrderedField.sub_eq_add_neg, add_sub_cancel]
  have hm : v (Bundle.insert g S) + v T + (-v S) = (v (Bundle.insert g S) - v S) + v T := by
    rw [LinearOrderedField.add_assoc, LinearOrderedField.add_comm (v T) (-v S),
        ← LinearOrderedField.add_assoc, ← LinearOrderedField.sub_eq_add_neg]
  rw [hr, hm] at h1
  exact h1

/-- Claim 1 of Andersen et al. (AAAI 2026): `v(X | T) ≤ v(X | S)` whenever `S ⊆ T` and
    `X ∩ T = ∅` (requires only submodularity). -/
theorem submodular_marginal_antitone {v : Valuation K m} (hv : IsSubmodular v)
    {X S T : Bundle m} (hsub : Bundle.Subset S T) (hdisj : Bundle.Disjoint X T) :
    marginal v X T ≤ marginal v X S := by
  have hun : Bundle.union (Bundle.union X S) T = Bundle.union X T := by
    funext h
    cases hS : S h with
    | true => simp [Bundle.union, hS, hsub h hS]
    | false => simp [Bundle.union, hS]
  have hin : Bundle.inter (Bundle.union X S) T = S := by
    funext h
    cases hX : X h with
    | true =>
      have hTh := hdisj h hX
      have hSh : S h = false := by
        cases hS : S h with
        | false => rfl
        | true => have := hsub h hS; rw [hTh] at this; cases this
      simp [Bundle.inter, Bundle.union, hX, hTh, hSh]
    | false =>
      cases hS : S h with
      | true => simp [Bundle.inter, Bundle.union, hX, hS, hsub h hS]
      | false => simp [Bundle.inter, Bundle.union, hX, hS]
  have hsm := hv (Bundle.union X S) T
  rw [hun, hin] at hsm
  simp only [marginal]
  rw [sub_le_iff_le_add]
  have h1 := add_le_add_right hsm (-v S)
  have hr : v (Bundle.union X T) + v S + (-v S) = v (Bundle.union X T) := by
    rw [← LinearOrderedField.sub_eq_add_neg, add_sub_cancel]
  have hm : v (Bundle.union X S) + v T + (-v S) = (v (Bundle.union X S) - v S) + v T := by
    rw [LinearOrderedField.add_assoc, LinearOrderedField.add_comm (v T) (-v S),
        ← LinearOrderedField.add_assoc, ← LinearOrderedField.sub_eq_add_neg]
  rw [hr, hm] at h1
  exact h1

/-- Claim 2 (pairwise form): `v(X ∪ T | S) ≤ v(X | S) + v(T | S)` for mutually disjoint
    `X, T, S`. -/
theorem submodular_marginal_union_le {v : Valuation K m} (hv : IsSubmodular v)
    {X T S : Bundle m} (hXT : Bundle.Disjoint X T) (hTS : Bundle.Disjoint T S) :
    marginal v (Bundle.union X T) S ≤ marginal v X S + marginal v T S := by
  have hchain : marginal v (Bundle.union X T) S = marginal v X S + marginal v T (Bundle.union X S) := by
    simp only [marginal]
    have hu : Bundle.union (Bundle.union X T) S = Bundle.union T (Bundle.union X S) := by
      funext h; simp [Bundle.union, Bool.or_left_comm, Bool.or_assoc]
    rw [hu]
    rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
        LinearOrderedField.sub_eq_add_neg]
    rw [LinearOrderedField.add_comm (v (Bundle.union X S) + -v S)]
    rw [LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc (-v (Bundle.union X S)),
        neg_add_cancel, LinearOrderedField.zero_add]
  rw [hchain]
  apply LinearOrderedField.add_le_add_left
  apply submodular_marginal_antitone hv (Bundle.subset_union_right X S)
  intro g hg
  simp [Bundle.union, (Bundle.disjoint_symm hXT) g hg, hTS g hg]

/-- List telescoping upper bound: adding a duplicate-free list `l` disjoint from `S` increases `v`
    by at most the sum of single-item marginals at `S`. -/
theorem submodular_insertList_sub_le_sum {v : Valuation K m} (hv : IsSubmodular v)
    (l : List (Fin m)) (hnd : l.Nodup) (S : Bundle m) (hdisj : ∀ g ∈ l, S g = false) :
    v (Bundle.insertList l S) - v S ≤ listSum l (fun g => marginalSingle v g S) := by
  induction l with
  | nil =>
    simp [Bundle.insertList, listSum, sub_self, LinearOrderedField.le_refl]
  | cons g gs ih =>
    have ⟨hgnot, hnd_gs⟩ := List.nodup_cons.mp hnd
    have hdisj_gs : ∀ x ∈ gs, S x = false := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    have hih := ih hnd_gs hdisj_gs
    have hsub : Bundle.Subset S (Bundle.insertList gs S) := by
      intro h hh
      exact Bundle.insertList_mem.mpr (Or.inr hh)
    have hg_not_in : Bundle.insertList gs S g = false := by
      cases hc : Bundle.insertList gs S g with
      | false => rfl
      | true =>
        cases Bundle.insertList_mem.mp hc with
        | inl hmem => exact False.elim (hgnot hmem)
        | inr hSg => rw [hdisj g (List.mem_cons_self ..)] at hSg; cases hSg
    have hstep : marginalSingle v g (Bundle.insertList gs S) ≤ marginalSingle v g S :=
      submodular_marginalSingle_antitone hv hsub hg_not_in
    have htele : v (Bundle.insertList (g :: gs) S) - v S =
        marginalSingle v g (Bundle.insertList gs S) + (v (Bundle.insertList gs S) - v S) := by
      simp only [Bundle.insertList, marginalSingle]
      rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
          LinearOrderedField.sub_eq_add_neg]
      rw [LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc (-v (Bundle.insertList gs S)),
          neg_add_cancel, LinearOrderedField.zero_add]
    rw [htele, listSum_cons]
    exact add_le_add hstep hih

/-- Claim 2 (sum form): `v(T | S) ≤ ∑_{g ∈ T} v(g | S)` for disjoint bundles `T, S`. -/
theorem submodular_marginal_le_sum {v : Valuation K m} (hv : IsSubmodular v)
    {T S : Bundle m} (hdisj : Bundle.Disjoint T S) :
    marginal v T S ≤ listSum (Bundle.elems T) (fun g => marginalSingle v g S) := by
  have h := submodular_insertList_sub_le_sum hv (Bundle.elems T) (Bundle.nodup_elems T) S
    (fun g hg => hdisj g (Bundle.mem_elems.mp hg))
  rw [Bundle.insertList_elems] at h
  exact h

/-- Key non-monotone telescoping bound (Lemma C.2): for any duplicate-free list `l` whose elements
    all belong to `A` and are disjoint from `R ⊆ A`,
    `∑_{g ∈ l} (v(A) - v(A \ {g})) ≤ v(insertList l R) - v(R)`. -/
theorem submodular_backward_sum_le_list {v : Valuation K m} (hv : IsSubmodular v)
    (l : List (Fin m)) (hnd : l.Nodup) (R A : Bundle m)
    (hR_sub : Bundle.Subset R A)
    (hl_sub : ∀ g ∈ l, A g = true)
    (hl_disj : ∀ g ∈ l, R g = false) :
    listSum l (fun g => v A - v (Bundle.erase g A)) ≤ v (Bundle.insertList l R) - v R := by
  induction l with
  | nil =>
    simp [listSum, Bundle.insertList, sub_self, LinearOrderedField.le_refl]
  | cons g gs ih =>
    have ⟨hgnot, hnd_gs⟩ := List.nodup_cons.mp hnd
    have hih := ih hnd_gs (fun x hx => hl_sub x (List.mem_cons_of_mem _ hx))
      (fun x hx => hl_disj x (List.mem_cons_of_mem _ hx))
    have hB_sub_A : Bundle.Subset (Bundle.insertList gs R) A := by
      intro h hh
      cases Bundle.insertList_mem.mp hh with
      | inl hmem => exact hl_sub h (List.mem_cons_of_mem _ hmem)
      | inr hRh => exact hR_sub h hRh
    have hg_not_B : Bundle.insertList gs R g = false := by
      cases hc : Bundle.insertList gs R g with
      | false => rfl
      | true =>
        cases Bundle.insertList_mem.mp hc with
        | inl hmem => exact False.elim (hgnot hmem)
        | inr hRg => rw [hl_disj g (List.mem_cons_self ..)] at hRg; cases hRg
    have hB_sub_erase : Bundle.Subset (Bundle.insertList gs R) (Bundle.erase g A) :=
      Bundle.subset_erase_of_subset_not_mem hB_sub_A hg_not_B
    have hg_not_erase : Bundle.erase g A g = false := by simp [Bundle.erase]
    have hstep : marginalSingle v g (Bundle.erase g A) ≤ marginalSingle v g (Bundle.insertList gs R) :=
      submodular_marginalSingle_antitone hv hB_sub_erase hg_not_erase
    have hAg : A g = true := hl_sub g (List.mem_cons_self ..)
    have hstep' : v A - v (Bundle.erase g A) ≤
        v (Bundle.insert g (Bundle.insertList gs R)) - v (Bundle.insertList gs R) := by
      simpa [marginalSingle, Bundle.insert_erase hAg] using hstep
    have htele : v (Bundle.insertList (g :: gs) R) - v R =
        (v (Bundle.insert g (Bundle.insertList gs R)) - v (Bundle.insertList gs R)) +
        (v (Bundle.insertList gs R) - v R) := by
      simp only [Bundle.insertList]
      rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
          LinearOrderedField.sub_eq_add_neg]
      rw [LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc (-v (Bundle.insertList gs R)),
          neg_add_cancel, LinearOrderedField.zero_add]
    rw [htele, listSum_cons]
    exact add_le_add hstep' hih

/-- Subset backward marginal budget (Lemma C.2 for bundles): for any `S ⊆ A`,
    `∑_{g ∈ S} (v(A) - v(A \ {g})) ≤ v(A) - v(A \ S)`. -/
theorem submodular_backward_sum_le {v : Valuation K m} (hv : IsSubmodular v)
    {S A : Bundle m} (hsub : Bundle.Subset S A) :
    listSum (Bundle.elems S) (fun g => v A - v (Bundle.erase g A)) ≤ v A - v (Bundle.sdiff A S) := by
  have hR_sub : Bundle.Subset (Bundle.sdiff A S) A := by
    intro h hh; simp [Bundle.sdiff] at hh; exact hh.1
  have hl_sub : ∀ g ∈ Bundle.elems S, A g = true :=
    fun g hg => hsub g (Bundle.mem_elems.mp hg)
  have hl_disj : ∀ g ∈ Bundle.elems S, Bundle.sdiff A S g = false := by
    intro g hg
    have hSg : S g = true := Bundle.mem_elems.mp hg
    simp [Bundle.sdiff, hSg]
  have h := submodular_backward_sum_le_list hv (Bundle.elems S) (Bundle.nodup_elems S)
    (Bundle.sdiff A S) A hR_sub hl_sub hl_disj
  rw [Bundle.insertList_elems, Bundle.union_sdiff_of_subset hsub] at h
  exact h

end Valuations

/-- A complete allocation of `m` indivisible goods to `n` agents is a function assigning each good
    to a unique owning agent (equivalently, a disjoint partition `(A_1, ..., A_n)` of `M`). -/
abbrev Allocation (n m : Nat) := Fin m → Fin n

namespace Allocation

variable {n m : Nat}

/-- The bundle assigned to agent `i` under allocation `A`. -/
def bundle (A : Allocation n m) (i : Fin n) : Bundle m :=
  fun g => decide (A g = i)

/-- The allocation obtained from `A` by transferring good `g` to agent `i`. -/
def transfer (A : Allocation n m) (g : Fin m) (i : Fin n) : Allocation n m :=
  fun h => if h = g then i else A h

theorem bundle_disjoint (A : Allocation n m) {i j : Fin n} (hij : i ≠ j) :
    Bundle.Disjoint (bundle A i) (bundle A j) := by
  intro g hgi
  simp only [bundle, decide_eq_true_eq] at hgi
  simp [bundle, hgi, hij]

theorem bundle_transfer_target (A : Allocation n m) (g : Fin m) (i : Fin n) :
    bundle (transfer A g i) i = Bundle.insert g (bundle A i) := by
  funext h
  by_cases hh : h = g
  · subst hh; simp [bundle, transfer, Bundle.insert]
  · simp [bundle, transfer, Bundle.insert, hh]

theorem bundle_transfer_source (A : Allocation n m) (g : Fin m) {i : Fin n} (hne : A g ≠ i) :
    bundle (transfer A g i) (A g) = Bundle.erase g (bundle A (A g)) := by
  funext h
  by_cases hh : h = g
  · subst hh; simp [bundle, transfer, Bundle.erase, hne.symm]
  · simp [bundle, transfer, Bundle.erase, hh]

theorem bundle_transfer_other (A : Allocation n m) (g : Fin m) {i k : Fin n}
    (hki : k ≠ i) (hks : k ≠ A g) :
    bundle (transfer A g i) k = bundle A k := by
  funext h
  by_cases hh : h = g
  · subst hh; simp [bundle, transfer, hki.symm, hks.symm]
  · simp [bundle, transfer, hh]

/-- Complete enumeration of all `n^m` allocations (used to prove MNW existence constructively). -/
def allAllocations (n : Nat) (hn : 0 < n) : (m : Nat) → List (Allocation n m)
  | 0 => [fun g => Fin.elim0 g]
  | m + 1 =>
    (allAllocations n hn m).flatMap fun A =>
      (List.finRange n).map fun i =>
        fun g : Fin (m + 1) =>
          if h : g.val < m then A ⟨g.val, h⟩ else i

theorem allAllocations_ne_nil (n : Nat) (hn : 0 < n) (m : Nat) :
    allAllocations n hn m ≠ [] := by
  induction m with
  | zero => simp [allAllocations]
  | succ m ih =>
    intro hempty
    cases hA : allAllocations n hn m with
    | nil => exact ih hA
    | cons A As =>
      have hi0 : (⟨0, hn⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
      have hmem : (fun g : Fin (m + 1) => if h : g.val < m then A ⟨g.val, h⟩ else ⟨0, hn⟩) ∈
          allAllocations n hn (m + 1) := by
        simp only [allAllocations, hA, List.mem_flatMap, List.mem_map]
        exact ⟨A, List.mem_cons_self .., ⟨0, hn⟩, hi0, rfl⟩
      rw [hempty] at hmem
      cases hmem

theorem mem_allAllocations (n : Nat) (hn : 0 < n) (m : Nat) (A : Allocation n m) :
    A ∈ allAllocations n hn m := by
  induction m with
  | zero =>
    simp only [allAllocations, List.mem_singleton]
    funext g; exact Fin.elim0 g
  | succ m ih =>
    let A0 : Allocation n m := fun g => A ⟨g.val, Nat.lt_succ_of_lt g.isLt⟩
    have hA0 : A0 ∈ allAllocations n hn m := ih A0
    let last : Fin n := A ⟨m, Nat.lt_succ_self m⟩
    have hlast : last ∈ List.finRange n := List.mem_finRange last
    simp only [allAllocations, List.mem_flatMap, List.mem_map]
    refine ⟨A0, hA0, last, hlast, ?_⟩
    funext g
    by_cases hlt : g.val < m
    · simp [A0, hlt]
    · have hval : g.val = m := by have := g.isLt; omega
      have heq : g = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hval
      simp [last, heq]

end Allocation

section FairnessDefinitions

open Classical

variable {K : Type u} [LinearOrderedField K] {n m : Nat}

/-- List of agents receiving strictly positive utility under allocation `A`. -/
noncomputable def posAgents (v : Fin n → Valuation K m) (A : Allocation n m) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide ((0 : K) < v j (Allocation.bundle A j)))

/-- Number of agents receiving strictly positive utility (`|N_e(A)|`). -/
noncomputable def posCount (v : Fin n → Valuation K m) (A : Allocation n m) : Nat :=
  (posAgents v A).length

/-- Product of strictly positive agent utilities (`∏_{j ∈ N_e(A)} v_j(A_j)`). -/
noncomputable def posProd (v : Fin n → Valuation K m) (A : Allocation n m) : K :=
  listProd (posAgents v A) (fun j => v j (Allocation.bundle A j))

theorem mem_posAgents {v : Fin n → Valuation K m} {A : Allocation n m} {j : Fin n} :
    j ∈ posAgents v A ↔ (0 : K) < v j (Allocation.bundle A j) := by
  simp [posAgents, List.mem_filter, List.mem_finRange]

theorem nodup_posAgents (v : Fin n → Valuation K m) (A : Allocation n m) :
    (posAgents v A).Nodup :=
  (List.nodup_finRange n).filter _

/-- Complete-allocation Maximum Nash Welfare (MNW) allocation (Andersen et al., AAAI 2026,
    p. 16637): lexicographically maximizes `(posCount, posProd)` over all complete allocations
    `Fin m → Fin n` (allowing zero-utility agents to hold unwanted goods). Note that for
    non-monotone valuations this strictly differs from Caragiannis et al. (TEAC 2019,
    Algorithm 1), which assigns empty bundles to agents outside the maximum positive-utility
    subset and can fail Pareto optimality (see `teac_algorithm1_fails_po_satiating`). -/
def IsMNW (v : Fin n → Valuation K m) (A : Allocation n m) : Prop :=
  ∀ B : Allocation n m,
    posCount v B < posCount v A ∨
    (posCount v B = posCount v A ∧ posProd v B ≤ posProd v A)

/-- Existence of an MNW allocation for every non-empty agent set (`n ≥ 1`), every `m`, and
    every valuation profile over any linearly ordered field `K`. -/
theorem exists_mnw (hn : 0 < n) (v : Fin n → Valuation K m) :
    ∃ A : Allocation n m, IsMNW v A := by
  obtain ⟨A, _, hmax⟩ := exists_lex_max_of_nonempty
    (Allocation.allAllocations n hn m)
    (Allocation.allAllocations_ne_nil n hn m)
    (posCount v) (posProd v)
  exact ⟨A, fun B => hmax B (Allocation.mem_allAllocations n hn m B)⟩

/-- Strict Pareto domination over complete allocations. -/
def ParetoDominates (v : Fin n → Valuation K m) (B A : Allocation n m) : Prop :=
  (∀ i : Fin n, v i (Allocation.bundle A i) ≤ v i (Allocation.bundle B i)) ∧
  (∃ k : Fin n, v k (Allocation.bundle A k) < v k (Allocation.bundle B k))

/-- Pareto Optimality (PO): no complete allocation Pareto-dominates `A`. -/
def IsPO (v : Fin n → Valuation K m) (A : Allocation n m) : Prop :=
  ∀ B : Allocation n m, ¬ ParetoDominates v B A

/-- Marginal Envy-Freeness up to One Good (MEF1; Caragiannis et al., TEAC 2019;
    Andersen et al., arXiv:2508.12453v1 Definition 18). -/
def IsMEF1 (v : Fin n → Valuation K m) (A : Allocation n m) : Prop :=
  ∀ i j : Fin n,
    (∃ g : Fin m, Allocation.bundle A j g = true) →
    ∃ g : Fin m, Allocation.bundle A j g = true ∧
      marginal (v i) (Bundle.erase g (Allocation.bundle A j)) (Allocation.bundle A i) ≤
        v i (Allocation.bundle A i)

/-- Proportionality up to One Good (PROP1; Conitzer et al., 2017; Andersen et al., AAAI 2026):
    for every agent `i`, either `v_i(A_i) ≥ v_i(M) / n` or there exists `g ∉ A_i` such that
    `v_i(A_i ∪ {g}) ≥ v_i(M) / n`. -/
def IsPROP1 (v : Fin n → Valuation K m) (A : Allocation n m) : Prop :=
  ∀ i : Fin n,
    v i Bundle.full / natCast K n ≤ v i (Allocation.bundle A i) ∨
    ∃ g : Fin m, Allocation.bundle A i g = false ∧
      v i Bundle.full / natCast K n ≤ v i (Bundle.insert g (Allocation.bundle A i))

theorem isPROP1_iff_mul (hn : 0 < n) (v : Fin n → Valuation K m) (A : Allocation n m) :
    IsPROP1 v A ↔
      ∀ i : Fin n,
        v i Bundle.full ≤ v i (Allocation.bundle A i) * natCast K n ∨
        ∃ g : Fin m, Allocation.bundle A i g = false ∧
          v i Bundle.full ≤ v i (Bundle.insert g (Allocation.bundle A i)) * natCast K n := by
  have hnpos : (0 : K) < natCast K n := natCast_pos hn
  simp only [IsPROP1, div_le_iff_le_mul hnpos]

/-- Envy-Freeness up to One Good (EF1; Budish, 2011; Andersen et al., AAAI 2026). -/
def IsEF1 (v : Fin n → Valuation K m) (A : Allocation n m) : Prop :=
  ∀ i j : Fin n,
    v i (Allocation.bundle A j) ≤ v i (Allocation.bundle A i) ∨
    ∃ g : Fin m, Allocation.bundle A j g = true ∧
      v i (Bundle.erase g (Allocation.bundle A j)) ≤ v i (Allocation.bundle A i)

end FairnessDefinitions

end SatiatingFairness
