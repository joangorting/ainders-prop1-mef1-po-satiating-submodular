import SatiatingFairness.Basic

/-!
# NP-Hardness Reduction: PROP1 + PO Recovers Simple Max-Cut (Proposition 2)

For any finite simple graph `G = (V, E)` on `d` vertices represented by `adj : Fin d → Fin d → Bool`,
we construct an instance with `n = 2` agents and `m = 2 * d + 2` indivisible goods (`d` vertex goods
and `d + 2` isolated goods) with `C = |E| + 1` and valuations over any linearly ordered field `K`:
  * `v₁(S) = C * |S| + cut_G(S ∩ V)`
  * `v₂(S) = C * |S|`

We prove in pure Lean 4.36.0 (`Init` only) that:
  1. Both `v₁` and `v₂` are normalized, non-negative, **monotone**, and submodular (hence satiating submodular).
  2. Every complete allocation `A` satisfying `IsPROP1` and `IsPO` for `(v₁, v₂)` satisfies
     `d ≤ |A₁| ≤ d + 2` and `cut_G(A₁ ∩ V) ≥ cut_G(U)` for every `U ⊆ V` — i.e., `A₁ ∩ V` is a
     **maximum cut** of `G`.
-/

namespace SatiatingFairness

open LinearOrderedField
open LOF

universe u

section Helpers

private theorem natCast_lt_natCast {K : Type u} [LinearOrderedField K] {a b : Nat} (h : a < b) :
    natCast K a < natCast K b := by
  have h1 : a + 1 ≤ b := h
  have hle : natCast K (a + 1) ≤ natCast K b := natCast_le_natCast h1
  have hlt : natCast K a < natCast K (a + 1) := by
    rw [natCast_succ]
    have h01 : (0 : K) < 1 := zero_lt_one
    have h2 := add_lt_add_left h01 (natCast K a)
    rw [add_zero] at h2
    exact h2
  exact lt_of_lt_of_le hlt hle

private theorem natCast_le_iff {K : Type u} [LinearOrderedField K] {a b : Nat} :
    natCast K a ≤ natCast K b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hle : a ≤ b
    · exact hle
    · exfalso
      have hgt : b < a := by omega
      exact not_lt_of_le h (natCast_lt_natCast hgt)
  · exact natCast_le_natCast

private theorem natCast_mul {K : Type u} [LinearOrderedField K] (a b : Nat) :
    natCast K (a * b) = natCast K a * natCast K b := by
  induction a with
  | zero =>
    simp only [Nat.zero_mul, natCast_zero]
    exact (zero_mul (natCast K b)).symm
  | succ k ih =>
    rw [Nat.succ_mul, natCast_add, ih, natCast_succ, add_mul, one_mul]

private theorem natCast_mul_two {K : Type u} [LinearOrderedField K] (a : Nat) :
    natCast K a * natCast K 2 = natCast K (a * 2) :=
  (natCast_mul a 2).symm

private theorem filter_length_le {α : Type u} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filter, List.length]
    cases p x
    · exact Nat.le_trans (filter_length_le p xs) (Nat.le_succ _)
    · exact Nat.succ_le_succ (filter_length_le p xs)

private theorem filter_length_add_not {α : Type u} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    simp only [List.filter, List.length]
    cases p x <;> simp only [Bool.not_false, Bool.not_true, List.length] <;>
      have ih := filter_length_add_not p xs <;> omega

private theorem filter_length_union_inter {α : Type u} (p q : α → Bool) :
    ∀ l : List α,
      (l.filter (fun x => p x || q x)).length + (l.filter (fun x => p x && q x)).length =
      (l.filter p).length + (l.filter q).length
  | [] => rfl
  | x :: xs => by
    simp only [List.filter]
    have ih := filter_length_union_inter p q xs
    cases p x <;> cases q x <;> simp only [Bool.false_or, Bool.true_or, Bool.false_and, Bool.true_and, List.length] <;> omega

private theorem filter_length_mono {α : Type u} {p q : α → Bool}
    (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filter]
    have ih := filter_length_mono hpq xs
    cases hpx : p x
    · cases q x <;> simp only [List.length] <;> omega
    · have hqx := hpq x hpx
      rw [hqx]
      simp only [List.length]
      omega

private theorem filter_length_strict_mono {α : Type u} {p q : α → Bool}
    (hpq : ∀ x, p x = true → q x = true) :
    ∀ {l : List α} {x0 : α}, x0 ∈ l → p x0 = false → q x0 = true →
      (l.filter p).length + 1 ≤ (l.filter q).length
  | [], _, hmem, _, _ => nomatch hmem
  | x :: xs, x0, hmem, hp0, hq0 => by
    simp only [List.filter]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      rw [hp0, hq0]
      simp only [List.length]
      have hle := filter_length_mono hpq xs
      omega
    | inr htail =>
      have ih := filter_length_strict_mono hpq htail hp0 hq0
      cases hpx : p x
      · cases q x <;> simp only [List.length] <;> omega
      · have hqx := hpq x hpx
        rw [hqx]
        simp only [List.length]
        omega

private theorem filter_length_ext {α : Type u} {p q : α → Bool}
    (h : ∀ x, p x = q x) (l : List α) :
    (l.filter p).length = (l.filter q).length := by
  have hf : p = q := funext h
  rw [hf]

private theorem bundle_card_empty (m : Nat) : Bundle.card (Bundle.empty : Bundle m) = 0 := by
  unfold Bundle.card Bundle.elems Bundle.empty
  suffices ∀ l : List (Fin m), (l.filter (fun _ => false)).length = 0 from this _
  intro l
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [List.filter, ih]

private theorem bundle_card_full (m : Nat) : Bundle.card (Bundle.full : Bundle m) = m := by
  unfold Bundle.card Bundle.elems Bundle.full
  suffices ∀ l : List (Fin m), (l.filter (fun _ => true)).length = l.length by
    rw [this, List.length_finRange]
  intro l
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [List.filter, ih]

private theorem bundle_card_le {m : Nat} (S : Bundle m) : Bundle.card S ≤ m := by
  unfold Bundle.card Bundle.elems
  exact Nat.le_trans (filter_length_le S (List.finRange m)) (by rw [List.length_finRange]; exact Nat.le_refl m)

private theorem bundle_card_union_inter {m : Nat} (S T : Bundle m) :
    Bundle.card (Bundle.union S T) + Bundle.card (Bundle.inter S T) =
    Bundle.card S + Bundle.card T :=
  filter_length_union_inter S T (List.finRange m)

private theorem bundle_card_insert_le {m : Nat} (g : Fin m) (S : Bundle m) :
    Bundle.card (Bundle.insert g S) ≤ Bundle.card S + 1 := by
  unfold Bundle.card Bundle.elems Bundle.insert
  suffices ∀ l : List (Fin m), l.Nodup →
      (l.filter (fun h => decide (h = g) || S h)).length ≤ (l.filter S).length + 1 from
    this (List.finRange m) (List.nodup_finRange m)
  intro l hnd
  induction l with
  | nil => simp [List.filter]
  | cons x xs ih =>
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not_in : x ∉ xs := (List.nodup_cons.mp hnd).1
    simp only [List.filter]
    by_cases hxg : x = g
    · subst hxg
      have hsame : ∀ y ∈ xs, (decide (y = x) || S y) = S y := by
        intro y hy
        have hne : y ≠ x := fun h => hx_not_in (h ▸ hy)
        simp [hne]
      have hfilt : xs.filter (fun h => decide (h = x) || S h) = xs.filter S :=
        List.filter_congr hsame
      rw [hfilt]
      simp only [decide_true, Bool.true_or]
      cases S x <;> simp only [List.length] <;> omega
    · simp only [decide_eq_false hxg, Bool.false_or]
      have ih' := ih hnd_xs
      cases S x <;> simp only [List.length] <;> omega

private theorem bundle_card_alloc2 {m : Nat} (A : Allocation 2 m) :
    Bundle.card (Allocation.bundle A 0) + Bundle.card (Allocation.bundle A 1) = m := by
  have hnot : ∀ g : Fin m, Allocation.bundle A 1 g = !(Allocation.bundle A 0 g) := by
    intro g
    unfold Allocation.bundle
    match hAg : A g with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  unfold Bundle.card Bundle.elems
  rw [filter_length_ext hnot]
  rw [filter_length_add_not (Allocation.bundle A 0) (List.finRange m), List.length_finRange]

private theorem bundle_card_mono_strict {m : Nat} {S T : Bundle m} (hsub : Bundle.Subset S T) :
    S = T ∨ Bundle.card S + 1 ≤ Bundle.card T := by
  by_cases heq : S = T
  · exact Or.inl heq
  · right
    have hex : ∃ g : Fin m, S g = false ∧ T g = true := by
      apply Classical.byContradiction
      intro hne
      apply heq
      funext g
      cases hSg : S g
      · cases hTg : T g
        · rfl
        · exfalso; exact hne ⟨g, hSg, hTg⟩
      · exact (hsub g hSg).symm
    obtain ⟨g0, hS0, hT0⟩ := hex
    unfold Bundle.card Bundle.elems
    exact filter_length_strict_mono hsub (List.mem_finRange g0) hS0 hT0

private def countNat (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countNat f n + if f n then 1 else 0

private theorem countNat_congr {f g : Nat → Bool} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : countNat f n = countNat g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countNat]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem countNat_add (f : Nat → Bool) (a b : Nat) :
    countNat f (a + b) = countNat f a + countNat (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [countNat]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [countNat]
    rw [ih]
    omega

private theorem countNat_prefix : ∀ (n t : Nat), t ≤ n →
    countNat (fun i => decide (i < t)) n = t
  | 0, t, ht => by
    have : t = 0 := by omega
    subst this; rfl
  | k + 1, t, ht => by
    simp only [countNat]
    by_cases htk : t ≤ k
    · rw [countNat_prefix k t htk]
      have hfalse : ¬ (k < t) := by omega
      simp [hfalse]
    · have hteq : t = k + 1 := by omega
      subst hteq
      have hcongr : countNat (fun i => decide (i < k + 1)) k = countNat (fun i => decide (i < k)) k :=
        countNat_congr (fun i hi => by simp [hi, show i < k + 1 by omega])
      rw [hcongr, countNat_prefix k k (Nat.le_refl k)]
      simp

private theorem filter_finRange_eq_countNat :
    ∀ (m : Nat) (p : Fin m → Bool),
      ((List.finRange m).filter p).length =
        countNat (fun i => if h : i < m then p ⟨i, h⟩ else false) m
  | 0, _ => rfl
  | m + 1, p => by
    rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map, List.length_map]
    have ih := filter_finRange_eq_countNat m (p ∘ Fin.castSucc)
    rw [ih]
    have hcongr :
        countNat (fun i => if h : i < m then (p ∘ Fin.castSucc) ⟨i, h⟩ else false) m =
        countNat (fun i => if h : i < m + 1 then p ⟨i, h⟩ else false) m := by
      apply countNat_congr
      intro i hi
      simp only [dite_eq_left hi, dite_eq_left (show i < m + 1 by omega), Function.comp, Fin.castSucc]
      rfl
    rw [hcongr]
    simp only [countNat, dite_eq_left (Nat.lt_succ_self m), List.filter_cons, List.filter_nil]
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast]
    cases p (Fin.last m) <;> simp

end Helpers

/-! ## Simple Graph Cut Function and Monotone Submodular Reduction -/

/-- Monotonicity of a valuation function. -/
def IsMonotone {K : Type u} [LinearOrderedField K] {m : Nat} (v : Valuation K m) : Prop :=
  ∀ S T : Bundle m, Bundle.Subset S T → v S ≤ v T

/-- Ordered list of undirected edges `{u, v}` (`u < v`) of a simple graph on `Fin d`. -/
def graphEdges (d : Nat) (adj : Fin d → Fin d → Bool) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap fun u =>
    ((List.finRange d).filter fun v => decide (u.val < v.val) && adj u v).map fun v => (u, v)

/-- Number of undirected edges `|E|` of the graph on `Fin d`. -/
def numEdges (d : Nat) (adj : Fin d → Fin d → Bool) : Nat :=
  (graphEdges d adj).length

/-- Single-edge cut indicator for unordered pair `(u, v)`. -/
def edgeCut {d : Nat} (e : Fin d × Fin d) (U : Bundle d) : Nat :=
  if U e.1 != U e.2 then 1 else 0

/-- Sum of a `Nat`-valued function over a list. -/
def listSumNat {α : Type u} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSumNat f xs

/-- Cut value `cut_G(U)`: number of edges `{u, v} ∈ E` with `u ∈ U` and `v ∉ U` (or vice versa). -/
def cutVal (d : Nat) (adj : Fin d → Fin d → Bool) (U : Bundle d) : Nat :=
  listSumNat (fun e => edgeCut e U) (graphEdges d adj)

private theorem edgeCut_le_one {d : Nat} (e : Fin d × Fin d) (U : Bundle d) :
    edgeCut e U ≤ 1 := by
  unfold edgeCut
  cases (U e.1 != U e.2) <;> decide

private theorem edgeCut_submodular {d : Nat} (e : Fin d × Fin d) (S T : Bundle d) :
    edgeCut e (Bundle.union S T) + edgeCut e (Bundle.inter S T) ≤ edgeCut e S + edgeCut e T := by
  unfold edgeCut Bundle.union Bundle.inter
  cases S e.1 <;> cases S e.2 <;> cases T e.1 <;> cases T e.2 <;> decide

private theorem listSumNat_le_length {α : Type u} {f : α → Nat} (hf : ∀ x, f x ≤ 1) :
    ∀ l : List α, listSumNat f l ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [listSumNat, List.length]
    have h1 := hf x
    have h2 := listSumNat_le_length hf xs
    omega

private theorem listSumNat_zero {α : Type u} {f : α → Nat} (hf : ∀ x, f x = 0) :
    ∀ l : List α, listSumNat f l = 0
  | [] => rfl
  | x :: xs => by
    simp only [listSumNat, hf x, Nat.zero_add]
    exact listSumNat_zero hf xs

private theorem listSumNat_submodular {α : Type u} {f1 f2 g1 g2 : α → Nat}
    (h : ∀ x, f1 x + f2 x ≤ g1 x + g2 x) :
    ∀ l : List α, listSumNat f1 l + listSumNat f2 l ≤ listSumNat g1 l + listSumNat g2 l
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [listSumNat]
    have h1 := h x
    have h2 := listSumNat_submodular h xs
    omega

theorem cutVal_le_numEdges (d : Nat) (adj : Fin d → Fin d → Bool) (U : Bundle d) :
    cutVal d adj U ≤ numEdges d adj :=
  listSumNat_le_length (fun e => edgeCut_le_one e U) (graphEdges d adj)

theorem cutVal_empty (d : Nat) (adj : Fin d → Fin d → Bool) :
    cutVal d adj Bundle.empty = 0 :=
  listSumNat_zero (fun _ => rfl) (graphEdges d adj)

theorem cutVal_full (d : Nat) (adj : Fin d → Fin d → Bool) :
    cutVal d adj Bundle.full = 0 :=
  listSumNat_zero (fun _ => rfl) (graphEdges d adj)

theorem cutVal_submodular (d : Nat) (adj : Fin d → Fin d → Bool) (S T : Bundle d) :
    cutVal d adj (Bundle.union S T) + cutVal d adj (Bundle.inter S T) ≤
    cutVal d adj S + cutVal d adj T :=
  listSumNat_submodular (fun e => edgeCut_submodular e S T) (graphEdges d adj)

/-- Restrict a bundle on `2 * d + 2` goods to the `d` vertex goods `{0, ..., d - 1}`. -/
def restrictVertex (d : Nat) (S : Bundle (2 * d + 2)) : Bundle d :=
  fun u => S ⟨u.val, by omega⟩

private theorem restrictVertex_empty (d : Nat) :
    restrictVertex d Bundle.empty = Bundle.empty := rfl

private theorem restrictVertex_full (d : Nat) :
    restrictVertex d Bundle.full = Bundle.full := rfl

private theorem restrictVertex_union (d : Nat) (S T : Bundle (2 * d + 2)) :
    restrictVertex d (Bundle.union S T) = Bundle.union (restrictVertex d S) (restrictVertex d T) := rfl

private theorem restrictVertex_inter (d : Nat) (S T : Bundle (2 * d + 2)) :
    restrictVertex d (Bundle.inter S T) = Bundle.inter (restrictVertex d S) (restrictVertex d T) := rfl

/-- Natural-number valuation for agent `i ∈ {0, 1}` in the Simple Max-Cut reduction. -/
def maxCutValNat (d : Nat) (adj : Fin d → Fin d → Bool) (i : Fin 2) (S : Bundle (2 * d + 2)) : Nat :=
  let C := numEdges d adj + 1
  match i.val with
  | 0 => C * Bundle.card S + cutVal d adj (restrictVertex d S)
  | _ => C * Bundle.card S

/-- Field-valued valuations `v₁(S) = C|S| + cut_G(S ∩ V)` and `v₂(S) = C|S|` for Proposition 2. -/
def vMaxCut {K : Type u} [LinearOrderedField K] (d : Nat) (adj : Fin d → Fin d → Bool) :
    Fin 2 → Valuation K (2 * d + 2) :=
  fun i S => natCast K (maxCutValNat d adj i S)

/-- Both valuations in the Max-Cut reduction are normalized, non-negative, monotone, and submodular. -/
theorem vMaxCut_monotone_submodular {K : Type u} [LinearOrderedField K]
    (d : Nat) (adj : Fin d → Fin d → Bool) (i : Fin 2) :
    IsSatiatingSubmodular (vMaxCut (K := K) d adj i) ∧
    IsMonotone (vMaxCut (K := K) d adj i) := by
  have hzero : vMaxCut (K := K) d adj i Bundle.empty = 0 := by
    unfold vMaxCut maxCutValNat
    match i with
    | ⟨0, _⟩ =>
      simp only [bundle_card_empty, restrictVertex_empty, cutVal_empty, Nat.mul_zero, Nat.add_zero]
      exact natCast_zero
    | ⟨1, _⟩ =>
      simp only [bundle_card_empty, Nat.mul_zero]
      exact natCast_zero
  have hnn : ∀ S, (0 : K) ≤ vMaxCut (K := K) d adj i S := fun S => natCast_nonneg _
  have hsm : IsSubmodular (vMaxCut (K := K) d adj i) := by
    intro S T
    unfold vMaxCut
    rw [← natCast_add, ← natCast_add]
    apply natCast_le_natCast
    have hcard := bundle_card_union_inter S T
    unfold maxCutValNat
    match i with
    | ⟨0, _⟩ =>
      simp only [restrictVertex_union, restrictVertex_inter]
      have hcut := cutVal_submodular d adj (restrictVertex d S) (restrictVertex d T)
      have hmul : (numEdges d adj + 1) * Bundle.card (Bundle.union S T) +
                  (numEdges d adj + 1) * Bundle.card (Bundle.inter S T) =
                  (numEdges d adj + 1) * Bundle.card S + (numEdges d adj + 1) * Bundle.card T := by
        rw [← Nat.mul_add, hcard, Nat.mul_add]
      omega
    | ⟨1, _⟩ =>
      simp only []
      rw [← Nat.mul_add, hcard, Nat.mul_add]
      exact Nat.le_refl _
  have hmono : IsMonotone (vMaxCut (K := K) d adj i) := by
    intro S T hsub
    unfold vMaxCut
    apply natCast_le_natCast
    cases bundle_card_mono_strict hsub with
    | inl heq =>
      subst heq
      exact Nat.le_refl _
    | inr hlt =>
      unfold maxCutValNat
      match i with
      | ⟨0, _⟩ =>
        simp only []
        have hcutS := cutVal_le_numEdges d adj (restrictVertex d S)
        have hmul : (numEdges d adj + 1) * (Bundle.card S + 1) ≤ (numEdges d adj + 1) * Bundle.card T :=
          Nat.mul_le_mul_left _ hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      | ⟨1, _⟩ =>
        simp only []
        exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨⟨hzero, hnn, hsm⟩, hmono⟩

/-- **Proposition 2 (NP-Hardness Reduction: PROP1 + PO Recovers Simple Max-Cut).**
    For any finite simple graph `G = (V, E)` on `d` vertices (`adj : Fin d → Fin d → Bool`)
    and any linearly ordered field `K`:
    1. Both valuations `vMaxCut d adj 0` and `vMaxCut d adj 1` on `m = 2d + 2` goods are
       monotone and satiating submodular.
    2. For every complete allocation `A : Allocation 2 (2 * d + 2)` that is both `PROP1` and `PO`:
       * Agent 0 holds `d ≤ |A₀| ≤ d + 2` goods; and
       * The vertex subset `A₀ ∩ V` is a **maximum cut** of `G`, i.e.
         `∀ U : Bundle d, cutVal d adj U ≤ cutVal d adj (restrictVertex d (Allocation.bundle A 0))`. -/
theorem prop1_po_recovers_max_cut {K : Type u} [LinearOrderedField K]
    (d : Nat) (adj : Fin d → Fin d → Bool) :
    (∀ i : Fin 2, IsSatiatingSubmodular (vMaxCut (K := K) d adj i) ∧
                  IsMonotone (vMaxCut (K := K) d adj i)) ∧
    ∀ A : Allocation 2 (2 * d + 2),
      IsPROP1 (vMaxCut (K := K) d adj) A →
      IsPO (vMaxCut (K := K) d adj) A →
      (d ≤ Bundle.card (Allocation.bundle A 0) ∧
       Bundle.card (Allocation.bundle A 0) ≤ d + 2) ∧
      (∀ U : Bundle d,
        cutVal d adj U ≤ cutVal d adj (restrictVertex d (Allocation.bundle A 0))) := by
  refine ⟨fun i => vMaxCut_monotone_submodular d adj i, ?_⟩
  intro A hprop1 hpo
  let v : Fin 2 → Valuation K (2 * d + 2) := vMaxCut (K := K) d adj
  let C : Nat := numEdges d adj + 1
  let A0 : Bundle (2 * d + 2) := Allocation.bundle A 0
  let A1 : Bundle (2 * d + 2) := Allocation.bundle A 1
  let k : Nat := Bundle.card A0
  have hsum_card : k + Bundle.card A1 = 2 * d + 2 := bundle_card_alloc2 A
  have hprop1_mul := (isPROP1_iff_mul (show 0 < 2 by decide) v A).mp hprop1

  -- Full bundle valuations
  have hv0_full : v 0 Bundle.full = natCast K (C * (2 * d + 2)) := by
    show natCast K (C * Bundle.card (Bundle.full : Bundle (2 * d + 2)) +
      cutVal d adj (restrictVertex d Bundle.full)) = _
    rw [bundle_card_full, restrictVertex_full, cutVal_full, Nat.add_zero]
  have hv1_full : v 1 Bundle.full = natCast K (C * (2 * d + 2)) := by
    show natCast K (C * Bundle.card (Bundle.full : Bundle (2 * d + 2))) = _
    rw [bundle_card_full]
  have hCfull : C * (2 * d + 2) = 2 * (C * d) + 2 * C := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm C 2, Nat.mul_assoc]

  -- Step 1a: PROP1 for agent 0 forces d ≤ k
  have hk_lo : d ≤ k := by
    apply Classical.byContradiction
    intro hlt
    have hk_le : k + 1 ≤ d := by omega
    cases hprop1_mul 0 with
    | inl hself =>
      rw [hv0_full] at hself
      have hmul : v 0 A0 * natCast K 2 = natCast K ((C * k + cutVal d adj (restrictVertex d A0)) * 2) :=
        natCast_mul_two _
      rw [hmul] at hself
      have hnat := natCast_le_iff.mp hself
      have hcut := cutVal_le_numEdges d adj (restrictVertex d A0)
      have hCk : C * k + C ≤ C * d := by
        have h := Nat.mul_le_mul_left C hk_le
        rw [Nat.mul_add, Nat.mul_one] at h
        exact h
      have hE : numEdges d adj + 1 = C := rfl
      omega
    | inr hex =>
      obtain ⟨g, _, hadd⟩ := hex
      rw [hv0_full] at hadd
      have hmul : v 0 (Bundle.insert g A0) * natCast K 2 =
          natCast K ((C * Bundle.card (Bundle.insert g A0) +
            cutVal d adj (restrictVertex d (Bundle.insert g A0))) * 2) :=
        natCast_mul_two _
      rw [hmul] at hadd
      have hnat := natCast_le_iff.mp hadd
      have hcard_ins : Bundle.card (Bundle.insert g A0) ≤ d :=
        Nat.le_trans (bundle_card_insert_le g A0) hk_le
      have hcut := cutVal_le_numEdges d adj (restrictVertex d (Bundle.insert g A0))
      have hCins : C * Bundle.card (Bundle.insert g A0) ≤ C * d := Nat.mul_le_mul_left C hcard_ins
      have hE : numEdges d adj + 1 = C := rfl
      omega

  -- Step 1b: PROP1 for agent 1 forces k ≤ d + 2
  have hk_hi : k ≤ d + 2 := by
    apply Classical.byContradiction
    intro hgt
    have hk1_le : Bundle.card A1 + 1 ≤ d := by omega
    cases hprop1_mul 1 with
    | inl hself =>
      rw [hv1_full] at hself
      have hmul : v 1 A1 * natCast K 2 = natCast K ((C * Bundle.card A1) * 2) :=
        natCast_mul_two _
      rw [hmul] at hself
      have hnat := natCast_le_iff.mp hself
      have hCk1 : C * Bundle.card A1 ≤ C * d := Nat.mul_le_mul_left C (by omega)
      have hCpos : 0 < C := Nat.succ_pos _
      omega
    | inr hex =>
      obtain ⟨g, _, hadd⟩ := hex
      rw [hv1_full] at hadd
      have hmul : v 1 (Bundle.insert g A1) * natCast K 2 =
          natCast K ((C * Bundle.card (Bundle.insert g A1)) * 2) :=
        natCast_mul_two _
      rw [hmul] at hadd
      have hnat := natCast_le_iff.mp hadd
      have hcard_ins : Bundle.card (Bundle.insert g A1) ≤ d :=
        Nat.le_trans (bundle_card_insert_le g A1) hk1_le
      have hCins : C * Bundle.card (Bundle.insert g A1) ≤ C * d := Nat.mul_le_mul_left C hcard_ins
      have hCpos : 0 < C := Nat.succ_pos _
      omega

  -- Step 2: PO forces A0 ∩ V to maximize cutVal over all U : Bundle d
  refine ⟨⟨hk_lo, hk_hi⟩, ?_⟩
  intro U
  apply Classical.byContradiction
  intro hnotle
  change ¬ cutVal d adj U ≤ cutVal d adj (restrictVertex d A0) at hnotle
  have hlt_cut : cutVal d adj (restrictVertex d A0) < cutVal d adj U := by omega
  let r : Nat := Bundle.card U
  have hr_le : r ≤ d := bundle_card_le U
  let t : Nat := k - r
  have ht_le : t ≤ d + 2 := by omega
  -- Construct alternative allocation B giving agent 0 exactly U on vertex goods and t isolated goods
  let B : Allocation 2 (2 * d + 2) := fun g =>
    if hg : g.val < d then
      if U ⟨g.val, hg⟩ then 0 else 1
    else
      if g.val - d < t then 0 else 1
  have hB0_vert : restrictVertex d (Allocation.bundle B 0) = U := by
    funext u
    unfold restrictVertex Allocation.bundle
    simp only [B, u.isLt, dite_true]
    cases U u <;> rfl
  have hB0_card : Bundle.card (Allocation.bundle B 0) = k := by
    unfold Bundle.card Bundle.elems
    rw [filter_finRange_eq_countNat (2 * d + 2) (Allocation.bundle B 0)]
    let fB : Nat → Bool := fun i => if h : i < 2 * d + 2 then Allocation.bundle B 0 ⟨i, h⟩ else false
    change countNat fB (2 * d + 2) = k
    have hsplit : countNat fB (2 * d + 2) = countNat fB (d + (d + 2)) := by
      congr 1; omega
    rw [hsplit, countNat_add]
    have hv_part : countNat fB d = r := by
      have hU_eq : r = countNat (fun i => if h : i < d then U ⟨i, h⟩ else false) d :=
        filter_finRange_eq_countNat d U
      rw [hU_eq]
      apply countNat_congr
      intro i hi
      simp only [fB, show i < 2 * d + 2 by omega, hi, dite_true, Allocation.bundle, B]
      cases U ⟨i, hi⟩ <;> rfl
    have hi_part : countNat (fun j => fB (d + j)) (d + 2) = t := by
      rw [← countNat_prefix (d + 2) t ht_le]
      apply countNat_congr
      intro j hj
      have hnotlt : ¬ (d + j < d) := by omega
      have hsub : d + j - d = j := by omega
      simp only [fB, show d + j < 2 * d + 2 by omega, dite_true, Allocation.bundle, B, hnotlt, dite_false, hsub]
      by_cases hjt : j < t
      · simp [hjt]
      · simp [hjt]
    rw [hv_part, hi_part]
    omega
  have hB1_card : Bundle.card (Allocation.bundle B 1) = Bundle.card A1 := by
    have hBsum := bundle_card_alloc2 B
    omega
  have hv0_gt : v 0 A0 < v 0 (Allocation.bundle B 0) := by
    show natCast K (C * k + cutVal d adj (restrictVertex d A0)) <
         natCast K (C * Bundle.card (Allocation.bundle B 0) +
           cutVal d adj (restrictVertex d (Allocation.bundle B 0)))
    rw [hB0_card, hB0_vert]
    exact natCast_lt_natCast (by omega)
  have hv1_eq : v 1 A1 = v 1 (Allocation.bundle B 1) := by
    show natCast K (C * Bundle.card A1) = natCast K (C * Bundle.card (Allocation.bundle B 1))
    rw [hB1_card]
  have hdom : ParetoDominates v B A := by
    refine ⟨?_, ⟨0, hv0_gt⟩⟩
    intro j
    match j with
    | ⟨0, _⟩ => exact LOF.le_of_lt hv0_gt
    | ⟨1, _⟩ =>
      have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
      show v 1 A1 ≤ v 1 (Allocation.bundle B 1)
      rw [hv1_eq]
      exact le_refl _
  exact hpo B hdom

end SatiatingFairness
