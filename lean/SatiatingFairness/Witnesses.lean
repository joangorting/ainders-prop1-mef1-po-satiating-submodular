import SatiatingFairness.MainTheorems

universe u

namespace SatiatingFairness

open LOF

section IntRatHelpers

theorem intCast_sub_rat (a b : Int) : ((a - b : Int) : Rat) = (a : Rat) - (b : Rat) := by
  have h : (a : Rat) = ((a - b : Int) : Rat) + (b : Rat) := by
    rw [← Rat.intCast_add]
    congr 1
    omega
  rw [h, add_sub_cancel]

theorem intCast_one_rat : ((1 : Int) : Rat) = (1 : Rat) := rfl

theorem natCast_rat_eq_intCast (n : Nat) : natCast Rat n = ((n : Int) : Rat) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [natCast_succ, ih, ← intCast_one_rat, ← Rat.intCast_add]
    congr 1

theorem fin1_elim {P : Fin 1 → Prop} (x : Fin 1) (h0 : P 0) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0

theorem fin2_elim {P : Fin 2 → Prop} (x : Fin 2)
    (h0 : P 0) (h1 : P 1) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

theorem fin3_elim {P : Fin 3 → Prop} (x : Fin 3)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

theorem fin4_elim {P : Fin 4 → Prop} (x : Fin 4)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

/-- Bitmask encoding for `Bundle 1` (`0..1`). -/
def mask1 (S : Bundle 1) : Nat :=
  if S 0 then 1 else 0

/-- Bitmask encoding for `Bundle 2` (`0..3`). -/
def mask2 (S : Bundle 2) : Nat :=
  (if S 0 then 1 else 0) +
  (if S 1 then 2 else 0)

/-- Bitmask encoding for `Bundle 3` (`0..7`). -/
def mask3 (S : Bundle 3) : Nat :=
  (if S 0 then 1 else 0) +
  (if S 1 then 2 else 0) +
  (if S 2 then 4 else 0)

/-- Bitmask encoding for `Bundle 4` (`0..15`). -/
def mask4 (S : Bundle 4) : Nat :=
  (if S 0 then 1 else 0) +
  (if S 1 then 2 else 0) +
  (if S 2 then 4 else 0) +
  (if S 3 then 8 else 0)

theorem mask1_lt (S : Bundle 1) : mask1 S < 2 := by
  unfold mask1; cases S 0 <;> decide

theorem mask2_lt (S : Bundle 2) : mask2 S < 4 := by
  unfold mask2; cases S 0 <;> cases S 1 <;> decide

theorem mask3_lt (S : Bundle 3) : mask3 S < 8 := by
  unfold mask3
  cases S 0 <;> cases S 1 <;> cases S 2 <;> decide

theorem mask4_lt (S : Bundle 4) : mask4 S < 16 := by
  unfold mask4
  cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> decide

/-- Decode a 3-bit integer into a `Bundle 3`. -/
def ofMask3 (k : Nat) : Bundle 3 :=
  fun g => (k >>> g.val) &&& 1 == 1

theorem ofMask3_mask3 (S : Bundle 3) : ofMask3 (mask3 S) = S := by
  funext g
  apply fin3_elim g <;> (
    unfold ofMask3 mask3
    cases S 0 <;> cases S 1 <;> cases S 2 <;> rfl
  )

theorem mask1_union (S T : Bundle 1) : mask1 (Bundle.union S T) = (mask1 S) ||| (mask1 T) := by
  unfold mask1 Bundle.union; cases S 0 <;> cases T 0 <;> rfl

theorem mask1_inter (S T : Bundle 1) : mask1 (Bundle.inter S T) = (mask1 S) &&& (mask1 T) := by
  unfold mask1 Bundle.inter; cases S 0 <;> cases T 0 <;> rfl

theorem mask2_union (S T : Bundle 2) : mask2 (Bundle.union S T) = (mask2 S) ||| (mask2 T) := by
  unfold mask2 Bundle.union
  cases S 0 <;> cases S 1 <;> cases T 0 <;> cases T 1 <;> rfl

theorem mask2_inter (S T : Bundle 2) : mask2 (Bundle.inter S T) = (mask2 S) &&& (mask2 T) := by
  unfold mask2 Bundle.inter
  cases S 0 <;> cases S 1 <;> cases T 0 <;> cases T 1 <;> rfl

theorem mask3_union (S T : Bundle 3) : mask3 (Bundle.union S T) = (mask3 S) ||| (mask3 T) := by
  unfold mask3 Bundle.union
  cases S 0 <;> cases S 1 <;> cases S 2 <;>
    cases T 0 <;> cases T 1 <;> cases T 2 <;> rfl

theorem mask3_inter (S T : Bundle 3) : mask3 (Bundle.inter S T) = (mask3 S) &&& (mask3 T) := by
  unfold mask3 Bundle.inter
  cases S 0 <;> cases S 1 <;> cases S 2 <;>
    cases T 0 <;> cases T 1 <;> cases T 2 <;> rfl

theorem mask4_union (S T : Bundle 4) : mask4 (Bundle.union S T) = (mask4 S) ||| (mask4 T) := by
  unfold mask4 Bundle.union
  cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;>
    cases T 0 <;> cases T 1 <;> cases T 2 <;> cases T 3 <;> rfl

theorem mask4_inter (S T : Bundle 4) : mask4 (Bundle.inter S T) = (mask4 S) &&& (mask4 T) := by
  unfold mask4 Bundle.inter
  cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;>
    cases T 0 <;> cases T 1 <;> cases T 2 <;> cases T 3 <;> rfl

/-- Exact 2-agent `posCount` formula for integer-valued `Rat` valuations. -/
theorem posCount_two_int {m : Nat} {v : Fin 2 → Valuation Rat m} {f0 f1 : Bundle m → Int}
    (hv0 : ∀ S, v 0 S = (f0 S : Rat)) (hv1 : ∀ S, v 1 S = (f1 S : Rat))
    (A : Allocation 2 m) :
    posCount v A =
      (if (0 : Int) < f0 (Allocation.bundle A 0) then 1 else 0) +
      (if (0 : Int) < f1 (Allocation.bundle A 1) then 1 else 0) := by
  unfold posCount posAgents
  have hfr : List.finRange 2 = [0, 1] := rfl
  rw [hfr]
  have h0_iff : ((0 : Rat) < v 0 (Allocation.bundle A 0)) ↔
      (0 : Int) < f0 (Allocation.bundle A 0) := by
    rw [hv0]; exact Rat.intCast_lt_intCast
  have h1_iff : ((0 : Rat) < v 1 (Allocation.bundle A 1)) ↔
      (0 : Int) < f1 (Allocation.bundle A 1) := by
    rw [hv1]; exact Rat.intCast_lt_intCast
  have h0_dec : @decide ((0 : Rat) < v 0 (Allocation.bundle A 0)) (Classical.propDecidable _) =
      decide ((0 : Int) < f0 (Allocation.bundle A 0)) := by
    apply Bool.eq_iff_iff.mpr; simp [h0_iff]
  have h1_dec : @decide ((0 : Rat) < v 1 (Allocation.bundle A 1)) (Classical.propDecidable _) =
      decide ((0 : Int) < f1 (Allocation.bundle A 1)) := by
    apply Bool.eq_iff_iff.mpr; simp [h1_iff]
  simp only [List.filter_cons, List.filter_nil, h0_dec, h1_dec]
  by_cases h0 : (0 : Int) < f0 (Allocation.bundle A 0) <;>
    by_cases h1 : (0 : Int) < f1 (Allocation.bundle A 1) <;>
    simp [h0, h1]

/-- Exact 2-agent `posProd` formula for integer-valued `Rat` valuations. -/
theorem posProd_two_int {m : Nat} {v : Fin 2 → Valuation Rat m} {f0 f1 : Bundle m → Int}
    (hv0 : ∀ S, v 0 S = (f0 S : Rat)) (hv1 : ∀ S, v 1 S = (f1 S : Rat))
    (A : Allocation 2 m) :
    posProd v A =
      (((if (0 : Int) < f0 (Allocation.bundle A 0)
         then f0 (Allocation.bundle A 0) else 1) *
        (if (0 : Int) < f1 (Allocation.bundle A 1)
         then f1 (Allocation.bundle A 1) else 1) : Int) : Rat) := by
  unfold posProd posAgents
  have hfr : List.finRange 2 = [0, 1] := rfl
  rw [hfr]
  have h0_iff : ((0 : Rat) < v 0 (Allocation.bundle A 0)) ↔
      (0 : Int) < f0 (Allocation.bundle A 0) := by
    rw [hv0]; exact Rat.intCast_lt_intCast
  have h1_iff : ((0 : Rat) < v 1 (Allocation.bundle A 1)) ↔
      (0 : Int) < f1 (Allocation.bundle A 1) := by
    rw [hv1]; exact Rat.intCast_lt_intCast
  have h0_dec : @decide ((0 : Rat) < v 0 (Allocation.bundle A 0)) (Classical.propDecidable _) =
      decide ((0 : Int) < f0 (Allocation.bundle A 0)) := by
    apply Bool.eq_iff_iff.mpr; simp [h0_iff]
  have h1_dec : @decide ((0 : Rat) < v 1 (Allocation.bundle A 1)) (Classical.propDecidable _) =
      decide ((0 : Int) < f1 (Allocation.bundle A 1)) := by
    apply Bool.eq_iff_iff.mpr; simp [h1_iff]
  simp only [List.filter_cons, List.filter_nil, h0_dec, h1_dec]
  by_cases h0 : (0 : Int) < f0 (Allocation.bundle A 0) <;>
    by_cases h1 : (0 : Int) < f1 (Allocation.bundle A 1)
  · simp [h0, h1, listProd, mul_one, hv0, hv1, Rat.intCast_mul]
  · simp [h0, h1, listProd, mul_one, hv0]
  · simp [h0, h1, listProd, mul_one, hv1]
  · simp [h0, h1, listProd]

end IntRatHelpers

/-! ### Theorem 5: Monotone Closure Breaks Submodularity (`m = 3`) -/

/-- Integer table `[0, 1, 2, 2, 2, 2, 4, 1]` on 3 goods. -/
def mcTableInt : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 4
  | 7 => 1
  | _ => 0

def vMC : Valuation Rat 3 := fun S => (mcTableInt (mask3 S) : Rat)

/-- Integer monotone closure `max_{T ⊆ S} f(T)` for a 3-good integer valuation. -/
def monotoneClosureInt3 (f : Bundle 3 → Int) (S : Bundle 3) : Int :=
  let subs : List (Bundle 3) := (List.finRange 8).map (fun k => Bundle.inter (ofMask3 k.val) S)
  subs.foldl (fun acc T => if acc ≤ f T then f T else acc) (f Bundle.empty)

/-- `Rat`-valued monotone closure `v̄(S) = max_{T ⊆ S} vMC(T)`. -/
def monotoneClosureMC (S : Bundle 3) : Rat :=
  (monotoneClosureInt3 (fun T => mcTableInt (mask3 T)) S : Rat)

/-- Verification that `monotoneClosureMC S` equals `max_{T ⊆ S} vMC(T)`. -/
theorem monotoneClosureMC_spec (S : Bundle 3) :
    (∀ T : Bundle 3, Bundle.Subset T S → vMC T ≤ monotoneClosureMC S) ∧
    (∃ T : Bundle 3, Bundle.Subset T S ∧ vMC T = monotoneClosureMC S) := by
  have h1 : ∀ s t : Fin 8, (t.val &&& s.val = t.val) →
      mcTableInt t.val ≤ monotoneClosureInt3 (fun X => mcTableInt (mask3 X)) (ofMask3 s.val) := by
    decide
  have h2 : ∀ s : Fin 8, ∃ t : Fin 8, (t.val &&& s.val = t.val) ∧
      mcTableInt t.val = monotoneClosureInt3 (fun X => mcTableInt (mask3 X)) (ofMask3 s.val) := by
    decide
  constructor
  · intro T hsub
    have hbit : (mask3 T) &&& (mask3 S) = mask3 T := by
      rw [← mask3_inter]
      congr 1
      funext g
      cases hTg : T g with
      | false => simp [Bundle.inter, hTg]
      | true => simp [Bundle.inter, hTg, hsub g hTg]
    unfold vMC monotoneClosureMC
    rw [← ofMask3_mask3 S, Rat.intCast_le_intCast]
    exact h1 ⟨mask3 S, mask3_lt S⟩ ⟨mask3 T, mask3_lt T⟩ hbit
  · obtain ⟨t, htbit, hteq⟩ := h2 ⟨mask3 S, mask3_lt S⟩
    refine ⟨ofMask3 t.val, ?_, ?_⟩
    · intro g hg
      have hmask : mask3 (Bundle.inter (ofMask3 t.val) S) = mask3 (ofMask3 t.val) := by
        rw [mask3_inter]
        have hm : mask3 (ofMask3 t.val) = t.val := (by decide : ∀ x : Fin 8, mask3 (ofMask3 x.val) = x.val) t
        rw [hm]
        exact htbit
      have heq : Bundle.inter (ofMask3 t.val) S = ofMask3 t.val := by
        rw [← ofMask3_mask3 (Bundle.inter (ofMask3 t.val) S), hmask, ofMask3_mask3]
      have hval := congrFun heq g
      simp only [Bundle.inter, hg, Bool.true_and] at hval
      exact hval
    · unfold vMC monotoneClosureMC
      have hm : mask3 (ofMask3 t.val) = t.val := (by decide : ∀ x : Fin 8, mask3 (ofMask3 x.val) = x.val) t
      rw [hm, ← ofMask3_mask3 S, hteq]

/-- **Theorem 5 (Monotone Closure Breaks Submodularity).**
    The 3-good valuation `vMC = [0, 1, 2, 2, 2, 2, 4, 1]` is satiating submodular with
    `vMC(M) = 1 > 0`, yet its monotone closure `v̄(S) = max_{T ⊆ S} vMC(T)` is NOT submodular. -/
theorem monotone_closure_breaks_submodularity :
    IsSatiatingSubmodular vMC ∧
    (0 : Rat) < vMC Bundle.full ∧
    ¬ IsSubmodular monotoneClosureMC := by
  have hsm : ∀ a b : Fin 8,
      mcTableInt (a.val ||| b.val) + mcTableInt (a.val &&& b.val) ≤ mcTableInt a.val + mcTableInt b.val := by
    decide
  have hnn : ∀ a : Fin 8, (0 : Int) ≤ mcTableInt a.val := by decide
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro S
    change ((0 : Int) : Rat) ≤ (mcTableInt (mask3 S) : Rat)
    rw [Rat.intCast_le_intCast]
    exact hnn ⟨mask3 S, mask3_lt S⟩
  · intro S T
    unfold vMC
    rw [mask3_union, mask3_inter, ← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast]
    exact hsm ⟨mask3 S, mask3_lt S⟩ ⟨mask3 T, mask3_lt T⟩
  · change ((0 : Int) : Rat) < (mcTableInt (mask3 Bundle.full) : Rat)
    rw [Rat.intCast_lt_intCast]
    decide
  · intro hsub
    let S : Bundle 3 := ofMask3 3
    let T : Bundle 3 := ofMask3 5
    have hviol := hsub S T
    unfold monotoneClosureMC at hviol
    rw [← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast] at hviol
    have hfalse : ¬ (monotoneClosureInt3 (fun X => mcTableInt (mask3 X)) (Bundle.union S T) +
        monotoneClosureInt3 (fun X => mcTableInt (mask3 X)) (Bundle.inter S T) ≤
        monotoneClosureInt3 (fun X => mcTableInt (mask3 X)) S +
        monotoneClosureInt3 (fun X => mcTableInt (mask3 X)) T) := by decide
    exact hfalse hviol

/-! ### Theorem 6: Dropping Non-Negativity Breaks `MNW => PROP1` and `MNW => MEF1` (`n = 2, m = 3`) -/

/-- Identical signed additive valuation `w = (2, 2, -3)` on 3 goods. -/
def signedTableInt : Nat → Int
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 4
  | 4 => -3
  | 5 => -1
  | 6 => -1
  | 7 => 1
  | _ => 0

def vSigned : Fin 2 → Valuation Rat 3 := fun _ S => (signedTableInt (mask3 S) : Rat)

/-- The two MNW allocations for `vSigned`: `({0,1}, {2})` and `({2}, {0,1})`. -/
def allocSigned0 : Allocation 2 3 := fun g => if g.val < 2 then 0 else 1
def allocSigned1 : Allocation 2 3 := fun g => if g.val < 2 then 1 else 0

/-- **Theorem 6 (Necessity of Non-Negativity for MNW).**
    With identical additive signed valuations `w = (2, 2, -3)` (`v(∅) = 0`, `v(M) = 1 > 0`,
    submodular, taking negative value `v({2}) = -3 < 0`), the exact set of MNW allocations is
    `{allocSigned0, allocSigned1}`, and every MNW allocation violates both `PROP1` and `MEF1`. -/
theorem signed_submodular_breaks_mnw_prop1_mef1 :
    (∀ i : Fin 2, vSigned i Bundle.empty = 0 ∧ (0 : Rat) < vSigned i Bundle.full ∧ IsSubmodular (vSigned i)) ∧
    (∃ S : Bundle 3, vSigned 0 S < 0) ∧
    (∀ A : Allocation 2 3, IsMNW vSigned A ↔ (A = allocSigned0 ∨ A = allocSigned1)) ∧
    (∀ A : Allocation 2 3, IsMNW vSigned A → ¬ IsPROP1 vSigned A ∧ ¬ IsMEF1 vSigned A) := by
  have hsm : ∀ a b : Fin 8,
      signedTableInt (a.val ||| b.val) + signedTableInt (a.val &&& b.val) ≤
        signedTableInt a.val + signedTableInt b.val := by decide
  have hv0 : ∀ S, vSigned 0 S = (signedTableInt (mask3 S) : Rat) := fun _ => rfl
  have hv1 : ∀ S, vSigned 1 S = (signedTableInt (mask3 S) : Rat) := fun _ => rfl
  have h0_mnw : IsMNW vSigned allocSigned0 := by
    intro B
    rw [posCount_two_int hv0 hv1 allocSigned0, posProd_two_int hv0 hv1 allocSigned0]
    have hB_eq : B = fun g : Fin 3 =>
        match g.val with
        | 0 => B 0
        | 1 => B 1
        | _ => B 2 := by funext g; apply fin3_elim g <;> rfl
    rw [hB_eq]
    generalize B 0 = b0; generalize B 1 = b1; generalize B 2 = b2
    apply fin2_elim b0 <;> apply fin2_elim b1 <;> apply fin2_elim b2
    all_goals
      rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast]
      decide
  have h1_mnw : IsMNW vSigned allocSigned1 := by
    intro B
    rw [posCount_two_int hv0 hv1 allocSigned1, posProd_two_int hv0 hv1 allocSigned1]
    have hB_eq : B = fun g : Fin 3 =>
        match g.val with
        | 0 => B 0
        | 1 => B 1
        | _ => B 2 := by funext g; apply fin3_elim g <;> rfl
    rw [hB_eq]
    generalize B 0 = b0; generalize B 1 = b1; generalize B 2 = b2
    apply fin2_elim b0 <;> apply fin2_elim b1 <;> apply fin2_elim b2
    all_goals
      rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast]
      decide
  have hmnw_iff : ∀ A : Allocation 2 3, IsMNW vSigned A ↔ (A = allocSigned0 ∨ A = allocSigned1) := by
    intro A
    constructor
    · intro hA
      have hcmp := hA allocSigned0
      rw [posCount_two_int hv0 hv1 allocSigned0, posProd_two_int hv0 hv1 allocSigned0] at hcmp
      have hA_eq : A = fun g : Fin 3 =>
          match g.val with
          | 0 => A 0
          | 1 => A 1
          | _ => A 2 := by funext g; apply fin3_elim g <;> rfl
      rw [hA_eq] at hcmp ⊢
      generalize A 0 = a0 at hcmp ⊢
      generalize A 1 = a1 at hcmp ⊢
      generalize A 2 = a2 at hcmp ⊢
      revert hcmp
      apply fin2_elim a0 <;> apply fin2_elim a1 <;> apply fin2_elim a2
      all_goals
        intro hcmp
        rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast] at hcmp
        first
        | (exfalso; revert hcmp; decide)
        | (left; funext g; apply fin3_elim g <;> rfl)
        | (right; funext g; apply fin3_elim g <;> rfl)
    · intro h
      cases h with
      | inl heq => subst heq; exact h0_mnw
      | inr heq => subst heq; exact h1_mnw
  refine ⟨?_, ⟨Bundle.singleton 2, ?_⟩, hmnw_iff, ?_⟩
  · intro i
    refine ⟨rfl, ?_, ?_⟩
    · change ((0 : Int) : Rat) < (signedTableInt (mask3 Bundle.full) : Rat)
      rw [Rat.intCast_lt_intCast]; decide
    · intro S T
      unfold vSigned
      rw [mask3_union, mask3_inter, ← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast]
      exact hsm ⟨mask3 S, mask3_lt S⟩ ⟨mask3 T, mask3_lt T⟩
  · change (signedTableInt (mask3 (Bundle.singleton 2)) : Rat) < ((0 : Int) : Rat)
    rw [Rat.intCast_lt_intCast]; decide
  · intro A hA
    cases (hmnw_iff A).mp hA with
    | inl heq =>
      subst heq
      constructor
      · intro hprop
        rw [isPROP1_iff_mul (by decide)] at hprop
        cases hprop 1 with
        | inl hle =>
          unfold vSigned at hle
          rw [natCast_rat_eq_intCast, ← Rat.intCast_mul, Rat.intCast_le_intCast] at hle
          revert hle; decide
        | inr h =>
          obtain ⟨g, _, hle⟩ := h
          revert hle
          apply fin3_elim g <;> (
            intro hle
            unfold vSigned at hle
            rw [natCast_rat_eq_intCast, ← Rat.intCast_mul, Rat.intCast_le_intCast] at hle
            revert hle; decide
          )
      · intro hmef
        obtain ⟨g, hmem, hle⟩ := hmef 1 0 ⟨0, by decide⟩
        revert hmem hle
        apply fin3_elim g <;> (
          intro hmem hle
          unfold marginal vSigned at hle
          rw [← intCast_sub_rat, Rat.intCast_le_intCast] at hle
          revert hmem hle; decide
        )
    | inr heq =>
      subst heq
      constructor
      · intro hprop
        rw [isPROP1_iff_mul (by decide)] at hprop
        cases hprop 0 with
        | inl hle =>
          unfold vSigned at hle
          rw [natCast_rat_eq_intCast, ← Rat.intCast_mul, Rat.intCast_le_intCast] at hle
          revert hle; decide
        | inr h =>
          obtain ⟨g, _, hle⟩ := h
          revert hle
          apply fin3_elim g <;> (
            intro hle
            unfold vSigned at hle
            rw [natCast_rat_eq_intCast, ← Rat.intCast_mul, Rat.intCast_le_intCast] at hle
            revert hle; decide
          )
      · intro hmef
        obtain ⟨g, hmem, hle⟩ := hmef 0 1 ⟨0, by decide⟩
        revert hmem hle
        apply fin3_elim g <;> (
          intro hmem hle
          unfold marginal vSigned at hle
          rw [← intCast_sub_rat, Rat.intCast_le_intCast] at hle
          revert hmem hle; decide
        )

/-! ### Unconstrained Signed Submodular Valuations Admit No PROP1 Allocation (`n = 2, m = 1`) -/

/-- Single chore valuation `v(∅) = 0`, `v({0}) = -1` (additive, hence submodular). -/
def negOneTableInt : Nat → Int
  | 0 => 0
  | 1 => -1
  | _ => 0

def vNegOne : Fin 2 → Valuation Rat 1 := fun _ S => (negOneTableInt (mask1 S) : Rat)

/-- **Unconstrained Signed Non-Existence of `PROP1` (`n = 2, m = 1`).**
    Without `v_i(M) > 0` (or chore-removal `PROP1`), unconstrained signed submodular valuations
    admit no `PROP1` allocation at all: for `v_1 = v_2` with `v({0}) = -1`, the agent receiving
    good `0` has value `-1 < -1/2` and no external good to add. -/
theorem unconstrained_signed_submodular_no_prop1 :
    (∀ i : Fin 2, vNegOne i Bundle.empty = 0 ∧ IsSubmodular (vNegOne i)) ∧
    (∀ A : Allocation 2 1, ¬ IsPROP1 vNegOne A) := by
  have hsm : ∀ a b : Fin 2,
      negOneTableInt (a.val ||| b.val) + negOneTableInt (a.val &&& b.val) ≤
        negOneTableInt a.val + negOneTableInt b.val := by decide
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨rfl, ?_⟩
    intro S T
    unfold vNegOne
    rw [mask1_union, mask1_inter, ← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast]
    exact hsm ⟨mask1 S, mask1_lt S⟩ ⟨mask1 T, mask1_lt T⟩
  · intro A hprop
    rw [isPROP1_iff_mul (by decide)] at hprop
    have hA_eq : A = fun _ : Fin 1 => A 0 := by funext g; apply fin1_elim g; rfl
    rw [hA_eq] at hprop
    generalize A 0 = a0 at hprop
    revert hprop
    apply fin2_elim a0
    · intro hprop
      cases hprop 0 with
      | inl hle =>
        unfold vNegOne at hle
        rw [natCast_rat_eq_intCast, ← Rat.intCast_mul, Rat.intCast_le_intCast] at hle
        revert hle; decide
      | inr h =>
        obtain ⟨g, hnot, _⟩ := h
        revert hnot
        apply fin1_elim g
        decide
    · intro hprop
      cases hprop 1 with
      | inl hle =>
        unfold vNegOne at hle
        rw [natCast_rat_eq_intCast, ← Rat.intCast_mul, Rat.intCast_le_intCast] at hle
        revert hle; decide
      | inr h =>
        obtain ⟨g, hnot, _⟩ := h
        revert hnot
        apply fin1_elim g
        decide

/-! ### Theorem 7: MNW on Satiating Submodular Goods Violates EF1 (`n = 2, m = 4`) -/

/-- Agent 0's strictly non-monotone satiating submodular valuation on 4 goods:
    `v_0(S) = 2|S|` if `0 ∉ S`, and `[3, 3, 2, 1][|S \ {0}|]` if `0 ∈ S`. -/
def ef1Table0Int : Nat → Int
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 3
  | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 2
  | 8 => 2 | 9 => 3 | 10 => 4 | 11 => 2
  | 12 => 4 | 13 => 2 | 14 => 6 | 15 => 1
  | _ => 0

/-- Agent 1's additive valuation `(1, 2, 2, 2)` on 4 goods. -/
def ef1Table1Int : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5
  | 8 => 2 | 9 => 3 | 10 => 4 | 11 => 5
  | 12 => 4 | 13 => 5 | 14 => 6 | 15 => 7
  | _ => 0

def vEF1Sep : Fin 2 → Valuation Rat 4 := fun i S =>
  if i = 0 then (ef1Table0Int (mask4 S) : Rat) else (ef1Table1Int (mask4 S) : Rat)

/-- The unique MNW allocation for `vEF1Sep`: `A_0 = {0}`, `A_1 = {1, 2, 3}`. -/
def allocEF1Unique : Allocation 2 4 := fun g => if g.val = 0 then 0 else 1

/-- **Theorem 7 (Separation between `MEF1` and `EF1` under MNW for Satiating Submodular Goods).**
    The 2-agent, 4-good strictly non-monotone satiating submodular instance `vEF1Sep`
    (`0 < v_0(M) = 1 < 3 = v_0({0})`) has `allocEF1Unique = ({0}, {1,2,3})` as its **unique**
    MNW allocation (`IsMNW vEF1Sep A ↔ A = allocEF1Unique`), which satisfies `PO`, `MEF1`, and
    `PROP1` while violating `EF1`. -/
theorem mnw_satiating_breaks_ef1 :
    (∀ i : Fin 2, IsSatiatingSubmodular (vEF1Sep i)) ∧
    (0 : Rat) < vEF1Sep 0 Bundle.full ∧
    vEF1Sep 0 Bundle.full < vEF1Sep 0 (Bundle.singleton 0) ∧
    (∀ A : Allocation 2 4, IsMNW vEF1Sep A ↔ A = allocEF1Unique) ∧
    (IsPO vEF1Sep allocEF1Unique ∧ IsMEF1 vEF1Sep allocEF1Unique ∧
      IsPROP1 vEF1Sep allocEF1Unique ∧ ¬ IsEF1 vEF1Sep allocEF1Unique) := by
  have hsm0 : ∀ a b : Fin 16,
      ef1Table0Int (a.val ||| b.val) + ef1Table0Int (a.val &&& b.val) ≤
        ef1Table0Int a.val + ef1Table0Int b.val := by decide
  have hsm1 : ∀ a b : Fin 16,
      ef1Table1Int (a.val ||| b.val) + ef1Table1Int (a.val &&& b.val) ≤
        ef1Table1Int a.val + ef1Table1Int b.val := by decide
  have hnn0 : ∀ a : Fin 16, (0 : Int) ≤ ef1Table0Int a.val := by decide
  have hnn1 : ∀ a : Fin 16, (0 : Int) ≤ ef1Table1Int a.val := by decide
  have hv0 : ∀ S, vEF1Sep 0 S = (ef1Table0Int (mask4 S) : Rat) := fun _ => rfl
  have hv1 : ∀ S, vEF1Sep 1 S = (ef1Table1Int (mask4 S) : Rat) := fun _ => rfl
  have hsat : ∀ i : Fin 2, IsSatiatingSubmodular (vEF1Sep i) := by
    intro i
    apply fin2_elim i
    · refine ⟨rfl, ?_, ?_⟩
      · intro S
        rw [hv0]
        change ((0 : Int) : Rat) ≤ (ef1Table0Int (mask4 S) : Rat)
        rw [Rat.intCast_le_intCast]
        exact hnn0 ⟨mask4 S, mask4_lt S⟩
      · intro S T
        simp only [hv0]
        rw [mask4_union, mask4_inter, ← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast]
        exact hsm0 ⟨mask4 S, mask4_lt S⟩ ⟨mask4 T, mask4_lt T⟩
    · refine ⟨rfl, ?_, ?_⟩
      · intro S
        rw [hv1]
        change ((0 : Int) : Rat) ≤ (ef1Table1Int (mask4 S) : Rat)
        rw [Rat.intCast_le_intCast]
        exact hnn1 ⟨mask4 S, mask4_lt S⟩
      · intro S T
        simp only [hv1]
        rw [mask4_union, mask4_inter, ← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast]
        exact hsm1 ⟨mask4 S, mask4_lt S⟩ ⟨mask4 T, mask4_lt T⟩
  have hunique_mnw : IsMNW vEF1Sep allocEF1Unique := by
    intro B
    rw [posCount_two_int hv0 hv1 allocEF1Unique, posProd_two_int hv0 hv1 allocEF1Unique]
    have hB_eq : B = fun g : Fin 4 =>
        match g.val with
        | 0 => B 0
        | 1 => B 1
        | 2 => B 2
        | _ => B 3 := by funext g; apply fin4_elim g <;> rfl
    rw [hB_eq]
    generalize B 0 = b0; generalize B 1 = b1; generalize B 2 = b2; generalize B 3 = b3
    apply fin2_elim b0 <;> apply fin2_elim b1 <;> apply fin2_elim b2 <;> apply fin2_elim b3
    all_goals
      rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast]
      decide
  have hmnw_iff : ∀ A : Allocation 2 4, IsMNW vEF1Sep A ↔ A = allocEF1Unique := by
    intro A
    constructor
    · intro hA
      have hcmp := hA allocEF1Unique
      rw [posCount_two_int hv0 hv1 allocEF1Unique, posProd_two_int hv0 hv1 allocEF1Unique] at hcmp
      have hA_eq : A = fun g : Fin 4 =>
          match g.val with
          | 0 => A 0
          | 1 => A 1
          | 2 => A 2
          | _ => A 3 := by funext g; apply fin4_elim g <;> rfl
      rw [hA_eq] at hcmp ⊢
      generalize A 0 = a0 at hcmp ⊢
      generalize A 1 = a1 at hcmp ⊢
      generalize A 2 = a2 at hcmp ⊢
      generalize A 3 = a3 at hcmp ⊢
      revert hcmp
      apply fin2_elim a0 <;> apply fin2_elim a1 <;> apply fin2_elim a2 <;> apply fin2_elim a3
      all_goals
        intro hcmp
        rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast] at hcmp
        first
        | (exfalso; revert hcmp; decide)
        | (funext g; apply fin4_elim g <;> rfl)
    · intro heq; subst heq; exact hunique_mnw
  refine ⟨hsat, ?_, ?_, hmnw_iff, ?_⟩
  · change ((0 : Int) : Rat) < (ef1Table0Int (mask4 Bundle.full) : Rat)
    rw [Rat.intCast_lt_intCast]; decide
  · rw [hv0, hv0, Rat.intCast_lt_intCast]; decide
  · refine ⟨mnw_is_po (fun k => (hsat k).nonneg) hunique_mnw,
            mnw_is_mef1 hsat hunique_mnw,
            mnw_is_prop1 (by decide) hsat hunique_mnw, ?_⟩
    intro hef1
    cases hef1 0 1 with
    | inl hle =>
      simp only [hv0, Rat.intCast_le_intCast] at hle
      revert hle; decide
    | inr h =>
      obtain ⟨g, hmem, hle⟩ := h
      revert hmem hle
      apply fin4_elim g <;> (
        intro hmem hle
        simp only [hv0, Rat.intCast_le_intCast] at hle
        revert hmem hle; decide
      )

/-! ### Theorem 8: TEAC 2019 Algorithm 1 Fails Pareto Optimality for Satiating Submodular Goods (`n = 2, m = 2`) -/

/-- Agent 0's satiating submodular valuation on 2 goods: `v_0(∅)=0, v_0({0})=2, v_0({1})=0, v_0({0,1})=1`. -/
def teacAlg1Table0Int : Nat → Int
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | 3 => 1
  | _ => 0

/-- Agent 1's identically zero valuation on 2 goods. -/
def teacAlg1Table1Int : Nat → Int := fun _ => 0

def vTEACAlg1 : Fin 2 → Valuation Rat 2 := fun i S =>
  if i = 0 then (teacAlg1Table0Int (mask2 S) : Rat) else (teacAlg1Table1Int (mask2 S) : Rat)

/-- Allocation produced by Caragiannis et al. (TEAC 2019, Algorithm 1): all goods go to the
    maximum positive-utility subset `S = {0}`, leaving agent 1 with `∅`. -/
def allocTEACAlg1 : Allocation 2 2 := fun _ => 0

/-- Complete-allocation MNW allocation: agent 0 receives `{0}` (value 2), agent 1 receives `{1}` (value 0). -/
def allocCompleteMNW : Allocation 2 2 := fun g => if g.val = 0 then 0 else 1

/-- Cardinality of a subset of agents `S : Fin n → Bool`. -/
def agentSetCard {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

/-- Stage-1 feasibility in Caragiannis et al. (TEAC 2019, Algorithm 1, p. 12:8): there exists a
    complete allocation providing strictly positive utility simultaneously to every agent in `S`. -/
def IsFeasiblePosSet {K : Type u} [LinearOrderedField K] {n m : Nat}
    (v : Fin n → Valuation K m) (S : Fin n → Bool) : Prop :=
  ∃ B : Allocation n m, ∀ i : Fin n, S i = true → (0 : K) < v i (Allocation.bundle B i)

/-- Literal two-stage Caragiannis et al. (TEAC 2019, Algorithm 1, p. 12:8) MNW solution:
    - Stage 1: choose a maximum-cardinality feasible positive-agent subset `S ⊆ [n]`
      (with arbitrary tie-breaking among maximum-size feasible subsets);
    - Stage 2: partition all of `M` among agents in `S` (setting `A_i = ∅` for all `i ∉ S`)
      to maximize `∏_{i ∈ S} v_i(A_i)`. -/
def IsTEACAlg1MNW {K : Type u} [LinearOrderedField K] {n m : Nat}
    (v : Fin n → Valuation K m) (A : Allocation n m) : Prop :=
  ∃ S : Fin n → Bool,
    IsFeasiblePosSet v S ∧
    (∀ T : Fin n → Bool, IsFeasiblePosSet v T → agentSetCard T ≤ agentSetCard S) ∧
    (∀ i : Fin n, S i = false → Allocation.bundle A i = Bundle.empty) ∧
    (∀ B : Allocation n m,
      (∀ i : Fin n, S i = false → Allocation.bundle B i = Bundle.empty) →
      listProd ((List.finRange n).filter S) (fun i => v i (Allocation.bundle B i)) ≤
        listProd ((List.finRange n).filter S) (fun i => v i (Allocation.bundle A i)))

/-- **Theorem 8 (Divergence of Literal Two-Stage TEAC 2019 Algorithm 1 vs. Complete-Allocation MNW).**
    On `n = 2, m = 2` with satiating submodular valuations `v_0 = [0, 2, 0, 1]` and `v_1 ≡ 0`:
    - `allocTEACAlg1 = ({0,1}, ∅)` is the unique allocation returned by literal two-stage TEAC 2019
      Algorithm 1, yet it is **NOT Pareto-optimal** (strictly dominated by `allocCompleteMNW = ({0}, {1})`).
    - `allocCompleteMNW = ({0}, {1})` is the unique complete-allocation MNW allocation,
      and is simultaneously `PO`, `MEF1`, and `PROP1`. -/
theorem teac_algorithm1_fails_po_satiating :
    (∀ i : Fin 2, IsSatiatingSubmodular (vTEACAlg1 i)) ∧
    (∀ A : Allocation 2 2, IsTEACAlg1MNW vTEACAlg1 A ↔ A = allocTEACAlg1) ∧
    ParetoDominates vTEACAlg1 allocCompleteMNW allocTEACAlg1 ∧
    ¬ IsPO vTEACAlg1 allocTEACAlg1 ∧
    (∀ A : Allocation 2 2, IsMNW vTEACAlg1 A ↔ A = allocCompleteMNW) ∧
    (IsPO vTEACAlg1 allocCompleteMNW ∧ IsMEF1 vTEACAlg1 allocCompleteMNW ∧
      IsPROP1 vTEACAlg1 allocCompleteMNW) := by
  have hsm0 : ∀ a b : Fin 4,
      teacAlg1Table0Int (a.val ||| b.val) + teacAlg1Table0Int (a.val &&& b.val) ≤
        teacAlg1Table0Int a.val + teacAlg1Table0Int b.val := by decide
  have hnn0 : ∀ a : Fin 4, (0 : Int) ≤ teacAlg1Table0Int a.val := by decide
  have hv0 : ∀ S, vTEACAlg1 0 S = (teacAlg1Table0Int (mask2 S) : Rat) := fun _ => rfl
  have hv1 : ∀ S, vTEACAlg1 1 S = (teacAlg1Table1Int (mask2 S) : Rat) := fun _ => rfl
  have hsat : ∀ i : Fin 2, IsSatiatingSubmodular (vTEACAlg1 i) := by
    intro i
    apply fin2_elim i
    · refine ⟨rfl, ?_, ?_⟩
      · intro S
        rw [hv0]
        change ((0 : Int) : Rat) ≤ (teacAlg1Table0Int (mask2 S) : Rat)
        rw [Rat.intCast_le_intCast]
        exact hnn0 ⟨mask2 S, mask2_lt S⟩
      · intro S T
        simp only [hv0]
        rw [mask2_union, mask2_inter, ← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast]
        exact hsm0 ⟨mask2 S, mask2_lt S⟩ ⟨mask2 T, mask2_lt T⟩
    · refine ⟨rfl, ?_, ?_⟩
      · intro S; rw [hv1]; exact Rat.le_refl
      · intro S T
        simp only [hv1, teacAlg1Table1Int]
        exact Rat.le_refl
  have hdom : ParetoDominates vTEACAlg1 allocCompleteMNW allocTEACAlg1 := by
    constructor
    · intro i
      apply fin2_elim i
      · simp only [hv0, Rat.intCast_le_intCast]; decide
      · simp only [hv1, Rat.intCast_le_intCast]; decide
    · refine ⟨0, ?_⟩
      simp only [hv0, Rat.intCast_lt_intCast]; decide
  have hteac_iff : ∀ A : Allocation 2 2, IsTEACAlg1MNW vTEACAlg1 A ↔ A = allocTEACAlg1 := by
    let S0 : Fin 2 → Bool := fun i => decide (i = 0)
    have hS0_feas : IsFeasiblePosSet vTEACAlg1 S0 := by
      refine ⟨allocTEACAlg1, ?_⟩
      intro i hi
      revert hi
      apply fin2_elim i
      · intro _
        rw [hv0]
        change ((0 : Int) : Rat) < (teacAlg1Table0Int (mask2 (Allocation.bundle allocTEACAlg1 0)) : Rat)
        rw [Rat.intCast_lt_intCast]; decide
      · intro hi; exfalso; revert hi; decide
    have hS0_card : agentSetCard S0 = 1 := by decide
    have hfeas_no1 : ∀ T : Fin 2 → Bool, IsFeasiblePosSet vTEACAlg1 T → T 1 = false := by
      intro T ⟨B, hB⟩
      cases hT1 : T 1 with
      | false => rfl
      | true =>
        have hpos := hB 1 hT1
        rw [hv1] at hpos
        change ((0 : Int) : Rat) < ((0 : Int) : Rat) at hpos
        rw [Rat.intCast_lt_intCast] at hpos
        exfalso; revert hpos; decide
    have hS0_max : ∀ T : Fin 2 → Bool, IsFeasiblePosSet vTEACAlg1 T → agentSetCard T ≤ agentSetCard S0 := by
      intro T hT
      have hT1 := hfeas_no1 T hT
      rw [hS0_card]
      unfold agentSetCard
      have hfr : List.finRange 2 = [0, 1] := rfl
      rw [hfr, List.filter_cons, List.filter_cons, List.filter_nil, hT1]
      cases T 0 <;> decide
    have hB1_empty_only : ∀ B : Allocation 2 2,
        Allocation.bundle B 1 = Bundle.empty → B = allocTEACAlg1 := by
      intro B hB1
      funext g
      have hgb : Allocation.bundle B 1 g = false := congrFun hB1 g
      simp only [Allocation.bundle, decide_eq_false_iff_not] at hgb
      cases hBg : B g with
      | mk val hlt =>
        match val, hlt with
        | 0, _ => rfl
        | 1, _ => exact False.elim (hgb hBg)
    intro A
    constructor
    · intro ⟨S, hS_feas, hS_max, hA_empty, _⟩
      have hS1 : S 1 = false := hfeas_no1 S hS_feas
      exact hB1_empty_only A (hA_empty 1 hS1)
    · intro heq
      subst heq
      refine ⟨S0, hS0_feas, hS0_max, ?_, ?_⟩
      · intro i hi
        revert hi
        apply fin2_elim i
        · intro hi; exfalso; revert hi; decide
        · intro _; funext g; apply fin2_elim g <;> rfl
      · intro B hB_empty
        have hBeq : B = allocTEACAlg1 := hB1_empty_only B (hB_empty 1 rfl)
        rw [hBeq]
        exact Rat.le_refl
  have hcmnw : IsMNW vTEACAlg1 allocCompleteMNW := by
    intro B
    rw [posCount_two_int hv0 hv1 allocCompleteMNW, posProd_two_int hv0 hv1 allocCompleteMNW]
    have hB_eq : B = fun g : Fin 2 => if g.val = 0 then B 0 else B 1 := by
      funext g; apply fin2_elim g <;> rfl
    rw [hB_eq]
    generalize B 0 = b0; generalize B 1 = b1
    apply fin2_elim b0 <;> apply fin2_elim b1
    all_goals
      rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast]
      decide
  have hcmnw_iff : ∀ A : Allocation 2 2, IsMNW vTEACAlg1 A ↔ A = allocCompleteMNW := by
    intro A
    constructor
    · intro hA
      have hcmp := hA allocCompleteMNW
      rw [posCount_two_int hv0 hv1 allocCompleteMNW, posProd_two_int hv0 hv1 allocCompleteMNW] at hcmp
      have hA_eq : A = fun g : Fin 2 => if g.val = 0 then A 0 else A 1 := by
        funext g; apply fin2_elim g <;> rfl
      rw [hA_eq] at hcmp ⊢
      generalize A 0 = a0 at hcmp ⊢
      generalize A 1 = a1 at hcmp ⊢
      revert hcmp
      apply fin2_elim a0 <;> apply fin2_elim a1
      all_goals
        intro hcmp
        rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast] at hcmp
        first
        | (exfalso; revert hcmp; decide)
        | (funext g; apply fin2_elim g <;> rfl)
    · intro heq; subst heq; exact hcmnw
  refine ⟨hsat, hteac_iff, hdom, fun hpo => hpo allocCompleteMNW hdom, hcmnw_iff,
          mnw_is_po (fun k => (hsat k).nonneg) hcmnw,
          mnw_is_mef1 hsat hcmnw,
          mnw_is_prop1 (by decide) hsat hcmnw⟩

/-! ### Theorem 9: Exact Proof Gap in TEAC 2019 Proof of Theorem 3.5 (`n = 2, m = 3`) -/

/-- Agent 0's satiating submodular valuation on 3 goods: `[0, 2, 3, 5, 0, 0, 1, 1]`. -/
def ratioTable0Int : Nat → Int
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5
  | 4 => 0 | 5 => 0 | 6 => 1 | 7 => 1
  | _ => 0

/-- Agent 1's satiating submodular valuation on 3 goods: `[0, 0, 4, 4, 0, 0, 2, 2]`. -/
def ratioTable1Int : Nat → Int
  | 0 => 0 | 1 => 0 | 2 => 4 | 3 => 4
  | 4 => 0 | 5 => 0 | 6 => 2 | 7 => 2
  | _ => 0

def vRatioGap : Fin 2 → Valuation Rat 3 := fun i S =>
  if i = 0 then (ratioTable0Int (mask3 S) : Rat) else (ratioTable1Int (mask3 S) : Rat)

/-- The unique MNW allocation for `vRatioGap`: `A_0 = {0}` (val 2), `A_1 = {1, 2}` (val 2). -/
def allocRatioUnique : Allocation 2 3 := fun g => if g.val = 0 then 0 else 1

/-- **Theorem 9 (Failure of the TEAC 2019 Theorem 3.5 Ratio Inequality on Satiating Goods).**
    On `n = 2, m = 3` with satiating submodular valuations `vRatioGap`:
    - `allocRatioUnique = ({0}, {1, 2})` is the unique MNW allocation, with strictly positive
      Nash welfare (`posCount = 2`, `posProd = 4`).
    - Setting `δ_0(g) := v_0(A_0 ∪ {g}) - v_0(A_0)` and `δ_1(g) := v_1(A_1) - v_1(A_1 \ {g})`,
      we have `∑_{g ∈ A_1} δ_0(g) = 1 > 0`, yet for **every** `g* ∈ A_1` with `δ_0(g*) > 0`
      (uniquely `g* = 1`, where `δ_0(1) = 3` and `δ_1(1) = 2`), the TEAC 2019 (p. 12:26) ratio
      inequality fails strictly:
      `(∑_{g ∈ A_1} δ_1(g)) / (∑_{g ∈ A_1} δ_0(g)) < δ_1(g*) / δ_0(g*)` (`0 / 1 < 2 / 3`). -/
theorem teac_ratio_step_fails_satiating :
    (∀ i : Fin 2, IsSatiatingSubmodular (vRatioGap i)) ∧
    (∀ A : Allocation 2 3, IsMNW vRatioGap A ↔ A = allocRatioUnique) ∧
    (∀ B : Allocation 2 3, posCount vRatioGap B = 2 ↔ B = allocRatioUnique) ∧
    (let A0 := Allocation.bundle allocRatioUnique 0
     let A1 := Allocation.bundle allocRatioUnique 1
     let δ0 : Fin 3 → Rat := fun g => marginalSingle (vRatioGap 0) g A0
     let δ1 : Fin 3 → Rat := fun g => vRatioGap 1 A1 - vRatioGap 1 (Bundle.erase g A1)
     (0 : Rat) < listSum (Bundle.elems A1) δ0 ∧
     (∃ g : Fin 3, A1 g = true ∧ (0 : Rat) < δ0 g) ∧
     (∀ g : Fin 3, A1 g = true → (0 : Rat) < δ0 g →
       listSum (Bundle.elems A1) δ1 / listSum (Bundle.elems A1) δ0 < δ1 g / δ0 g)) := by
  have hsm0 : ∀ a b : Fin 8,
      ratioTable0Int (a.val ||| b.val) + ratioTable0Int (a.val &&& b.val) ≤
        ratioTable0Int a.val + ratioTable0Int b.val := by decide
  have hsm1 : ∀ a b : Fin 8,
      ratioTable1Int (a.val ||| b.val) + ratioTable1Int (a.val &&& b.val) ≤
        ratioTable1Int a.val + ratioTable1Int b.val := by decide
  have hnn0 : ∀ a : Fin 8, (0 : Int) ≤ ratioTable0Int a.val := by decide
  have hnn1 : ∀ a : Fin 8, (0 : Int) ≤ ratioTable1Int a.val := by decide
  have hv0 : ∀ S, vRatioGap 0 S = (ratioTable0Int (mask3 S) : Rat) := fun _ => rfl
  have hv1 : ∀ S, vRatioGap 1 S = (ratioTable1Int (mask3 S) : Rat) := fun _ => rfl
  have hsat : ∀ i : Fin 2, IsSatiatingSubmodular (vRatioGap i) := by
    intro i
    apply fin2_elim i
    · refine ⟨rfl, ?_, ?_⟩
      · intro S
        rw [hv0]
        change ((0 : Int) : Rat) ≤ (ratioTable0Int (mask3 S) : Rat)
        rw [Rat.intCast_le_intCast]
        exact hnn0 ⟨mask3 S, mask3_lt S⟩
      · intro S T
        simp only [hv0]
        rw [mask3_union, mask3_inter, ← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast]
        exact hsm0 ⟨mask3 S, mask3_lt S⟩ ⟨mask3 T, mask3_lt T⟩
    · refine ⟨rfl, ?_, ?_⟩
      · intro S
        rw [hv1]
        change ((0 : Int) : Rat) ≤ (ratioTable1Int (mask3 S) : Rat)
        rw [Rat.intCast_le_intCast]
        exact hnn1 ⟨mask3 S, mask3_lt S⟩
      · intro S T
        simp only [hv1]
        rw [mask3_union, mask3_inter, ← Rat.intCast_add, ← Rat.intCast_add, Rat.intCast_le_intCast]
        exact hsm1 ⟨mask3 S, mask3_lt S⟩ ⟨mask3 T, mask3_lt T⟩
  have hmnw0 : IsMNW vRatioGap allocRatioUnique := by
    intro B
    rw [posCount_two_int hv0 hv1 allocRatioUnique, posProd_two_int hv0 hv1 allocRatioUnique]
    have hB_eq : B = fun g : Fin 3 =>
        match g.val with
        | 0 => B 0
        | 1 => B 1
        | _ => B 2 := by funext g; apply fin3_elim g <;> rfl
    rw [hB_eq]
    generalize B 0 = b0; generalize B 1 = b1; generalize B 2 = b2
    apply fin2_elim b0 <;> apply fin2_elim b1 <;> apply fin2_elim b2
    all_goals
      rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast]
      decide
  have hmnw_iff : ∀ A : Allocation 2 3, IsMNW vRatioGap A ↔ A = allocRatioUnique := by
    intro A
    constructor
    · intro hA
      have hcmp := hA allocRatioUnique
      rw [posCount_two_int hv0 hv1 allocRatioUnique, posProd_two_int hv0 hv1 allocRatioUnique] at hcmp
      have hA_eq : A = fun g : Fin 3 =>
          match g.val with
          | 0 => A 0
          | 1 => A 1
          | _ => A 2 := by funext g; apply fin3_elim g <;> rfl
      rw [hA_eq] at hcmp ⊢
      generalize A 0 = a0 at hcmp ⊢
      generalize A 1 = a1 at hcmp ⊢
      generalize A 2 = a2 at hcmp ⊢
      revert hcmp
      apply fin2_elim a0 <;> apply fin2_elim a1 <;> apply fin2_elim a2
      all_goals
        intro hcmp
        rw [posCount_two_int hv0 hv1, posProd_two_int hv0 hv1, Rat.intCast_le_intCast] at hcmp
        first
        | (exfalso; revert hcmp; decide)
        | (funext g; apply fin3_elim g <;> rfl)
    · intro heq; subst heq; exact hmnw0
  refine ⟨hsat, hmnw_iff, ?_, ?_⟩
  · intro B
    constructor
    · intro hcnt
      have hB_eq : B = fun g : Fin 3 =>
          match g.val with
          | 0 => B 0
          | 1 => B 1
          | _ => B 2 := by funext g; apply fin3_elim g <;> rfl
      rw [hB_eq] at hcnt ⊢
      generalize B 0 = b0 at hcnt ⊢
      generalize B 1 = b1 at hcnt ⊢
      generalize B 2 = b2 at hcnt ⊢
      revert hcnt
      apply fin2_elim b0 <;> apply fin2_elim b1 <;> apply fin2_elim b2
      all_goals
        intro hcnt
        rw [posCount_two_int hv0 hv1] at hcnt
        first
        | (exfalso; revert hcnt; decide)
        | (funext g; apply fin3_elim g <;> rfl)
    · intro heq; subst heq; rw [posCount_two_int hv0 hv1 allocRatioUnique]; decide
  · dsimp only
    have helems : Bundle.elems (Allocation.bundle allocRatioUnique 1) = [1, 2] := by decide
    have hδ0_1 : marginalSingle (vRatioGap 0) 1 (Allocation.bundle allocRatioUnique 0) = ((3 : Int) : Rat) := by
      unfold marginalSingle; simp only [hv0, ← intCast_sub_rat]; congr 1
    have hδ0_2 : marginalSingle (vRatioGap 0) 2 (Allocation.bundle allocRatioUnique 0) = ((-2 : Int) : Rat) := by
      unfold marginalSingle; simp only [hv0, ← intCast_sub_rat]; congr 1
    have hδ1_1 : vRatioGap 1 (Allocation.bundle allocRatioUnique 1) -
        vRatioGap 1 (Bundle.erase 1 (Allocation.bundle allocRatioUnique 1)) = ((2 : Int) : Rat) := by
      simp only [hv1, ← intCast_sub_rat]; congr 1
    have hδ1_2 : vRatioGap 1 (Allocation.bundle allocRatioUnique 1) -
        vRatioGap 1 (Bundle.erase 2 (Allocation.bundle allocRatioUnique 1)) = ((-2 : Int) : Rat) := by
      simp only [hv1, ← intCast_sub_rat]; congr 1
    have hsum0 : listSum (Bundle.elems (Allocation.bundle allocRatioUnique 1))
        (fun g => marginalSingle (vRatioGap 0) g (Allocation.bundle allocRatioUnique 0)) = ((1 : Int) : Rat) := by
      rw [helems, listSum_cons, listSum_cons, listSum_nil, add_zero, hδ0_1, hδ0_2, ← Rat.intCast_add]
      congr 1
    have hsum1 : listSum (Bundle.elems (Allocation.bundle allocRatioUnique 1))
        (fun g => vRatioGap 1 (Allocation.bundle allocRatioUnique 1) -
          vRatioGap 1 (Bundle.erase g (Allocation.bundle allocRatioUnique 1))) = ((0 : Int) : Rat) := by
      rw [helems, listSum_cons, listSum_cons, listSum_nil, add_zero, hδ1_1, hδ1_2, ← Rat.intCast_add]
      congr 1
    refine ⟨?_, ⟨1, by decide, ?_⟩, ?_⟩
    · rw [hsum0]
      change ((0 : Int) : Rat) < ((1 : Int) : Rat)
      rw [Rat.intCast_lt_intCast]; decide
    · rw [hδ0_1]
      change ((0 : Int) : Rat) < ((3 : Int) : Rat)
      rw [Rat.intCast_lt_intCast]; decide
    · intro g hmem hpos
      revert hmem hpos
      apply fin3_elim g
      · intro hmem _; exfalso; revert hmem; decide
      · intro _ _
        rw [hsum0, hsum1, hδ0_1, hδ1_1]
        have hpos1 : (0 : Rat) < ((1 : Int) : Rat) := by
          change ((0 : Int) : Rat) < ((1 : Int) : Rat); rw [Rat.intCast_lt_intCast]; decide
        have hpos3 : (0 : Rat) < ((3 : Int) : Rat) := by
          change ((0 : Int) : Rat) < ((3 : Int) : Rat); rw [Rat.intCast_lt_intCast]; decide
        rw [div_lt_iff_lt_mul hpos1]
        have h23_pos : (0 : Rat) < ((2 : Int) : Rat) / ((3 : Int) : Rat) := by
          apply lt_of_mul_lt_mul_right _ hpos3
          rw [zero_mul, LinearOrderedField.div_eq_mul_inv, LinearOrderedField.mul_assoc,
              inv_mul_cancel (ne_of_gt hpos3), mul_one]
          change ((0 : Int) : Rat) < ((2 : Int) : Rat); rw [Rat.intCast_lt_intCast]; decide
        rw [intCast_one_rat, mul_one]
        exact h23_pos
      · intro _ hpos
        rw [hδ0_2] at hpos
        exfalso
        change ((0 : Int) : Rat) < ((-2 : Int) : Rat) at hpos
        rw [Rat.intCast_lt_intCast] at hpos
        revert hpos; decide

end SatiatingFairness
