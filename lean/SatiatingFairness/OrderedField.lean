universe u v w

namespace SatiatingFairness

/-- A linearly ordered field, axiomatized directly over Lean 4 `Init` with zero external
    dependencies. Theorems polymorphic in `[LinearOrderedField K]` apply to every linearly
    ordered field (such as `Q` or `R`); non-vacuity is certified below by an explicit
    instance for `Rat`. -/
class LinearOrderedField (K : Type u) extends
    Zero K, One K, Add K, Neg K, Sub K, Mul K, Inv K, Div K, LE K, LT K where
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : K) ≠ 1
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1
  div_eq_mul_inv : ∀ a b : K, a / b = a * b⁻¹
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : K}, a ≤ b → ∀ c : K, c + a ≤ c + b
  mul_nonneg : ∀ {a b : K}, (0 : K) ≤ a → (0 : K) ≤ b → (0 : K) ≤ a * b

namespace LOF

variable {K : Type u} [LinearOrderedField K]

theorem add_zero (a : K) : a + 0 = a := by
  rw [LinearOrderedField.add_comm, LinearOrderedField.zero_add]

theorem neg_add_cancel (a : K) : (-a) + a = 0 := by
  rw [LinearOrderedField.add_comm, LinearOrderedField.add_neg_cancel]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc,
      neg_add_cancel, LinearOrderedField.zero_add, LinearOrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b c] at h
  exact add_left_cancel h

theorem neg_zero : -(0 : K) = 0 := by
  apply add_left_cancel (a := (0 : K))
  rw [LinearOrderedField.add_neg_cancel, add_zero]

theorem neg_neg (a : K) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [LinearOrderedField.add_neg_cancel, neg_add_cancel]

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply add_left_cancel (a := a + b)
  rw [LinearOrderedField.add_neg_cancel]
  symm
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := LinearOrderedField.add_assoc _ _ _
    _ = a + ((b + (-a)) + (-b)) := by rw [← LinearOrderedField.add_assoc b (-a) (-b)]
    _ = a + (((-a) + b) + (-b)) := by rw [LinearOrderedField.add_comm b (-a)]
    _ = a + ((-a) + (b + (-b))) := by rw [LinearOrderedField.add_assoc (-a) b (-b)]
    _ = a + ((-a) + 0) := by rw [LinearOrderedField.add_neg_cancel]
    _ = a + (-a) := by rw [add_zero]
    _ = 0 := LinearOrderedField.add_neg_cancel a

theorem sub_self (a : K) : a - a = 0 := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.add_neg_cancel]

theorem sub_zero (a : K) : a - 0 = a := by
  rw [LinearOrderedField.sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.zero_add]

theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.add_assoc,
      LinearOrderedField.add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.add_assoc,
      neg_add_cancel, add_zero]

theorem add_sub_assoc (a b c : K) : a + (b - c) = (a + b) - c := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
      LinearOrderedField.add_assoc]

theorem sub_sub (a b c : K) : (a - b) - c = a - (b + c) := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
      LinearOrderedField.sub_eq_add_neg, neg_add, LinearOrderedField.add_assoc]

theorem mul_one (a : K) : a * 1 = a := by
  rw [LinearOrderedField.mul_comm, LinearOrderedField.one_mul]

theorem add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [LinearOrderedField.mul_comm, LinearOrderedField.mul_add,
      LinearOrderedField.mul_comm c a, LinearOrderedField.mul_comm c b]

theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← LinearOrderedField.mul_add, add_zero, add_zero]

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [LinearOrderedField.mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← LinearOrderedField.mul_add, LinearOrderedField.add_neg_cancel, mul_zero,
      LinearOrderedField.add_neg_cancel]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [LinearOrderedField.mul_comm, mul_neg, LinearOrderedField.mul_comm]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.mul_add, mul_neg,
      ← LinearOrderedField.sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [LinearOrderedField.mul_comm, mul_sub, LinearOrderedField.mul_comm c a,
      LinearOrderedField.mul_comm c b]

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [LinearOrderedField.mul_comm, LinearOrderedField.mul_inv_cancel a ha]

theorem le_of_eq {a b : K} (h : a = b) : a ≤ b := h ▸ LinearOrderedField.le_refl a

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((LinearOrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ b ≤ a :=
  ((LinearOrderedField.lt_iff_le_not_le a b).mp h).2

theorem not_lt_of_le {a b : K} (h : a ≤ b) : ¬ b < a := fun hlt =>
  not_le_of_lt hlt h

theorem lt_irrefl (a : K) : ¬ a < a := fun h =>
  not_le_of_lt h (LinearOrderedField.le_refl a)

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := fun heq =>
  lt_irrefl a (heq ▸ h)

theorem ne_of_gt {a b : K} (h : a < b) : b ≠ a := fun heq =>
  ne_of_lt h heq.symm

theorem lt_of_le_of_ne {a b : K} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  (LinearOrderedField.lt_iff_le_not_le a b).mpr ⟨hle, fun hba => hne (LinearOrderedField.le_antisymm hle hba)⟩

theorem lt_of_lt_of_le {a b c : K} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine (LinearOrderedField.lt_iff_le_not_le a c).mpr ⟨LinearOrderedField.le_trans (le_of_lt hab) hbc, ?_⟩
  intro hca
  exact not_le_of_lt hab (LinearOrderedField.le_trans hbc hca)

theorem lt_of_le_of_lt {a b c : K} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine (LinearOrderedField.lt_iff_le_not_le a c).mpr ⟨LinearOrderedField.le_trans hab (le_of_lt hbc), ?_⟩
  intro hca
  exact not_le_of_lt hbc (LinearOrderedField.le_trans hca hab)

theorem lt_trans {a b c : K} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem lt_or_ge (a b : K) : a < b ∨ b ≤ a := by
  cases LinearOrderedField.le_total b a with
  | inl h => exact Or.inr h
  | inr h =>
    by_cases hba : b ≤ a
    · exact Or.inr hba
    · exact Or.inl ((LinearOrderedField.lt_iff_le_not_le a b).mpr ⟨h, hba⟩)

theorem le_or_gt (a b : K) : a ≤ b ∨ b < a :=
  (lt_or_ge b a).symm

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b c]
  exact LinearOrderedField.add_le_add_left h c

theorem add_le_add {a b c d : K} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  LinearOrderedField.le_trans (add_le_add_right hab c) (LinearOrderedField.add_le_add_left hcd b)

theorem le_of_add_le_add_left {a b c : K} (h : c + a ≤ c + b) : a ≤ b := by
  have h1 := LinearOrderedField.add_le_add_left h (-c)
  rw [← LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc,
      neg_add_cancel, LinearOrderedField.zero_add, LinearOrderedField.zero_add] at h1
  exact h1

theorem le_of_add_le_add_right {a b c : K} (h : a + c ≤ b + c) : a ≤ b := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b c] at h
  exact le_of_add_le_add_left h

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  refine (LinearOrderedField.lt_iff_le_not_le _ _).mpr ⟨LinearOrderedField.add_le_add_left (le_of_lt h) c, ?_⟩
  intro hle
  exact not_le_of_lt h (le_of_add_le_add_left hle)

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : K} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right hab c) (add_lt_add_left hcd b)

theorem add_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem add_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add ha hb
  rw [add_zero] at h
  exact h

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : (0 : K) + 0 < a + 0 := add_lt_add_right ha 0
  rw [add_zero, add_zero] at h1
  have h2 : a + 0 ≤ a + b := LinearOrderedField.add_le_add_left hb a
  rw [add_zero] at h2
  exact lt_of_lt_of_le h1 h2

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [LinearOrderedField.add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

theorem sub_nonneg {a b : K} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [LinearOrderedField.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [LinearOrderedField.add_neg_cancel, ← LinearOrderedField.sub_eq_add_neg] at h1
    exact h1

theorem sub_pos {a b : K} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [LinearOrderedField.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-b)
    rw [LinearOrderedField.add_neg_cancel, ← LinearOrderedField.sub_eq_add_neg] at h1
    exact h1

theorem sub_le_iff_le_add {a b c : K} : a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [← LinearOrderedField.sub_eq_add_neg, ← LinearOrderedField.sub_eq_add_neg, add_sub_cancel] at h1
    exact h1

theorem le_sub_iff_add_le {a b c : K} : a ≤ b - c ↔ a + c ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h c
    rw [sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-c)
    rw [← LinearOrderedField.sub_eq_add_neg, ← LinearOrderedField.sub_eq_add_neg, add_sub_cancel] at h1
    exact h1

theorem sub_le_sub_left {a b : K} (h : a ≤ b) (c : K) : c - b ≤ c - a := by
  rw [le_sub_iff_add_le]
  have h1 := add_le_add_right h (c - b)
  rw [LinearOrderedField.add_comm a (c - b), LinearOrderedField.add_comm b (c - b), sub_add_cancel] at h1
  exact h1

theorem sub_le_sub_right {a b : K} (h : a ≤ b) (c : K) : a - c ≤ b - c := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg]
  exact add_le_add_right h (-c)

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := sub_nonneg.mpr h
  rw [zero_sub] at h1
  exact h1

theorem neg_nonpos_of_nonneg {a : K} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := add_le_add_right h (-a)
  rw [LinearOrderedField.zero_add, LinearOrderedField.add_neg_cancel] at h1
  exact h1

theorem zero_lt_one : (0 : K) < 1 := by
  cases LinearOrderedField.le_total (0 : K) 1 with
  | inl h => exact lt_of_le_of_ne h LinearOrderedField.zero_ne_one
  | inr h =>
    have hneg : 0 ≤ -(1 : K) := neg_nonneg_of_nonpos h
    have hsq : 0 ≤ (-(1 : K)) * (-(1 : K)) := LinearOrderedField.mul_nonneg hneg hneg
    rw [neg_mul, mul_neg, neg_neg, mul_one] at hsq
    exact lt_of_le_of_ne hsq LinearOrderedField.zero_ne_one

theorem mul_le_mul_of_nonneg_left {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hm : 0 ≤ c * (b - a) := LinearOrderedField.mul_nonneg hc hsub
  rw [mul_sub] at hm
  exact sub_nonneg.mp hm

theorem mul_le_mul_of_nonneg_right {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [LinearOrderedField.mul_comm a c, LinearOrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hle : 0 ≤ a * b := LinearOrderedField.mul_nonneg (le_of_lt ha) (le_of_lt hb)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have ha0 : a ≠ 0 := ne_of_gt ha
  have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) heq.symm
  rw [← LinearOrderedField.mul_assoc, inv_mul_cancel ha0, LinearOrderedField.one_mul, mul_zero] at h1
  exact ne_of_gt hb h1

theorem mul_lt_mul_of_pos_left {a b c : K} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hm : 0 < c * (b - a) := mul_pos hc hsub
  rw [mul_sub] at hm
  exact sub_pos.mp hm

theorem mul_lt_mul_of_pos_right {a b c : K} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [LinearOrderedField.mul_comm a c, LinearOrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left hab hc

theorem le_of_mul_le_mul_right {a b c : K} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  cases le_or_gt a b with
  | inl hle => exact hle
  | inr hgt => exact False.elim (not_lt_of_le h (mul_lt_mul_of_pos_right hgt hc))

theorem le_of_mul_le_mul_left {a b c : K} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  rw [LinearOrderedField.mul_comm c a, LinearOrderedField.mul_comm c b] at h
  exact le_of_mul_le_mul_right h hc

theorem lt_of_mul_lt_mul_right {a b c : K} (h : a * c < b * c) (hc : 0 < c) : a < b := by
  cases lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (not_le_of_lt h (mul_le_mul_of_nonneg_right hge (le_of_lt hc)))

theorem lt_of_mul_lt_mul_left {a b c : K} (h : c * a < c * b) (hc : 0 < c) : a < b := by
  rw [LinearOrderedField.mul_comm c a, LinearOrderedField.mul_comm c b] at h
  exact lt_of_mul_lt_mul_right h hc

theorem inv_pos {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  cases lt_or_ge (0 : K) a⁻¹ with
  | inl h => exact h
  | inr h =>
    have hm : a * a⁻¹ ≤ a * 0 := mul_le_mul_of_nonneg_left h (le_of_lt ha)
    rw [LinearOrderedField.mul_inv_cancel a (ne_of_gt ha), mul_zero] at hm
    exact False.elim (not_le_of_lt zero_lt_one hm)

theorem div_le_iff_le_mul {a b c : K} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  rw [LinearOrderedField.div_eq_mul_inv]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [LinearOrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel c (ne_of_gt hc), mul_one] at h1
    exact h1

theorem le_div_iff_mul_le {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [LinearOrderedField.div_eq_mul_inv]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [LinearOrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel c (ne_of_gt hc), mul_one] at h1
    exact h1

theorem div_lt_iff_lt_mul {a b c : K} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  rw [LinearOrderedField.div_eq_mul_inv]
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [LinearOrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel c (ne_of_gt hc), mul_one] at h1
    exact h1

/-- Canonical embedding of `Nat` into any linearly ordered field `K`. -/
def natCast (K : Type u) [LinearOrderedField K] : Nat → K
  | 0 => 0
  | n + 1 => natCast K n + 1

theorem natCast_zero : natCast K 0 = 0 := rfl

theorem natCast_succ (n : Nat) : natCast K (n + 1) = natCast K n + 1 := rfl

theorem natCast_one : natCast K 1 = 1 := by
  simp [natCast, LinearOrderedField.zero_add]

theorem natCast_add (a b : Nat) : natCast K (a + b) = natCast K a + natCast K b := by
  induction b with
  | zero => rw [Nat.add_zero, natCast_zero, add_zero]
  | succ b ih =>
    rw [Nat.add_succ, natCast_succ, natCast_succ, ih, LinearOrderedField.add_assoc]

theorem natCast_nonneg (n : Nat) : (0 : K) ≤ natCast K n := by
  induction n with
  | zero => exact LinearOrderedField.le_refl 0
  | succ n ih => exact add_nonneg ih (le_of_lt zero_lt_one)

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : K) < natCast K n := by
  cases n with
  | zero => cases hn
  | succ k =>
    rw [natCast_succ]
    exact add_pos_of_nonneg_of_pos (natCast_nonneg k) zero_lt_one

theorem natCast_le_natCast {a b : Nat} (h : a ≤ b) : natCast K a ≤ natCast K b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add]
  have h1 := LinearOrderedField.add_le_add_left (natCast_nonneg (K := K) k) (natCast K a)
  rw [add_zero] at h1
  exact h1

/-- Finite sum of a `K`-valued function over a list. -/
def listSum {α : Type v} : List α → (α → K) → K
  | [], _ => 0
  | x :: xs, f => f x + listSum xs f

/-- Finite product of a `K`-valued function over a list. -/
def listProd {α : Type v} : List α → (α → K) → K
  | [], _ => 1
  | x :: xs, f => f x * listProd xs f

theorem listSum_nil {α : Type v} (f : α → K) : listSum ([] : List α) f = 0 := rfl
theorem listSum_cons {α : Type v} (x : α) (xs : List α) (f : α → K) :
    listSum (x :: xs) f = f x + listSum xs f := rfl

theorem listSum_append {α : Type v} (l1 l2 : List α) (f : α → K) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp [listSum, LinearOrderedField.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, listSum, ih, LinearOrderedField.add_assoc]

theorem listSum_congr {α : Type v} {l : List α} {f g : α → K}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem listSum_le_listSum {α : Type v} {l : List α} {f g : α → K}
    (h : ∀ x ∈ l, f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact LinearOrderedField.le_refl 0
  | cons x xs ih =>
    exact add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem listSum_nonneg {α : Type v} {l : List α} {f : α → K}
    (h : ∀ x ∈ l, (0 : K) ≤ f x) : (0 : K) ≤ listSum l f := by
  induction l with
  | nil => exact LinearOrderedField.le_refl 0
  | cons x xs ih =>
    exact add_nonneg (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem listSum_pos_of_mem {α : Type v} {l : List α} {f : α → K}
    (hnn : ∀ x ∈ l, (0 : K) ≤ f x) {a : α} (ha : a ∈ l) (hpos : (0 : K) < f a) :
    (0 : K) < listSum l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [listSum]
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      exact add_pos_of_pos_of_nonneg hpos (listSum_nonneg (fun y hy => hnn y (List.mem_cons_of_mem _ hy)))
    | inr hmem =>
      exact add_pos_of_nonneg_of_pos (hnn x (List.mem_cons_self ..))
        (ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) hmem)

theorem listSum_mul_right {α : Type v} (l : List α) (f : α → K) (c : K) :
    listSum l f * c = listSum l (fun x => f x * c) := by
  induction l with
  | nil => exact zero_mul c
  | cons x xs ih =>
    simp only [listSum, add_mul, ih]

theorem listSum_mul_left {α : Type v} (l : List α) (c : K) (f : α → K) :
    c * listSum l f = listSum l (fun x => c * f x) := by
  induction l with
  | nil => exact mul_zero c
  | cons x xs ih =>
    simp only [listSum, LinearOrderedField.mul_add, ih]

theorem listSum_const {α : Type v} (l : List α) (c : K) :
    listSum l (fun _ => c) = natCast K l.length * c := by
  induction l with
  | nil => simp [listSum, natCast, zero_mul]
  | cons x xs ih =>
    simp only [listSum, List.length_cons, natCast_succ, add_mul, LinearOrderedField.one_mul, ih]
    rw [LinearOrderedField.add_comm]

theorem listSum_filter_add_filter_not {α : Type v} (l : List α) (p : α → Bool) (f : α → K) :
    listSum (l.filter p) f + listSum (l.filter (fun x => !p x)) f = listSum l f := by
  induction l with
  | nil => simp [listSum, add_zero]
  | cons x xs ih =>
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true, listSum]
      rw [LinearOrderedField.add_assoc, ih]
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true, listSum]
      calc listSum (xs.filter p) f + (f x + listSum (xs.filter (fun y => !p y)) f)
          = (listSum (xs.filter p) f + f x) + listSum (xs.filter (fun y => !p y)) f :=
            (LinearOrderedField.add_assoc _ _ _).symm
        _ = (f x + listSum (xs.filter p) f) + listSum (xs.filter (fun y => !p y)) f := by
            rw [LinearOrderedField.add_comm (listSum (xs.filter p) f) (f x)]
        _ = f x + (listSum (xs.filter p) f + listSum (xs.filter (fun y => !p y)) f) :=
            LinearOrderedField.add_assoc _ _ _
        _ = f x + listSum xs f := by rw [ih]

theorem listSum_filter_eq_sum_ite {α : Type v} (l : List α) (p : α → Bool) (f : α → K) :
    listSum (l.filter p) f = listSum l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | true => simp [hp, listSum, ih]
    | false => simp [hp, listSum, ih, LinearOrderedField.zero_add]

theorem listSum_add {α : Type v} (l : List α) (f g : α → K) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => simp [listSum, add_zero]
  | cons x xs ih =>
    simp only [listSum, ih]
    calc (f x + g x) + (listSum xs f + listSum xs g)
        = f x + (g x + (listSum xs f + listSum xs g)) := LinearOrderedField.add_assoc _ _ _
      _ = f x + ((g x + listSum xs f) + listSum xs g) := by rw [← LinearOrderedField.add_assoc (g x)]
      _ = f x + ((listSum xs f + g x) + listSum xs g) := by rw [LinearOrderedField.add_comm (g x)]
      _ = f x + (listSum xs f + (g x + listSum xs g)) := by rw [LinearOrderedField.add_assoc (listSum xs f)]
      _ = (f x + listSum xs f) + (g x + listSum xs g) := (LinearOrderedField.add_assoc _ _ _).symm

theorem listSum_swap {α : Type v} {β : Type w} (la : List α) (lb : List β) (f : α → β → K) :
    listSum la (fun a => listSum lb (fun b => f a b)) =
    listSum lb (fun b => listSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [listSum]
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp [listSum, ← ihb, add_zero]
  | cons a as iha =>
    simp only [listSum]
    rw [iha, ← listSum_add]

theorem listProd_nil {α : Type v} (f : α → K) : listProd ([] : List α) f = 1 := rfl
theorem listProd_cons {α : Type v} (x : α) (xs : List α) (f : α → K) :
    listProd (x :: xs) f = f x * listProd xs f := rfl

theorem listProd_congr {α : Type v} {l : List α} {f g : α → K}
    (h : ∀ x ∈ l, f x = g x) : listProd l f = listProd l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listProd]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem listProd_pos {α : Type v} {l : List α} {f : α → K}
    (h : ∀ x ∈ l, (0 : K) < f x) : (0 : K) < listProd l f := by
  induction l with
  | nil => exact zero_lt_one
  | cons x xs ih =>
    exact mul_pos (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem listProd_nonneg {α : Type v} {l : List α} {f : α → K}
    (h : ∀ x ∈ l, (0 : K) ≤ f x) : (0 : K) ≤ listProd l f := by
  induction l with
  | nil => exact le_of_lt zero_lt_one
  | cons x xs ih =>
    exact LinearOrderedField.mul_nonneg (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem listProd_le_listProd {α : Type v} {l : List α} {f g : α → K}
    (hf : ∀ x ∈ l, (0 : K) ≤ f x) (hfg : ∀ x ∈ l, f x ≤ g x) :
    listProd l f ≤ listProd l g := by
  induction l with
  | nil => exact LinearOrderedField.le_refl 1
  | cons x xs ih =>
    have hfx := hf x (List.mem_cons_self ..)
    have hgx := LinearOrderedField.le_trans hfx (hfg x (List.mem_cons_self ..))
    have hpx : (0 : K) ≤ listProd xs f :=
      listProd_nonneg (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have hih := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
                   (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
    exact LinearOrderedField.le_trans
      (mul_le_mul_of_nonneg_right (hfg x (List.mem_cons_self ..)) hpx)
      (mul_le_mul_of_nonneg_left hih hgx)

theorem listProd_lt_listProd {α : Type v} {l : List α} {f g : α → K}
    (hf : ∀ x ∈ l, (0 : K) < f x) (hfg : ∀ x ∈ l, f x ≤ g x)
    {k : α} (hk : k ∈ l) (hstrict : f k < g k) :
    listProd l f < listProd l g := by
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    have hfx := hf x (List.mem_cons_self ..)
    have hgx := lt_of_lt_of_le hfx (hfg x (List.mem_cons_self ..))
    have hpx := listProd_pos (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    cases List.mem_cons.mp hk with
    | inl heq =>
      subst heq
      have hle := listProd_le_listProd
        (fun y hy => le_of_lt (hf y (List.mem_cons_of_mem _ hy)))
        (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hstrict hpx)
        (mul_le_mul_of_nonneg_left hle (le_of_lt hgx))
    | inr hmem =>
      have hlt := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
                     (fun y hy => hfg y (List.mem_cons_of_mem _ hy)) hmem
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (hfg x (List.mem_cons_self ..)) (le_of_lt hpx))
        (mul_lt_mul_of_pos_left hlt hgx)

/-- Extracting a single element from a product over a duplicate-free list. -/
theorem listProd_erase_mul {α : Type v} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (f : α → K) :
    listProd l f = f a * listProd (l.filter (fun x => decide (x ≠ a))) f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have ⟨hxnot, hnd_xs⟩ := List.nodup_cons.mp hnd
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      simp only [listProd, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hfilt : xs.filter (fun y => decide (y ≠ a)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        exact decide_eq_true (fun hya => hxnot (hya ▸ hy))
      rw [hfilt]
    | inr hmem =>
      have hxa : x ≠ a := fun heq => hxnot (heq ▸ hmem)
      simp only [listProd, List.filter_cons, decide_eq_true hxa, ↓reduceIte]
      rw [ih hnd_xs hmem]
      rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm (f x) (f a), LinearOrderedField.mul_assoc]

/-- Extracting a single element from a sum over a duplicate-free list. -/
theorem listSum_erase_add {α : Type v} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (f : α → K) :
    listSum l f = f a + listSum (l.filter (fun x => decide (x ≠ a))) f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have ⟨hxnot, hnd_xs⟩ := List.nodup_cons.mp hnd
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      simp only [listSum, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hfilt : xs.filter (fun y => decide (y ≠ a)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        exact decide_eq_true (fun hya => hxnot (hya ▸ hy))
      rw [hfilt]
    | inr hmem =>
      have hxa : x ≠ a := fun heq => hxnot (heq ▸ hmem)
      simp only [listSum, List.filter_cons, decide_eq_true hxa, ↓reduceIte]
      rw [ih hnd_xs hmem]
      rw [← LinearOrderedField.add_assoc, LinearOrderedField.add_comm (f x) (f a),
          LinearOrderedField.add_assoc]

/-- Every non-empty list attains a maximum of any `K`-valued function. -/
theorem exists_max_of_nonempty {α : Type v} (l : List α) (hl : l ≠ []) (f : α → K) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a xs ih =>
    cases xs with
    | nil =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      intro y hy
      cases List.mem_cons.mp hy with
      | inl h => exact le_of_eq (congrArg f h)
      | inr h => cases h
    | cons b bs =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (List.cons_ne_nil b bs)
      cases LinearOrderedField.le_total (f a) (f m) with
      | inl h =>
        refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
        intro y hy
        cases List.mem_cons.mp hy with
        | inl heq => exact heq ▸ h
        | inr hmem => exact hm_max y hmem
      | inr h =>
        refine ⟨a, List.mem_cons_self .., ?_⟩
        intro y hy
        cases List.mem_cons.mp hy with
        | inl heq => exact le_of_eq (congrArg f heq)
        | inr hmem => exact LinearOrderedField.le_trans (hm_max y hmem) h

/-- Every non-empty list attains a lexicographic maximum of `(c : α → Nat, p : α → K)`. -/
theorem exists_lex_max_of_nonempty {α : Type v} (l : List α) (hl : l ≠ [])
    (c : α → Nat) (p : α → K) :
    ∃ x ∈ l, ∀ y ∈ l, c y < c x ∨ (c y = c x ∧ p y ≤ p x) := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a xs ih =>
    cases xs with
    | nil =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      intro y hy
      cases List.mem_cons.mp hy with
      | inl h => subst h; exact Or.inr ⟨rfl, LinearOrderedField.le_refl _⟩
      | inr h => cases h
    | cons b bs =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (List.cons_ne_nil b bs)
      by_cases hlt : c a < c m
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
        intro y hy
        cases List.mem_cons.mp hy with
        | inl heq => subst heq; exact Or.inl hlt
        | inr hmem => exact hm_max y hmem
      · by_cases hgt : c m < c a
        · refine ⟨a, List.mem_cons_self .., ?_⟩
          intro y hy
          cases List.mem_cons.mp hy with
          | inl heq => subst heq; exact Or.inr ⟨rfl, LinearOrderedField.le_refl _⟩
          | inr hmem =>
            cases hm_max y hmem with
            | inl hcy => exact Or.inl (Nat.lt_trans hcy hgt)
            | inr hce => exact Or.inl (hce.1 ▸ hgt)
        · have heqc : c a = c m := Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
          cases LinearOrderedField.le_total (p a) (p m) with
          | inl hp =>
            refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
            intro y hy
            cases List.mem_cons.mp hy with
            | inl heq => subst heq; exact Or.inr ⟨heqc, hp⟩
            | inr hmem => exact hm_max y hmem
          | inr hp =>
            refine ⟨a, List.mem_cons_self .., ?_⟩
            intro y hy
            cases List.mem_cons.mp hy with
            | inl heq => subst heq; exact Or.inr ⟨rfl, LinearOrderedField.le_refl _⟩
            | inr hmem =>
              cases hm_max y hmem with
              | inl hcy => exact Or.inl (heqc.symm ▸ hcy)
              | inr hce => exact Or.inr ⟨hce.1.trans heqc.symm, LinearOrderedField.le_trans hce.2 hp⟩

end LOF

/-- Explicit non-vacuity instance: Lean `Init` rational numbers `Rat` form a
    `LinearOrderedField`. -/
instance : LinearOrderedField Rat where
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  zero_ne_one := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  div_eq_mul_inv := fun _ _ => rfl
  le_refl := fun _ => Rat.le_refl
  le_trans := Rat.le_trans
  le_antisymm := Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff_le_not_le := fun a b => by
    constructor
    · intro h
      exact ⟨Rat.le_of_lt h, Rat.not_le.mpr h⟩
    · intro ⟨hle, hnle⟩
      exact Rat.not_le.mp hnle
  add_le_add_left := fun h c => Rat.add_le_add_left.mpr h
  mul_nonneg := Rat.mul_nonneg

end SatiatingFairness
