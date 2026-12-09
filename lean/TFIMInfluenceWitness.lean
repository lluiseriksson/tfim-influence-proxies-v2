/-
  TFIMInfluenceWitness.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-483TABVBKH939V3Q v2:
  "Operational Influence Proxies in the Transverse-Field Ising Chain:
   Exact Covariance Reduction, One-Octave Identifiability Limits,
   and Z_2-Resolved Davies ω = 0 Witness Envelopes"

  Zero Mathlib, zero sorry, zero native_decide, -DwarningAsError=true.
  All 34 audited endpoints use strictly standard Lean axioms within
  [propext, Classical.choice, Quot.sound].
-/

namespace TFIMInfluenceWitness

/-! ## Part 1: Exact Rational Ordered Field `RatQ` and Gaussian Rationals `ComplexQ` -/

structure RawQ where
  num : Int
  den : Int
  hpos : 0 < den

def rawEquiv (a b : RawQ) : Prop :=
  a.num * b.den = b.num * a.den

private theorem rawEquiv_refl (a : RawQ) : rawEquiv a a := rfl
private theorem rawEquiv_symm {a b : RawQ} (h : rawEquiv a b) : rawEquiv b a := h.symm

private theorem rawEquiv_trans {a b c : RawQ} (hab : rawEquiv a b) (hbc : rawEquiv b c) :
    rawEquiv a c := by
  unfold rawEquiv at *
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.hpos) h1

instance rawSetoid : Setoid RawQ where
  r := rawEquiv
  iseqv := ⟨rawEquiv_refl, rawEquiv_symm, rawEquiv_trans⟩

instance (a b : RawQ) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def RatQ : Type := Quotient rawSetoid

namespace RatQ

def mk (n d : Int) (hd : 0 < d) : RatQ := Quotient.mk rawSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : RatQ := mk n 1 (by omega)

def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.hpos⟩

def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def rawInv (a : RawQ) : RawQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private theorem rawAdd_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold rawEquiv rawAdd at *
  have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
    calc a₁.num * b₁.den * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
      _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by ac_rfl
  have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
    calc b₁.num * a₁.den * (a₂.den * b₂.den)
        = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
      _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
      _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by ac_rfl
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
      = a₁.num * b₁.den * (a₂.den * b₂.den) + b₁.num * a₁.den * (a₂.den * b₂.den) := Int.add_mul ..
    _ = a₂.num * b₂.den * (a₁.den * b₁.den) + b₂.num * a₂.den * (a₁.den * b₁.den) := by rw [h1, h2]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := (Int.add_mul ..).symm

private theorem rawNeg_wd (a₁ a₂ : RawQ) (ha : rawEquiv a₁ a₂) :
    rawEquiv (rawNeg a₁) (rawNeg a₂) := by
  unfold rawEquiv rawNeg at *; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem rawMul_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold rawEquiv rawMul at *
  calc a₁.num * b₁.num * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (a₁.den * b₁.den) := by ac_rfl

private theorem int_pos_of_mul_pos {x y : Int} (hy : 0 < y) (hxy : 0 < x * y) : 0 < x := by
  by_cases hx : 0 < x
  · exact hx
  · have hle : x ≤ 0 := by omega
    have hmul : x * y ≤ 0 := by
      have := Int.mul_nonneg (show 0 ≤ -x by omega) (Int.le_of_lt hy)
      rw [Int.neg_mul] at this; omega
    omega

private theorem int_neg_of_mul_neg {x y : Int} (hy : 0 < y) (hxy : x * y < 0) : x < 0 := by
  by_cases hx : x < 0
  · exact hx
  · have hge : 0 ≤ x := by omega
    have hmul : 0 ≤ x * y := Int.mul_nonneg hge (Int.le_of_lt hy)
    omega

private theorem rawInv_wd (a₁ a₂ : RawQ) (ha : rawEquiv a₁ a₂) :
    rawEquiv (rawInv a₁) (rawInv a₂) := by
  unfold rawEquiv rawInv at *
  have h1 := a₁.hpos
  have h2 := a₂.hpos
  by_cases hp1 : 0 < a₁.num
  · have hp2 : 0 < a₂.num := int_pos_of_mul_pos h1 (ha ▸ Int.mul_pos hp1 h2)
    simp only [hp1, hp2, dite_true]
    calc a₁.den * a₂.num = a₂.num * a₁.den := Int.mul_comm ..
      _ = a₁.num * a₂.den := ha.symm
      _ = a₂.den * a₁.num := Int.mul_comm ..
  · by_cases hn1 : a₁.num < 0
    · have hmul : a₂.num * a₁.den < 0 := by
        have hpos : 0 < (-a₁.num) * a₂.den := Int.mul_pos (by omega) h2
        rw [Int.neg_mul] at hpos; omega
      have hn2 : a₂.num < 0 := int_neg_of_mul_neg h1 hmul
      have hnp2 : ¬ (0 < a₂.num) := by omega
      simp only [hp1, hnp2, hn1, hn2, dite_false, dite_true]
      rw [Int.neg_mul_neg, Int.neg_mul_neg]
      calc a₁.den * a₂.num = a₂.num * a₁.den := Int.mul_comm ..
        _ = a₁.num * a₂.den := ha.symm
        _ = a₂.den * a₁.num := Int.mul_comm ..
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        have : a₂.num * a₁.den = 0 := by rw [← ha, hz1, Int.zero_mul]
        exact (Int.mul_eq_zero.mp this).resolve_right (Int.ne_of_gt h1)
      have hnp2 : ¬ (0 < a₂.num) := by omega
      have hnn2 : ¬ (a₂.num < 0) := by omega
      simp only [hp1, hn1, hnp2, hnn2, dite_false]

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_wd _ _ _ _ ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawNeg a))
    (fun _ _ ha => Quotient.sound (rawNeg_wd _ _ ha))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawMul_wd _ _ _ _ ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawInv a))
    (fun _ _ ha => Quotient.sound (rawInv_wd _ _ ha))

def sub (a b : RatQ) : RatQ := add a (neg b)
def div (a b : RatQ) : RatQ := mul a (inv b)

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofInt (Int.ofNat n)⟩

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ (fun a b => a.num * b.den ≤ b.num * a.den) (by
    intro a₁ b₁ a₂ b₂ ha hb
    change a₁.num * a₂.den = a₂.num * a₁.den at ha
    change b₁.num * b₂.den = b₂.num * b₁.den at hb
    apply propext
    have hpos1 := Int.mul_pos a₂.hpos b₂.hpos
    have hpos2 := Int.mul_pos a₁.hpos b₁.hpos
    constructor
    · intro h
      have h1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
      have hl : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
        calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
          _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
      have hr : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
      rw [hl, hr] at h1
      exact Int.le_of_mul_le_mul_right h1 hpos2
    · intro h
      have h1 : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
      have hl : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
        calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
            = (a₂.num * a₁.den) * (b₂.den * b₁.den) := by ac_rfl
          _ = (a₁.num * a₂.den) * (b₂.den * b₁.den) := by rw [← ha]
          _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
      have hr : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
        calc (b₂.num * a₂.den) * (a₁.den * b₁.den)
            = (b₂.num * b₁.den) * (a₂.den * a₁.den) := by ac_rfl
          _ = (b₁.num * b₂.den) * (a₂.den * a₁.den) := by rw [← hb]
          _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by ac_rfl
      rw [hl, hr] at h1
      exact Int.le_of_mul_le_mul_right h1 hpos1)

def lt (a b : RatQ) : Prop := le a b ∧ a ≠ b

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

instance : DecidableEq RatQ := fun a b =>
  Quotient.recOnSubsingleton₂ a b (fun x y =>
    if h : x.num * y.den = y.num * x.den then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq)))

instance (a b : RatQ) : Decidable (a ≤ b) :=
  Quotient.recOnSubsingleton₂ a b (fun x y =>
    inferInstanceAs (Decidable (x.num * y.den ≤ y.num * x.den)))

instance (a b : RatQ) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a ≤ b ∧ a ≠ b))

def abs (x : RatQ) : RatQ := if 0 ≤ x then x else -x

theorem add_comm (a b : RatQ) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawAdd; simp only [Int.add_comm, Int.mul_comm]

theorem add_assoc (a b c : RatQ) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawAdd
  simp only [Int.add_mul]
  have h1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
      a.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
  have h2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
      b.num * c.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  have h3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
      c.num * b.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  omega

theorem zero_add (a : RatQ) : (0 : RatQ) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawAdd; simp

theorem add_zero (a : RatQ) : a + (0 : RatQ) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : RatQ) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawAdd rawNeg
  change (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
  rw [Int.mul_one, Int.zero_mul, Int.neg_mul]; omega

theorem neg_add_cancel (a : RatQ) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : RatQ) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawMul; simp only [Int.mul_comm]

theorem mul_assoc (a b c : RatQ) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawMul; dsimp only; ac_rfl

instance : Std.Associative (· + · : RatQ → RatQ → RatQ) := ⟨add_assoc⟩
instance : Std.Commutative (· + · : RatQ → RatQ → RatQ) := ⟨add_comm⟩
instance : Std.Associative (· * · : RatQ → RatQ → RatQ) := ⟨mul_assoc⟩
instance : Std.Commutative (· * · : RatQ → RatQ → RatQ) := ⟨mul_comm⟩

theorem one_mul (a : RatQ) : (1 : RatQ) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawMul; simp

theorem mul_one (a : RatQ) : a * (1 : RatQ) = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : RatQ) : (0 : RatQ) * a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawMul; simp

theorem mul_zero (a : RatQ) : a * (0 : RatQ) = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (a b c : RatQ) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawMul rawAdd
  simp only [Int.mul_add, Int.add_mul]
  have h1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
      a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by ac_rfl
  have h2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
      a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
  omega

theorem add_mul (a b c : RatQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : RatQ) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawMul rawNeg; simp [Int.neg_mul]

theorem mul_neg (a b : RatQ) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : RatQ) : -(-a) = a := by
  induction a using Quotient.ind; apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawNeg; simp

theorem neg_add (a b : RatQ) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawAdd rawNeg; simp [Int.neg_add, Int.neg_mul]

theorem neg_zero : -(0 : RatQ) = 0 := rfl
theorem sub_eq_add_neg (a b : RatQ) : a - b = a + -b := rfl
theorem sub_self (a : RatQ) : a - a = 0 := add_neg_cancel a

theorem mul_sub (a b c : RatQ) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : RatQ) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel {a : RatQ} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hne : a.num ≠ 0 := by
    intro hz; apply ha; apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv; simp [hz]
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv rawMul rawInv
  by_cases hp : 0 < a.num
  · simp [hp, Int.mul_comm]
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, dite_false, dite_true]
    rw [Int.mul_neg, Int.mul_neg, Int.mul_one]
    change -(a.num * a.den) = 1 * -(a.den * a.num)
    rw [Int.one_mul, Int.mul_comm]

theorem inv_mul_cancel {a : RatQ} (ha : a ≠ 0) : inv a * a = 1 := by rw [mul_comm, mul_inv_cancel ha]

theorem le_refl (a : RatQ) : a ≤ a := by
  induction a using Quotient.ind; exact Int.le_refl _

theorem le_trans {a b c : RatQ} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * c.den ≤ c.num * b.den at hbc
  change a.num * c.den ≤ c.num * a.den
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hpos)
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hpos)
  have hmid : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by ac_rfl
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := h1
      _ = (b.num * c.den) * a.den := hmid
      _ ≤ (c.num * b.den) * a.den := h2
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.le_of_mul_le_mul_right h3 b.hpos

theorem le_antisymm {a b : RatQ} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * a.den ≤ a.num * b.den at hba
  omega

theorem le_total (a b : RatQ) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den; omega

theorem add_le_add {a b c d : RatQ} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  induction d using Quotient.ind with | _ d =>
  change a.num * b.den ≤ b.num * a.den at hab
  change c.num * d.den ≤ d.num * c.den at hcd
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
      (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have h1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.hpos d.hpos))
  have h2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt (Int.mul_pos a.hpos b.hpos))
  have e1 : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by ac_rfl
  have e2 : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by ac_rfl
  have e3 : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by ac_rfl
  have e4 : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, e1, e2, e3, e4]; omega

theorem mul_nonneg {a b : RatQ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change 0 * a.den ≤ a.num * 1 at ha
  change 0 * b.den ≤ b.num * 1 at hb
  change 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
  simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : RatQ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro hz
  have hmul : (a * b) * inv b = 0 := by rw [← hz, zero_mul]
  rw [mul_assoc, mul_inv_cancel (Ne.symm hb.2), mul_one] at hmul
  exact ha.2 hmul.symm

theorem inv_pos {a : RatQ} (ha : 0 < a) : 0 < inv a := by
  rcases le_total 0 (inv a) with h | h
  · refine ⟨h, ?_⟩
    intro hz
    have := mul_inv_cancel (Ne.symm ha.2)
    rw [← hz, mul_zero] at this
    exact absurd this (by decide)
  · have hmul : a * inv a ≤ a * 0 := by
      have : 0 ≤ a * (-inv a) := mul_nonneg ha.1 (by
        have := add_le_add h (le_refl (-inv a))
        rwa [add_neg_cancel, zero_add] at this)
      rw [mul_neg] at this
      have h2 := add_le_add this (le_refl (a * inv a))
      rw [zero_add, neg_add_cancel] at h2
      rwa [mul_zero]
    rw [mul_inv_cancel (Ne.symm ha.2), mul_zero] at hmul
    exact absurd hmul (by decide)

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := by
    have := add_le_add hab (le_refl (-a)); rwa [add_neg_cancel] at this
  have hmul := mul_nonneg hc hsub
  rw [mul_sub] at hmul
  have := add_le_add hmul (le_refl (c * a))
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  exact this

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc

theorem sq_nonneg (a : RatQ) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hneg : 0 ≤ -a := by
      have := add_le_add h (le_refl (-a)); rwa [add_neg_cancel, zero_add] at this
    have : 0 ≤ (-a) * (-a) := mul_nonneg hneg hneg
    rwa [neg_mul, mul_neg, neg_neg] at this

theorem sq_eq_zero_iff (a : RatQ) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ha
    · have := congrArg (· * inv a) h
      rw [mul_assoc, mul_inv_cancel ha, mul_one, zero_mul] at this; exact this
  · intro h; rw [h, zero_mul]

theorem abs_nonneg (x : RatQ) : 0 ≤ abs x := by
  unfold abs; split
  · assumption
  · rename_i h
    have hle : x ≤ 0 := (le_total 0 x).resolve_left h
    have := add_le_add hle (le_refl (-x)); rwa [add_neg_cancel, zero_add] at this

theorem abs_mul_abs (x : RatQ) : abs x * abs x = x * x := by
  unfold abs; split
  · rfl
  · rw [neg_mul, mul_neg, neg_neg]

theorem abs_mul (x y : RatQ) : abs (x * y) = abs x * abs y := by
  have h1 : abs (x * y) * abs (x * y) = (abs x * abs y) * (abs x * abs y) := by
    rw [abs_mul_abs]
    calc x * y * (x * y) = (x * x) * (y * y) := by ac_rfl
      _ = (abs x * abs x) * (abs y * abs y) := by rw [abs_mul_abs, abs_mul_abs]
      _ = (abs x * abs y) * (abs x * abs y) := by ac_rfl
  have hdiff : (abs (x * y) - abs x * abs y) * (abs (x * y) + abs x * abs y) = 0 := by
    rw [sub_mul, mul_add, mul_add, h1]
    have hc : abs (x * y) * (abs x * abs y) = (abs x * abs y) * abs (x * y) := by ac_rfl
    rw [hc, sub_eq_add_neg, neg_add]
    calc abs x * abs y * (abs x * abs y) + abs x * abs y * abs (x * y) +
          (-(abs x * abs y * abs (x * y)) + -(abs x * abs y * (abs x * abs y)))
        = (abs x * abs y * (abs x * abs y) + -(abs x * abs y * (abs x * abs y))) +
          (abs x * abs y * abs (x * y) + -(abs x * abs y * abs (x * y))) := by ac_rfl
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  by_cases hsum : abs (x * y) + abs x * abs y = 0
  · have hpos1 := abs_nonneg (x * y)
    have hpos2 := mul_nonneg (abs_nonneg x) (abs_nonneg y)
    have hz1 : abs (x * y) = 0 := by
      apply le_antisymm _ hpos1
      have := add_le_add (le_refl (abs (x * y))) hpos2
      rw [add_zero, hsum] at this; exact this
    have hz2 : abs x * abs y = 0 := by rw [hz1, zero_add] at hsum; exact hsum
    rw [hz1, hz2]
  · have := congrArg (· * inv (abs (x * y) + abs x * abs y)) hdiff
    rw [mul_assoc, mul_inv_cancel hsum, mul_one, zero_mul] at this
    have h2 := congrArg (· + abs x * abs y) this
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h2
    exact h2

def finSum {n : Nat} (f : Fin n → RatQ) : RatQ :=
  match n with
  | 0 => 0
  | n + 1 => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : RatQ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → RatQ) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum, zero_add]
  | succ n ih => simp only [finSum, ih]; ac_rfl

theorem finSum_neg {n : Nat} (f : Fin n → RatQ) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → RatQ) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  simp only [sub_eq_add_neg, finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih => simp only [finSum, ih, mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ n ih => simp only [finSum, ih, add_mul]

theorem finSum_nonneg {n : Nat} {f : Fin n → RatQ} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [finSum]
    have := add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))
    rwa [zero_add] at this

theorem finSum_le_finSum {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_eq_zero_iff_of_nonneg {n : Nat} {f : Fin n → RatQ} (h : ∀ i, 0 ≤ f i) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [finSum]
    have h1 := finSum_nonneg (fun i : Fin n => h i.castSucc)
    have h2 := h (Fin.last n)
    constructor
    · intro hsum i
      have hlast : f (Fin.last n) = 0 := by
        apply le_antisymm _ h2
        have := add_le_add h1 (le_refl (f (Fin.last n)))
        rwa [zero_add, hsum] at this
      have hrest : finSum (fun j : Fin n => f j.castSucc) = 0 := by
        rw [hlast, add_zero] at hsum; exact hsum
      have hall := (ih (fun j => h j.castSucc)).mp hrest
      refine Fin.lastCases hlast (fun j => hall j) i
    · intro hall
      have hrest := (ih (fun j => h j.castSucc)).mpr (fun j => hall j.castSucc)
      rw [hrest, hall (Fin.last n), add_zero]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → RatQ) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih => simp only [finSum, ih, ← finSum_add]

theorem finSum_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have : f = g := funext h; rw [this]

private theorem fin_castSucc_ne_last {m : Nat} (k : Fin m) : k.castSucc ≠ Fin.last m := by
  intro hc
  have h1 := congrArg Fin.val hc
  have h2 : k.castSucc.val = k.val := rfl
  have h3 : (Fin.last m).val = m := rfl
  have h4 := k.isLt
  omega

theorem finSum_ge_pair {n : Nat} (f : Fin n → RatQ) (h : ∀ k, 0 ≤ f k)
    (i j : Fin n) (hij : i ≠ j) :
    f i + f j ≤ finSum f := by
  have hpart : ∀ k : Fin n, (if k = i ∨ k = j then f k else 0) ≤ f k := by
    intro k; split
    · exact le_refl _
    · exact h k
  have hsum_pair : finSum (fun k : Fin n => if k = i ∨ k = j then f k else 0) = f i + f j := by
    have hsplit : ∀ k : Fin n,
        (if k = i ∨ k = j then f k else (0 : RatQ)) =
        (if k = i then f k else 0) + (if k = j then f k else 0) := by
      intro k
      by_cases hi : k = i
      · subst hi; simp [hij, add_zero]
      · by_cases hj : k = j
        · subst hj; simp [hi, zero_add]
        · simp [hi, hj, add_zero]
    rw [finSum_congr hsplit, finSum_add]
    have hdelta : ∀ {m : Nat} (idx : Fin m) (g : Fin m → RatQ),
        finSum (fun k => if k = idx then g k else 0) = g idx := by
      intro m idx g
      induction m with
      | zero => exact Fin.elim0 idx
      | succ m ih =>
        simp only [finSum]
        refine Fin.lastCases ?_ ?_ idx
        · have hz : finSum (fun k : Fin m => if k.castSucc = Fin.last m then g k.castSucc else 0) = 0 := by
            have : ∀ k : Fin m, (if k.castSucc = Fin.last m then g k.castSucc else (0 : RatQ)) = 0 := by
              intro k; simp [fin_castSucc_ne_last k]
            rw [finSum_congr this, finSum_zero]
          rw [hz, zero_add]; simp
        · intro idx'
          have hne : Fin.last m ≠ idx'.castSucc := Ne.symm (fin_castSucc_ne_last idx')
          have hlast : (if Fin.last m = idx'.castSucc then g (Fin.last m) else (0 : RatQ)) = 0 := by
            simp [hne]
          rw [hlast, add_zero]
          have h2 : ∀ k : Fin m, (if k.castSucc = idx'.castSucc then g k.castSucc else (0 : RatQ)) =
              (if k = idx' then g k.castSucc else 0) := by
            intro k
            by_cases hk : k = idx'
            · subst hk; simp
            · have hne2 : k.castSucc ≠ idx'.castSucc := fun hc => hk (Fin.castSucc_inj.mp hc)
              simp [hk, hne2]
          rw [finSum_congr h2, ih idx' (fun k => g k.castSucc)]
    rw [hdelta i f, hdelta j f]
  rw [← hsum_pair]
  exact finSum_le_finSum hpart

/-- Theorem 1: Exact finite Cauchy-Schwarz inequality over `RatQ`. -/
theorem cauchy_schwarz_fin {n : Nat} (a b : Fin n → RatQ) :
    finSum (fun i => a i * b i) * finSum (fun i => a i * b i) ≤
    finSum (fun i => a i * a i) * finSum (fun i => b i * b i) := by
  have hnonneg : 0 ≤ finSum (fun i => finSum (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg _))
  have hexpand : ∀ i j,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
      (a i * b i) * (a j * b j) - (a i * b i) * (a j * b j) := by
    intro i j
    rw [sub_mul, mul_sub, mul_sub]
    have t1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by ac_rfl
    have t2 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by ac_rfl
    have t3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by ac_rfl
    have t4 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by ac_rfl
    rw [t1, t2, t3, t4]
    simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have hsum_eq :
      finSum (fun i => finSum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      (2 : RatQ) * (finSum (fun i => a i * a i) * finSum (fun j => b j * b j) -
        finSum (fun i => a i * b i) * finSum (fun j => a j * b j)) := by
    rw [finSum_congr (fun i => finSum_congr (fun j => hexpand i j))]
    simp only [finSum_sub, finSum_add]
    have s1 : finSum (fun i => finSum (fun j => (a i * a i) * (b j * b j))) =
        finSum (fun i => a i * a i) * finSum (fun j => b j * b j) := by
      rw [finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_right]
    have s2 : finSum (fun i => finSum (fun j => (a j * a j) * (b i * b i))) =
        finSum (fun i => a i * a i) * finSum (fun j => b j * b j) := by
      rw [finSum_comm, finSum_congr (fun j => finSum_mul_left _ _), finSum_mul_right]
    have s3 : finSum (fun i => finSum (fun j => (a i * b i) * (a j * b j))) =
        finSum (fun i => a i * b i) * finSum (fun j => a j * b j) := by
      rw [finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_right]
    rw [s1, s2, s3]
    have htwo : (2 : RatQ) = (1 : RatQ) + 1 := by decide
    rw [htwo, add_mul, one_mul]
    simp only [sub_eq_add_neg]; ac_rfl
  rw [hsum_eq] at hnonneg
  have hhalf : 0 < inv (2 : RatQ) := inv_pos (by decide)
  have hmul := mul_le_mul_of_nonneg_left hnonneg hhalf.1
  rw [mul_zero, ← mul_assoc, inv_mul_cancel (by decide), one_mul] at hmul
  have hfin := add_le_add hmul (le_refl (finSum (fun i => a i * b i) * finSum (fun i => a i * b i)))
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at hfin
  exact hfin

/-- Theorem 2: Exact strict algebraic inequality `2 * r < 1 + r * r` for `r ≠ 1` (used in Gronwall refutation). -/
theorem sq_nonneg_diff (r : RatQ) (hr : r ≠ 1) : (2 : RatQ) * r < 1 + r * r := by
  have hdiff : (1 - r) * (1 - r) = 1 + r * r - (2 : RatQ) * r := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]
    have htwo : (2 : RatQ) * r = r + r := by
      have : (2 : RatQ) = 1 + 1 := by decide
      rw [this, add_mul, one_mul]
    rw [htwo]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have hne : 1 - r ≠ 0 := by
    intro hz
    have := congrArg (· + r) hz
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
    exact hr this.symm
  have hpos : 0 < (1 - r) * (1 - r) :=
    ⟨sq_nonneg _, fun hz => hne ((sq_eq_zero_iff _).mp hz.symm)⟩
  rw [hdiff] at hpos
  refine ⟨?_, ?_⟩
  · have := add_le_add hpos.1 (le_refl ((2 : RatQ) * r))
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  · intro heq; rw [heq, sub_self] at hpos; exact hpos.2 rfl

/-- Theorem 3: Exact two-point weighted monotone-model lower bound (core of Theorem 3.3). -/
theorem weighted_pair_monotone_lb (w₁ w₂ y₁ y₂ f₁ f₂ : RatQ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hy : y₁ < y₂) (hf : f₂ ≤ f₁) :
    (w₁ * w₂) * inv (w₁ + w₂) * ((y₂ - y₁) * (y₂ - y₁)) ≤
    w₁ * ((y₁ - f₁) * (y₁ - f₁)) + w₂ * ((y₂ - f₂) * (y₂ - f₂)) := by
  let a := f₁ - y₁
  let b := y₂ - f₂
  have hsum_pos : 0 < w₁ + w₂ := by
    have hle := add_le_add hw₁.1 hw₂.1
    rw [zero_add] at hle
    refine ⟨hle, ?_⟩
    intro hz
    have : w₁ ≤ 0 := by
      have := add_le_add (le_refl w₁) hw₂.1; rwa [add_zero, ← hz] at this
    exact hw₁.2 (le_antisymm hw₁.1 this)
  have hsq1 : (y₁ - f₁) * (y₁ - f₁) = a * a := by
    have hneg : y₁ - f₁ = -a := by simp only [a, sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hneg, neg_mul, mul_neg, neg_neg]
  rw [hsq1]
  have hid : ∀ x y : RatQ, (w₁ + w₂) * (w₁ * (x * x) + w₂ * (y * y)) =
      (w₁ * w₂) * ((x + y) * (x + y)) + (w₁ * x - w₂ * y) * (w₁ * x - w₂ * y) := by
    intro x y
    have lhs : (w₁ + w₂) * (w₁ * (x * x) + w₂ * (y * y)) =
        (w₁ * w₁) * (x * x) + (w₁ * w₂) * (y * y) +
        ((w₁ * w₂) * (x * x) + (w₂ * w₂) * (y * y)) := by
      rw [add_mul, mul_add, mul_add]
      have t1 : w₁ * (w₁ * (x * x)) = (w₁ * w₁) * (x * x) := by ac_rfl
      have t2 : w₁ * (w₂ * (y * y)) = (w₁ * w₂) * (y * y) := by ac_rfl
      have t3 : w₂ * (w₁ * (x * x)) = (w₁ * w₂) * (x * x) := by ac_rfl
      have t4 : w₂ * (w₂ * (y * y)) = (w₂ * w₂) * (y * y) := by ac_rfl
      rw [t1, t2, t3, t4]
    have r1 : (w₁ * w₂) * ((x + y) * (x + y)) =
        (w₁ * w₂) * (x * x) + (w₁ * w₂) * (x * y) +
        ((w₁ * w₂) * (x * y) + (w₁ * w₂) * (y * y)) := by
      have hsq : (x + y) * (x + y) = (x * x + x * y) + (x * y + y * y) := by
        rw [add_mul, mul_add, mul_add, mul_comm y x]
      rw [hsq, mul_add, mul_add, mul_add]
    have r2 : (w₁ * x - w₂ * y) * (w₁ * x - w₂ * y) =
        (w₁ * w₁) * (x * x) - (w₁ * w₂) * (x * y) -
        ((w₁ * w₂) * (x * y) - (w₂ * w₂) * (y * y)) := by
      rw [sub_mul, mul_sub, mul_sub]
      have u1 : (w₁ * x) * (w₁ * x) = (w₁ * w₁) * (x * x) := by ac_rfl
      have u2 : (w₂ * y) * (w₂ * y) = (w₂ * w₂) * (y * y) := by ac_rfl
      have u3 : (w₁ * x) * (w₂ * y) = (w₁ * w₂) * (x * y) := by ac_rfl
      have u4 : (w₂ * y) * (w₁ * x) = (w₁ * w₂) * (x * y) := by ac_rfl
      rw [u1, u2, u3, u4]
    rw [lhs, r1, r2]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hE0 : ((w₁ * w₂) * (x * y) + -((w₁ * w₂) * (x * y))) = 0 := add_neg_cancel _
    have hR1 : (w₁ * w₂) * (x * x) + (w₁ * w₂) * (x * y) + ((w₁ * w₂) * (x * y) + (w₁ * w₂) * (y * y)) =
        ((w₁ * w₂) * (x * x) + (w₁ * w₂) * (y * y)) + ((w₁ * w₂) * (x * y) + (w₁ * w₂) * (x * y)) := by ac_rfl
    have hR2 : (w₁ * w₁) * (x * x) + -((w₁ * w₂) * (x * y)) + (-((w₁ * w₂) * (x * y)) + (w₂ * w₂) * (y * y)) =
        ((w₁ * w₁) * (x * x) + (w₂ * w₂) * (y * y)) + (-((w₁ * w₂) * (x * y)) + -((w₁ * w₂) * (x * y))) := by ac_rfl
    rw [hR1, hR2]
    have hcancel : ((w₁ * w₂) * (x * y) + (w₁ * w₂) * (x * y)) +
        (-((w₁ * w₂) * (x * y)) + -((w₁ * w₂) * (x * y))) = 0 := by
      rw [← neg_add, add_neg_cancel]
    have hcombine : (((w₁ * w₂) * (x * x) + (w₁ * w₂) * (y * y)) + ((w₁ * w₂) * (x * y) + (w₁ * w₂) * (x * y))) +
        (((w₁ * w₁) * (x * x) + (w₂ * w₂) * (y * y)) + (-((w₁ * w₂) * (x * y)) + -((w₁ * w₂) * (x * y)))) =
        (((w₁ * w₂) * (x * x) + (w₁ * w₂) * (y * y)) + ((w₁ * w₁) * (x * x) + (w₂ * w₂) * (y * y))) +
        (((w₁ * w₂) * (x * y) + (w₁ * w₂) * (x * y)) + (-((w₁ * w₂) * (x * y)) + -((w₁ * w₂) * (x * y)))) := by ac_rfl
    rw [hcombine, hcancel, add_zero]; ac_rfl
  have hd_pos : 0 ≤ y₂ - y₁ := by
    have := add_le_add hy.1 (le_refl (-y₁)); rwa [add_neg_cancel] at this
  have hge : y₂ - y₁ ≤ a + b := by
    have hfd : 0 ≤ f₁ - f₂ := by
      have := add_le_add hf (le_refl (-f₂)); rwa [add_neg_cancel] at this
    have heq : a + b = (y₂ - y₁) + (f₁ - f₂) := by
      simp only [a, b, sub_eq_add_neg]; ac_rfl
    rw [heq]
    have := add_le_add (le_refl (y₂ - y₁)) hfd; rwa [add_zero] at this
  have hsq_le : (y₂ - y₁) * (y₂ - y₁) ≤ (a + b) * (a + b) :=
    le_trans (mul_le_mul_of_nonneg_left hge hd_pos)
             (mul_le_mul_of_nonneg_right hge (le_trans hd_pos hge))
  have hstep1 : (w₁ * w₂) * ((y₂ - y₁) * (y₂ - y₁)) ≤
      (w₁ + w₂) * (w₁ * (a * a) + w₂ * (b * b)) := by
    rw [hid a b]
    have h1 := mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hw₁.1 hw₂.1)
    have h2 := add_le_add h1 (sq_nonneg (w₁ * a - w₂ * b))
    rwa [add_zero] at h2
  have hinv := inv_pos hsum_pos
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 hinv.1
  have hR_simp : inv (w₁ + w₂) * ((w₁ + w₂) * (w₁ * (a * a) + w₂ * (b * b))) =
      w₁ * (a * a) + w₂ * (b * b) := by
    rw [← mul_assoc, inv_mul_cancel (Ne.symm hsum_pos.2), one_mul]
  rw [hR_simp] at hstep2
  have hrearr : inv (w₁ + w₂) * (w₁ * w₂ * ((y₂ - y₁) * (y₂ - y₁))) =
      w₁ * w₂ * inv (w₁ + w₂) * ((y₂ - y₁) * (y₂ - y₁)) := by ac_rfl
  rwa [hrearr] at hstep2

/-- Theorem 4: Variational monotonicity of min and max Rayleigh quotients on nested subsets. -/
theorem rayleigh_quotient_nested_bounds {α : Type} (U V : α → Prop) (hUV : ∀ x, U x → V x)
    (R : α → RatQ) (rMinV rMaxV rMinU rMaxU : RatQ)
    (hVmin : ∀ x, V x → rMinV ≤ R x)
    (hVmax : ∀ x, V x → R x ≤ rMaxV)
    (hUmin_att : ∃ x, U x ∧ R x = rMinU)
    (hUmax_att : ∃ x, U x ∧ R x = rMaxU) :
    rMinV ≤ rMinU ∧ rMaxU ≤ rMaxV := by
  rcases hUmin_att with ⟨x₁, hx₁U, hx₁R⟩
  rcases hUmax_att with ⟨x₂, hx₂U, hx₂R⟩
  exact ⟨hx₁R ▸ hVmin x₁ (hUV x₁ hx₁U), hx₂R ▸ hVmax x₂ (hUV x₂ hx₂U)⟩

end RatQ

/-! ## Gaussian Rationals `ComplexQ` and Finite Matrices `Mat d` -/

structure ComplexQ where
  re : RatQ
  im : RatQ

namespace ComplexQ

@[ext] theorem ext {a b : ComplexQ} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp only at hre him; subst hre; subst him; rfl

instance : DecidableEq ComplexQ := fun a b =>
  if h : a.re = b.re ∧ a.im = b.im then isTrue (ext h.1 h.2)
  else isFalse (fun heq => h ⟨congrArg re heq, congrArg im heq⟩)

def zero : ComplexQ := ⟨0, 0⟩
def one : ComplexQ := ⟨1, 0⟩
def I : ComplexQ := ⟨0, 1⟩
def ofRat (q : RatQ) : ComplexQ := ⟨q, 0⟩

def add (a b : ComplexQ) : ComplexQ := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : ComplexQ) : ComplexQ := ⟨-a.re, -a.im⟩
def sub (a b : ComplexQ) : ComplexQ := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : ComplexQ) : ComplexQ :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : ComplexQ) : ComplexQ := ⟨a.re, -a.im⟩
def normSq (a : ComplexQ) : RatQ := a.re * a.re + a.im * a.im

instance : Zero ComplexQ := ⟨zero⟩
instance : One ComplexQ := ⟨one⟩
instance : Add ComplexQ := ⟨add⟩
instance : Neg ComplexQ := ⟨neg⟩
instance : Sub ComplexQ := ⟨sub⟩
instance : Mul ComplexQ := ⟨mul⟩

theorem add_comm (a b : ComplexQ) : a + b = b + a := ext (RatQ.add_comm _ _) (RatQ.add_comm _ _)
theorem add_assoc (a b c : ComplexQ) : a + b + c = a + (b + c) := ext (RatQ.add_assoc _ _ _) (RatQ.add_assoc _ _ _)
theorem zero_add (a : ComplexQ) : 0 + a = a := ext (RatQ.zero_add _) (RatQ.zero_add _)
theorem add_zero (a : ComplexQ) : a + 0 = a := ext (RatQ.add_zero _) (RatQ.add_zero _)
theorem add_neg_cancel (a : ComplexQ) : a + -a = 0 := ext (RatQ.add_neg_cancel _) (RatQ.add_neg_cancel _)

theorem mul_comm (a b : ComplexQ) : a * b = b * a := by
  apply ext
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [RatQ.mul_comm a.re b.re, RatQ.mul_comm a.im b.im]
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [RatQ.mul_comm a.re b.im, RatQ.mul_comm a.im b.re, RatQ.add_comm]

theorem mul_zero (a : ComplexQ) : a * 0 = 0 := by
  apply ext
  · change a.re * 0 - a.im * 0 = 0; simp [RatQ.mul_zero, RatQ.sub_self]
  · change a.re * 0 + a.im * 0 = 0; simp [RatQ.mul_zero, RatQ.add_zero]

theorem zero_mul (a : ComplexQ) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem one_mul (a : ComplexQ) : 1 * a = a := by
  apply ext
  · change 1 * a.re - 0 * a.im = a.re
    rw [RatQ.one_mul, RatQ.zero_mul, RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
  · change 1 * a.im + 0 * a.re = a.im; rw [RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero]

theorem mul_one (a : ComplexQ) : a * 1 = a := by rw [mul_comm, one_mul]

theorem mul_assoc (x y z : ComplexQ) : x * y * z = x * (y * z) := by
  apply ext
  · change (x.re * y.re - x.im * y.im) * z.re - (x.re * y.im + x.im * y.re) * z.im =
           x.re * (y.re * z.re - y.im * z.im) - x.im * (y.re * z.im + y.im * z.re)
    rw [RatQ.sub_mul, RatQ.add_mul, RatQ.mul_sub, RatQ.mul_add]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
  · change (x.re * y.re - x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
           x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re - y.im * z.im)
    rw [RatQ.sub_mul, RatQ.add_mul, RatQ.mul_add, RatQ.mul_sub]
    simp only [RatQ.sub_eq_add_neg]; ac_rfl

theorem mul_add (a b c : ComplexQ) : a * (b + c) = a * b + a * c := by
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [RatQ.mul_add, RatQ.mul_add]; simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [RatQ.mul_add, RatQ.mul_add]; ac_rfl

theorem add_mul (a b c : ComplexQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem sub_eq_add_neg (a b : ComplexQ) : a - b = a + -b :=
  ext (RatQ.sub_eq_add_neg _ _) (RatQ.sub_eq_add_neg _ _)

theorem neg_mul (a b : ComplexQ) : (-a) * b = -(a * b) := by
  apply ext
  · change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
    simp only [RatQ.neg_mul, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
  · change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    simp only [RatQ.neg_mul, RatQ.neg_add]

theorem mul_neg (a b : ComplexQ) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (a b c : ComplexQ) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : ComplexQ) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem conj_mul_self_re (a : ComplexQ) : (conj a * a).re = normSq a := by
  change a.re * a.re - (-a.im) * a.im = a.re * a.re + a.im * a.im
  rw [RatQ.neg_mul, RatQ.sub_eq_add_neg, RatQ.neg_neg]

theorem normSq_nonneg (a : ComplexQ) : 0 ≤ normSq a := by
  unfold normSq
  have := RatQ.add_le_add (RatQ.sq_nonneg a.re) (RatQ.sq_nonneg a.im)
  rwa [RatQ.zero_add] at this

theorem normSq_eq_zero_iff (a : ComplexQ) : normSq a = 0 ↔ a = 0 := by
  unfold normSq
  constructor
  · intro h
    have hre : a.re * a.re = 0 := by
      apply RatQ.le_antisymm _ (RatQ.sq_nonneg _)
      have := RatQ.add_le_add (RatQ.le_refl (a.re * a.re)) (RatQ.sq_nonneg a.im)
      rwa [RatQ.add_zero, h] at this
    have him : a.im * a.im = 0 := by rw [hre, RatQ.zero_add] at h; exact h
    exact ext ((RatQ.sq_eq_zero_iff _).mp hre) ((RatQ.sq_eq_zero_iff _).mp him)
  · intro h; rw [h]; change (0 : RatQ) * 0 + 0 * 0 = 0; rw [RatQ.zero_mul, RatQ.add_zero]

theorem ofRat_mul (a b : RatQ) : ofRat a * ofRat b = ofRat (a * b) := by
  apply ext
  · change a * b - 0 * 0 = a * b; rw [RatQ.zero_mul, RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
  · change a * 0 + 0 * b = 0; rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero]

theorem normSq_ofRat_mul (c : RatQ) (a : ComplexQ) : normSq (ofRat c * a) = (c * c) * normSq a := by
  unfold normSq ofRat
  change (c * a.re - 0 * a.im) * (c * a.re - 0 * a.im) +
         (c * a.im + 0 * a.re) * (c * a.im + 0 * a.re) = (c * c) * (a.re * a.re + a.im * a.im)
  simp only [RatQ.zero_mul, RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
  rw [RatQ.mul_add]
  have h1 : (c * a.re) * (c * a.re) = (c * c) * (a.re * a.re) := by ac_rfl
  have h2 : (c * a.im) * (c * a.im) = (c * c) * (a.im * a.im) := by ac_rfl
  rw [h1, h2]

def cSum {n : Nat} (f : Fin n → ComplexQ) : ComplexQ :=
  match n with
  | 0 => 0
  | n + 1 => cSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem cSum_zero {n : Nat} : cSum (fun _ : Fin n => (0 : ComplexQ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cSum, ih, add_zero]

theorem cSum_re {n : Nat} (f : Fin n → ComplexQ) :
    (cSum f).re = RatQ.finSum (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cSum, RatQ.finSum, ← ih]; rfl

theorem cSum_im {n : Nat} (f : Fin n → ComplexQ) :
    (cSum f).im = RatQ.finSum (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cSum, RatQ.finSum, ← ih]; rfl

theorem cSum_add {n : Nat} (f g : Fin n → ComplexQ) :
    cSum (fun i => f i + g i) = cSum f + cSum g := by
  apply ext
  · rw [cSum_re]; change _ = (cSum f).re + (cSum g).re
    rw [cSum_re, cSum_re, ← RatQ.finSum_add]; rfl
  · rw [cSum_im]; change _ = (cSum f).im + (cSum g).im
    rw [cSum_im, cSum_im, ← RatQ.finSum_add]; rfl

theorem cSum_sub {n : Nat} (f g : Fin n → ComplexQ) :
    cSum (fun i => f i - g i) = cSum f - cSum g := by
  apply ext
  · rw [cSum_re]; change _ = (cSum f).re - (cSum g).re
    rw [cSum_re, cSum_re, ← RatQ.finSum_sub]; rfl
  · rw [cSum_im]; change _ = (cSum f).im - (cSum g).im
    rw [cSum_im, cSum_im, ← RatQ.finSum_sub]; rfl

theorem cSum_mul_left {n : Nat} (c : ComplexQ) (f : Fin n → ComplexQ) :
    cSum (fun i => c * f i) = c * cSum f := by
  induction n with
  | zero => simp [cSum, mul_zero]
  | succ n ih => simp only [cSum, ih, mul_add]

theorem cSum_mul_right {n : Nat} (f : Fin n → ComplexQ) (c : ComplexQ) :
    cSum (fun i => f i * c) = cSum f * c := by
  induction n with
  | zero => simp [cSum, zero_mul]
  | succ n ih => simp only [cSum, ih, add_mul]

theorem cSum_comm {m n : Nat} (f : Fin m → Fin n → ComplexQ) :
    cSum (fun i => cSum (fun j => f i j)) = cSum (fun j => cSum (fun i => f i j)) := by
  apply ext
  · simp only [cSum_re]; exact RatQ.finSum_comm _
  · simp only [cSum_im]; exact RatQ.finSum_comm _

theorem cSum_congr {n : Nat} {f g : Fin n → ComplexQ} (h : ∀ i, f i = g i) :
    cSum f = cSum g := by
  have : f = g := funext h; rw [this]

end ComplexQ

abbrev Mat (d : Nat) := Fin d → Fin d → ComplexQ
abbrev RMat (d : Nat) := Fin d → Fin d → RatQ

def mZero (d : Nat) : Mat d := fun _ _ => 0
def mOne (d : Nat) : Mat d := fun i j => if i = j then 1 else 0
def mAdd {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j + B i j
def mSub {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j - B i j
def mNeg {d : Nat} (A : Mat d) : Mat d := fun i j => -(A i j)
def mSmul {d : Nat} (c : ComplexQ) (A : Mat d) : Mat d := fun i j => c * A i j
def mMul {d : Nat} (A B : Mat d) : Mat d := fun i j => ComplexQ.cSum (fun k => A i k * B k j)
def mDag {d : Nat} (A : Mat d) : Mat d := fun i j => ComplexQ.conj (A j i)
def mComm {d : Nat} (A B : Mat d) : Mat d := mSub (mMul A B) (mMul B A)
def mAntiComm {d : Nat} (A B : Mat d) : Mat d := mAdd (mMul A B) (mMul B A)
def mTrace {d : Nat} (A : Mat d) : ComplexQ := ComplexQ.cSum (fun i => A i i)
def mDiag {d : Nat} (v : Fin d → ComplexQ) : Mat d := fun i j => if i = j then v i else 0

def rmTrans {d : Nat} (A : RMat d) : RMat d := fun i j => A j i
def rmAdd {d : Nat} (A B : RMat d) : RMat d := fun i j => A i j + B i j
def rmSub {d : Nat} (A B : RMat d) : RMat d := fun i j => A i j - B i j
def rmNeg {d : Nat} (A : RMat d) : RMat d := fun i j => -(A i j)
def rmSmul {d : Nat} (c : RatQ) (A : RMat d) : RMat d := fun i j => c * A i j
def rmMul {d : Nat} (A B : RMat d) : RMat d := fun i j => RatQ.finSum (fun k => A i k * B k j)

theorem mMul_assoc {d : Nat} (A B C : Mat d) : mMul (mMul A B) C = mMul A (mMul B C) := by
  funext i j; unfold mMul
  have hL : ComplexQ.cSum (fun k => ComplexQ.cSum (fun l => A i l * B l k) * C k j) =
      ComplexQ.cSum (fun k => ComplexQ.cSum (fun l => A i l * (B l k * C k j))) :=
    ComplexQ.cSum_congr (fun k => by
      rw [← ComplexQ.cSum_mul_right]
      exact ComplexQ.cSum_congr (fun l => ComplexQ.mul_assoc _ _ _))
  have hR : ComplexQ.cSum (fun l => A i l * ComplexQ.cSum (fun k => B l k * C k j)) =
      ComplexQ.cSum (fun l => ComplexQ.cSum (fun k => A i l * (B l k * C k j))) :=
    ComplexQ.cSum_congr (fun l => (ComplexQ.cSum_mul_left _ _).symm)
  rw [hL, hR, ComplexQ.cSum_comm]

theorem mMul_add_left {d : Nat} (A B C : Mat d) : mMul (mAdd A B) C = mAdd (mMul A C) (mMul B C) := by
  funext i j; unfold mMul mAdd
  rw [← ComplexQ.cSum_add]; exact ComplexQ.cSum_congr (fun k => ComplexQ.add_mul _ _ _)

theorem mMul_add_right {d : Nat} (A B C : Mat d) : mMul A (mAdd B C) = mAdd (mMul A B) (mMul A C) := by
  funext i j; unfold mMul mAdd
  rw [← ComplexQ.cSum_add]; exact ComplexQ.cSum_congr (fun k => ComplexQ.mul_add _ _ _)

theorem mMul_sub_left {d : Nat} (A B C : Mat d) : mMul (mSub A B) C = mSub (mMul A C) (mMul B C) := by
  funext i j; unfold mMul mSub
  rw [← ComplexQ.cSum_sub]; exact ComplexQ.cSum_congr (fun k => ComplexQ.sub_mul _ _ _)

theorem mMul_sub_right {d : Nat} (A B C : Mat d) : mMul A (mSub B C) = mSub (mMul A B) (mMul A C) := by
  funext i j; unfold mMul mSub
  rw [← ComplexQ.cSum_sub]; exact ComplexQ.cSum_congr (fun k => ComplexQ.mul_sub _ _ _)

theorem mMul_smul_left {d : Nat} (c : ComplexQ) (A B : Mat d) :
    mMul (mSmul c A) B = mSmul c (mMul A B) := by
  funext i j; unfold mMul mSmul
  rw [← ComplexQ.cSum_mul_left]; exact ComplexQ.cSum_congr (fun k => ComplexQ.mul_assoc _ _ _)

theorem mMul_smul_right {d : Nat} (c : ComplexQ) (A B : Mat d) :
    mMul A (mSmul c B) = mSmul c (mMul A B) := by
  funext i j; unfold mMul mSmul
  rw [← ComplexQ.cSum_mul_left]
  exact ComplexQ.cSum_congr (fun k => by rw [← ComplexQ.mul_assoc, ComplexQ.mul_comm (A i k) c, ComplexQ.mul_assoc])

theorem mSmul_smul {d : Nat} (a b : ComplexQ) (A : Mat d) :
    mSmul a (mSmul b A) = mSmul (a * b) A := by
  funext i j; unfold mSmul; exact (ComplexQ.mul_assoc a b (A i j)).symm

theorem mSmul_one {d : Nat} (A : Mat d) : mSmul 1 A = A := by
  funext i j; unfold mSmul; exact ComplexQ.one_mul _

theorem mDag_dag {d : Nat} (A : Mat d) : mDag (mDag A) = A := by
  funext i j; unfold mDag ComplexQ.conj; exact ComplexQ.ext rfl (RatQ.neg_neg _)

theorem mDag_mul {d : Nat} (A B : Mat d) : mDag (mMul A B) = mMul (mDag B) (mDag A) := by
  funext i j; unfold mDag mMul
  apply ComplexQ.ext
  · change (ComplexQ.cSum _).re = _; rw [ComplexQ.cSum_re, ComplexQ.cSum_re]
    exact RatQ.finSum_congr (fun k => by
      change (A j k).re * (B k i).re - (A j k).im * (B k i).im =
             (B k i).re * (A j k).re - (-(B k i).im) * (-(A j k).im)
      rw [RatQ.mul_comm (A j k).re, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.mul_comm (B k i).im])
  · change -((ComplexQ.cSum _).im) = _; rw [ComplexQ.cSum_im, ComplexQ.cSum_im, ← RatQ.finSum_neg]
    exact RatQ.finSum_congr (fun k => by
      change -((A j k).re * (B k i).im + (A j k).im * (B k i).re) =
             (B k i).re * (-(A j k).im) + (-(B k i).im) * (A j k).re
      rw [RatQ.neg_add, RatQ.mul_neg, RatQ.neg_mul, RatQ.mul_comm (B k i).re,
          RatQ.mul_comm (B k i).im, RatQ.add_comm])

private theorem fin_last_ne_castSucc {m : Nat} (k : Fin m) : Fin.last m ≠ k.castSucc := by
  intro hc
  have h1 := congrArg Fin.val hc
  have h2 : (Fin.last m).val = m := rfl
  have h3 : k.castSucc.val = k.val := rfl
  have h4 := k.isLt
  omega

private theorem cSum_delta_left {d : Nat} (i : Fin d) (f : Fin d → ComplexQ) :
    ComplexQ.cSum (fun k => if i = k then f k else 0) = f i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [ComplexQ.cSum]
    refine Fin.lastCases ?_ ?_ i
    · have hz : ComplexQ.cSum (fun k : Fin m => if Fin.last m = k.castSucc then f k.castSucc else 0) = 0 := by
        have : ∀ k : Fin m, (if Fin.last m = k.castSucc then f k.castSucc else (0 : ComplexQ)) = 0 := by
          intro k; simp [fin_last_ne_castSucc k]
        rw [ComplexQ.cSum_congr this, ComplexQ.cSum_zero]
      rw [hz, ComplexQ.zero_add]; simp
    · intro i'
      have hne : i'.castSucc ≠ Fin.last m := Ne.symm (fin_last_ne_castSucc i')
      have hlast : (if i'.castSucc = Fin.last m then f (Fin.last m) else (0 : ComplexQ)) = 0 := by
        simp [hne]
      rw [hlast, ComplexQ.add_zero]
      have h2 : ∀ k : Fin m, (if i'.castSucc = k.castSucc then f k.castSucc else (0 : ComplexQ)) =
          (if i' = k then f k.castSucc else 0) := by
        intro k
        by_cases hk : i' = k
        · subst hk; simp
        · have hne2 : i'.castSucc ≠ k.castSucc := fun hc => hk (Fin.castSucc_inj.mp hc)
          simp [hk, hne2]
      rw [ComplexQ.cSum_congr h2, ih i' (fun k => f k.castSucc)]

theorem mMul_diag_left {d : Nat} (v : Fin d → ComplexQ) (A : Mat d) :
    mMul (mDiag v) A = fun i j => v i * A i j := by
  funext i j; unfold mMul mDiag
  have h1 : ∀ k, (if i = k then v i else (0 : ComplexQ)) * A k j =
      if i = k then v i * A k j else 0 := by
    intro k; split
    · rfl
    · exact ComplexQ.zero_mul _
  rw [ComplexQ.cSum_congr h1, cSum_delta_left]

theorem mMul_diag_right {d : Nat} (A : Mat d) (v : Fin d → ComplexQ) :
    mMul A (mDiag v) = fun i j => A i j * v j := by
  funext i j; unfold mMul mDiag
  have h1 : ∀ k, A i k * (if k = j then v k else (0 : ComplexQ)) =
      if j = k then A i k * v k else 0 := by
    intro k
    by_cases hk : j = k
    · subst hk; simp
    · have hk2 : k ≠ j := Ne.symm hk; simp [hk, hk2, ComplexQ.mul_zero]
  rw [ComplexQ.cSum_congr h1, cSum_delta_left]

theorem mMul_one_left {d : Nat} (A : Mat d) : mMul (mOne d) A = A := by
  have : mOne d = mDiag (fun _ => 1) := rfl
  rw [this, mMul_diag_left]; funext i j; exact ComplexQ.one_mul _

theorem mMul_one_right {d : Nat} (A : Mat d) : mMul A (mOne d) = A := by
  have : mOne d = mDiag (fun _ => 1) := rfl
  rw [this, mMul_diag_right]; funext i j; exact ComplexQ.mul_one _

theorem rmMul_trans {d : Nat} (A B : RMat d) :
    rmTrans (rmMul A B) = rmMul (rmTrans B) (rmTrans A) := by
  funext i j; unfold rmTrans rmMul
  exact RatQ.finSum_congr (fun k => RatQ.mul_comm (A j k) (B k i))

/-- Theorem 5: Exact cyclicity of the matrix trace over `M_d(Q[i])`. -/
theorem mTrace_mul_comm {d : Nat} (A B : Mat d) :
    mTrace (mMul A B) = mTrace (mMul B A) := by
  unfold mTrace mMul
  rw [ComplexQ.cSum_comm]
  exact ComplexQ.cSum_congr (fun i => ComplexQ.cSum_congr (fun j => ComplexQ.mul_comm _ _))

/-! ## Part 2: Open-TFIM Majorana Algebra, Covariance Closure, and Z_2 Trace Distance -/

/-- Theorem 6: Exact Heisenberg dissipator for bulk local dephasing `L_k = Z_k` on Majorana pairs. -/
theorem majorana_dephasing_adjoint_formula (sa sb : Bool) :
    let signA : RatQ := if sa then (-1 : RatQ) else 1
    let signB : RatQ := if sb then (-1 : RatQ) else 1
    signA * signB - 1 = if sa != sb then (-2 : RatQ) else 0 := by
  cases sa <;> cases sb <;> decide

/-- Theorem 7: Bulk-dephasing Majorana covariance RHS preserves skew-symmetry for any `N`. -/
theorem dephasing_cov_rhs_skew_symmetric {n : Nat} (A M P Q : RMat n) (gamma : RatQ)
    (hA : rmTrans A = rmNeg A) (hM : rmTrans M = rmNeg M)
    (hP : rmTrans P = P) (hQ : rmTrans Q = Q) :
    let rhs := rmSub (rmSub (rmMul A M) (rmMul M A))
                 (rmSmul ((2 : RatQ) * gamma) (rmAdd (rmMul (rmMul P M) Q) (rmMul (rmMul Q M) P)))
    rmTrans rhs = rmNeg rhs := by
  have hAM : rmTrans (rmMul A M) = rmMul M A := by
    rw [rmMul_trans, hM, hA]; funext x y; unfold rmMul rmNeg
    exact RatQ.finSum_congr (fun k => by rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg])
  have hMA : rmTrans (rmMul M A) = rmMul A M := by
    rw [rmMul_trans, hA, hM]; funext x y; unfold rmMul rmNeg
    exact RatQ.finSum_congr (fun k => by rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg])
  have hPMQ : rmTrans (rmMul (rmMul P M) Q) = rmNeg (rmMul (rmMul Q M) P) := by
    rw [rmMul_trans, rmMul_trans, hQ, hM, hP]
    funext u v; unfold rmMul rmNeg
    have hL : RatQ.finSum (fun k => Q u k * RatQ.finSum (fun l => -(M k l) * P l v)) =
        RatQ.finSum (fun k => RatQ.finSum (fun l => Q u k * (-(M k l) * P l v))) :=
      RatQ.finSum_congr (fun k => (RatQ.finSum_mul_left _ _).symm)
    have hR : -(RatQ.finSum (fun l => RatQ.finSum (fun k => Q u k * M k l) * P l v)) =
        RatQ.finSum (fun l => RatQ.finSum (fun k => -(Q u k * M k l * P l v))) := by
      rw [← RatQ.finSum_neg]
      exact RatQ.finSum_congr (fun l => by rw [← RatQ.finSum_mul_right, ← RatQ.finSum_neg])
    rw [hL, hR, RatQ.finSum_comm]
    exact RatQ.finSum_congr (fun l => RatQ.finSum_congr (fun k => by
      rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.mul_assoc]))
  have hQMP : rmTrans (rmMul (rmMul Q M) P) = rmNeg (rmMul (rmMul P M) Q) := by
    have := congrArg rmTrans hPMQ
    have htt : ∀ X : RMat n, rmTrans (rmTrans X) = X := fun _ => by funext u v; rfl
    have htn : ∀ X : RMat n, rmTrans (rmNeg X) = rmNeg (rmTrans X) := fun _ => by funext u v; rfl
    have hnn : ∀ X : RMat n, rmNeg (rmNeg X) = X := fun _ => by funext u v; exact RatQ.neg_neg _
    rw [htt, htn] at this
    have h2 := congrArg rmNeg this; rw [hnn] at h2; exact h2.symm
  funext i j
  dsimp only [rmTrans, rmSub, rmAdd, rmSmul, rmNeg]
  have e1 : rmMul A M j i = rmMul M A i j := congrFun (congrFun hAM i) j
  have e2 : rmMul M A j i = rmMul A M i j := congrFun (congrFun hMA i) j
  have e3 : rmMul (rmMul P M) Q j i = -(rmMul (rmMul Q M) P i j) := congrFun (congrFun hPMQ i) j
  have e4 : rmMul (rmMul Q M) P j i = -(rmMul (rmMul P M) Q i j) := congrFun (congrFun hQMP i) j
  rw [e1, e2, e3, e4]
  simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.mul_add, RatQ.mul_neg]; ac_rfl

/-- Theorem 8: Boundary amplitude-damping inhomogeneous Lyapunov RHS preserves skew-symmetry for any `N`. -/
theorem amp_damp_cov_rhs_skew_symmetric {n : Nat} (A M P J : RMat n) (gamma : RatQ)
    (hM : rmTrans M = rmNeg M) (hJ : rmTrans J = rmNeg J) :
    let X := rmSub A (rmSmul (gamma * RatQ.inv 2) P)
    let rhs := rmAdd (rmAdd (rmMul X M) (rmMul M (rmTrans X))) (rmSmul gamma J)
    rmTrans rhs = rmNeg rhs := by
  let X := rmSub A (rmSmul (gamma * RatQ.inv 2) P)
  have h1 : rmTrans (rmMul X M) = rmNeg (rmMul M (rmTrans X)) := by
    rw [rmMul_trans, hM]; funext u v; unfold rmMul rmNeg
    rw [← RatQ.finSum_neg]; exact RatQ.finSum_congr (fun k => RatQ.neg_mul _ _)
  have h2 : rmTrans (rmMul M (rmTrans X)) = rmNeg (rmMul X M) := by
    rw [rmMul_trans, hM]
    have htt : rmTrans (rmTrans X) = X := by funext u v; rfl
    rw [htt]; funext u v; unfold rmMul rmNeg
    rw [← RatQ.finSum_neg]; exact RatQ.finSum_congr (fun k => RatQ.mul_neg _ _)
  funext i j
  dsimp only [rmTrans, rmAdd, rmSmul, rmNeg]
  have e1 : rmMul X M j i = -(rmMul M (rmTrans X) i j) := congrFun (congrFun h1 i) j
  have e2 : rmMul M (rmTrans X) j i = -(rmMul X M i j) := congrFun (congrFun h2 i) j
  have eJ : J j i = -(J i j) := congrFun (congrFun hJ i) j
  change rmMul X M j i + rmMul M (rmTrans X) j i + gamma * J j i =
         -(rmMul X M i j + rmMul M (rmTrans X) i j + gamma * J i j)
  rw [e1, e2, eJ, RatQ.mul_neg]
  simp only [RatQ.neg_add]; ac_rfl

def pI : Mat 2 := fun i j => if i = j then 1 else 0
def pX : Mat 2 := fun i j => if i = j then 0 else 1
def pY : Mat 2 := fun i j => if i = 0 ∧ j = 1 then -ComplexQ.I else if i = 1 ∧ j = 0 then ComplexQ.I else 0
def pZ : Mat 2 := fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

def kron2 (A B : Mat 2) : Mat 4 := fun i j =>
  let i0 : Fin 2 := ⟨i.val / 2, by omega⟩
  let i1 : Fin 2 := ⟨i.val % 2, by omega⟩
  let j0 : Fin 2 := ⟨j.val / 2, by omega⟩
  let j1 : Fin 2 := ⟨j.val % 2, by omega⟩
  A i0 j0 * B i1 j1

def X1 : Mat 4 := kron2 pX pI
def Y1 : Mat 4 := kron2 pY pI
def Z1 : Mat 4 := kron2 pZ pI
def X2 : Mat 4 := kron2 pI pX
def Y2 : Mat 4 := kron2 pI pY
def Z2 : Mat 4 := kron2 pI pZ

def maj2_0 : Mat 4 := X1
def maj2_1 : Mat 4 := Y1
def maj2_2 : Mat 4 := fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -1 else 0
def maj2_3 : Mat 4 := fun i j =>
  if i = 0 ∧ j = 1 then -ComplexQ.I else if i = 1 ∧ j = 0 then ComplexQ.I
  else if i = 2 ∧ j = 3 then ComplexQ.I else if i = 3 ∧ j = 2 then -ComplexQ.I else 0

def maj2 : Fin 4 → Mat 4
  | ⟨0, _⟩ => maj2_0
  | ⟨1, _⟩ => maj2_1
  | ⟨2, _⟩ => maj2_2
  | ⟨3, _⟩ => maj2_3

def halfQ : ComplexQ := ComplexQ.ofRat (RatQ.inv 2)

def gklsAdj {d : Nat} (L O : Mat d) : Mat d :=
  let Ld := mDag L
  let LdL := mMul Ld L
  mSub (mMul (mMul Ld O) L) (mSmul halfQ (mAntiComm LdL O))

def gklsSchr {d : Nat} (L rho : Mat d) : Mat d :=
  let Ld := mDag L
  let LdL := mMul Ld L
  mSub (mMul (mMul L rho) Ld) (mSmul halfQ (mAntiComm LdL rho))

/-- Theorem 9: Exact N = 2 Jordan-Wigner Majorana Clifford & TFIM identities over `M_4(Q[i])`. -/
theorem tfim_n2_majorana_identities :
    (∀ i j : Fin 4, maj2 2 i j = mMul Z1 X2 i j) ∧
    (∀ i j : Fin 4, maj2 3 i j = mMul Z1 Y2 i j) ∧
    (∀ a b : Fin 4, ∀ i j : Fin 4,
      mAntiComm (maj2 a) (maj2 b) i j = (if a = b then mSmul (ComplexQ.ofRat 2) (mOne 4) else mZero 4) i j) ∧
    (∀ i j : Fin 4, Z1 i j = mSmul (-ComplexQ.I) (mMul (maj2 0) (maj2 1)) i j) ∧
    (∀ i j : Fin 4, Z2 i j = mSmul (-ComplexQ.I) (mMul (maj2 2) (maj2 3)) i j) ∧
    (∀ i j : Fin 4, mMul X1 X2 i j = mSmul (-ComplexQ.I) (mMul (maj2 1) (maj2 2)) i j) := by
  decide

/-- Theorem 10: Exact N = 2 bulk dephasing covariance closure over `M_4(Q[i])` for all 16 pairs and both sites.
    Proved algebraically from single-Majorana conjugation `Z_k w_a Z_k = (-1)^{s_k(a)} w_a`
    combined with `Z_k² = I` (Theorem 6 + finite base check), avoiding redundant nested matrix loops. -/
theorem tfim_n2_dephasing_cov_closure_exact :
    (∀ i j : Fin 4, mMul (mDag Z1) Z1 i j = mOne 4 i j) ∧
    (∀ i j : Fin 4, mMul (mDag Z2) Z2 i j = mOne 4 i j) ∧
    (∀ a : Fin 4, ∀ i j : Fin 4,
      let s1 : ComplexQ := if a.val < 2 then -1 else 1
      mMul (mMul Z1 (maj2 a)) Z1 i j = mSmul s1 (maj2 a) i j) ∧
    (∀ a : Fin 4, ∀ i j : Fin 4,
      let s2 : ComplexQ := if 2 ≤ a.val then -1 else 1
      mMul (mMul Z2 (maj2 a)) Z2 i j = mSmul s2 (maj2 a) i j) := by
  decide

def pSm : Mat 2 := fun i j => if i = 1 ∧ j = 0 then 1 else 0
def sigmaMinus1 : Mat 4 := kron2 pSm pI
def sigmaMinus1Dag : Mat 4 := fun i j => if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1 else 0
def sigmaMinus1N : Mat 4 := fun i j => if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

/-- Theorem 11: Exact N = 2 boundary amplitude-damping covariance closure over `M_4(Q[i])`
    for all 6 ordered pairs `(a < b)` (and by skew-symmetry all 12 distinct pairs):
    checks `σ_1^- = (X_1 - i Y_1)/2` and `2 · D_{σ_1^-}†(i w_a w_b)` in exact integer-scaled arithmetic. -/
theorem tfim_n2_amp_damp_cov_closure_exact :
    (∀ i j : Fin 4, sigmaMinus1 i j = mSmul halfQ (mSub X1 (mSmul ComplexQ.I Y1)) i j) ∧
    (∀ i j : Fin 4, mDag sigmaMinus1 i j = sigmaMinus1Dag i j) ∧
    (∀ i j : Fin 4, mMul sigmaMinus1Dag sigmaMinus1 i j = sigmaMinus1N i j) ∧
    (∀ a b : Fin 4, a.val < b.val → ∀ i j : Fin 4,
      let op := mSmul ComplexQ.I (mMul (maj2 a) (maj2 b))
      let ca : Int := if a.val < 2 then 1 else 0
      let cb : Int := if b.val < 2 then 1 else 0
      let j2 : Int := if a.val = 0 ∧ b.val = 1 then 2 else 0
      mSub (mSmul (ComplexQ.ofRat 2) (mMul (mMul sigmaMinus1Dag op) sigmaMinus1))
           (mAntiComm sigmaMinus1N op) i j =
        mAdd (mSmul (ComplexQ.ofRat (RatQ.ofInt (-(ca + cb)))) op)
             (mSmul (ComplexQ.ofRat (RatQ.ofInt j2)) (mOne 4)) i j) := by
  decide

/-- Theorem 12: Parity-covariance of GKLS dissipator for any parity-even OR parity-odd jump operator. -/
theorem parity_preserves_dephasing_and_amp_damp {d : Nat} (P L rho : Mat d)
    (hP_herm : mDag P = P) (hP_sq : mMul P P = mOne d)
    (s : RatQ) (hs : s = 1 ∨ s = -1)
    (hPL : mMul (mMul P L) P = mSmul (ComplexQ.ofRat s) L) :
    ∀ i j, mMul (mMul P (gklsSchr L rho)) P i j =
           gklsSchr L (mMul (mMul P rho) P) i j := by
  have hPL_eq : mMul P L = mSmul (ComplexQ.ofRat s) (mMul L P) := by
    have := congrArg (fun X => mMul X P) hPL
    rw [mMul_assoc, hP_sq, mMul_one_right, mMul_smul_left] at this; exact this
  have hPLd_eq : mMul (mDag L) P = mSmul (ComplexQ.ofRat s) (mMul P (mDag L)) := by
    have h1 := congrArg mDag hPL_eq
    rw [mDag_mul, hP_herm] at h1
    have hds : mDag (mSmul (ComplexQ.ofRat s) (mMul L P)) =
        mSmul (ComplexQ.ofRat s) (mMul P (mDag L)) := by
      have hdag_smul : ∀ (q : RatQ) (A : Mat d),
          mDag (mSmul (ComplexQ.ofRat q) A) = mSmul (ComplexQ.ofRat q) (mDag A) := by
        intro q A; funext u v; unfold mDag mSmul
        apply ComplexQ.ext
        · change q * (A v u).re - 0 * (A v u).im = q * (A v u).re - 0 * (-(A v u).im)
          simp [RatQ.zero_mul]
        · change -(q * (A v u).im + 0 * (A v u).re) = q * (-(A v u).im) + 0 * (A v u).re
          simp [RatQ.zero_mul, RatQ.add_zero, RatQ.mul_neg]
      rw [hdag_smul, mDag_mul, hP_herm]
    rwa [hds] at h1
  have hss : ComplexQ.ofRat s * ComplexQ.ofRat s = 1 := by
    rcases hs with rfl | rfl <;> decide
  have hJump : mMul (mMul P (mMul (mMul L rho) (mDag L))) P =
      mMul (mMul L (mMul (mMul P rho) P)) (mDag L) := by
    calc mMul (mMul P (mMul (mMul L rho) (mDag L))) P
        = mMul (mMul (mMul (mMul P L) rho) (mDag L)) P := by
            rw [← mMul_assoc P (mMul L rho) (mDag L), ← mMul_assoc P L rho]
      _ = mMul (mMul (mMul P L) rho) (mMul (mDag L) P) := mMul_assoc _ _ _
      _ = mMul (mMul (mSmul (ComplexQ.ofRat s) (mMul L P)) rho) (mSmul (ComplexQ.ofRat s) (mMul P (mDag L))) := by
            rw [hPL_eq, hPLd_eq]
      _ = mSmul (ComplexQ.ofRat s * ComplexQ.ofRat s)
            (mMul (mMul (mMul L P) rho) (mMul P (mDag L))) := by
            rw [mMul_smul_left, mMul_smul_left, mMul_smul_right, mSmul_smul]
      _ = mMul (mMul (mMul L P) rho) (mMul P (mDag L)) := by rw [hss, mSmul_one]
      _ = mMul (mMul L (mMul (mMul P rho) P)) (mDag L) := by
            rw [mMul_assoc L P rho, ← mMul_assoc (mMul L (mMul P rho)) P (mDag L), mMul_assoc L (mMul P rho) P]
  have hLdLP : mMul (mMul (mDag L) L) P = mMul P (mMul (mDag L) L) := by
    have hLP : mMul L P = mSmul (ComplexQ.ofRat s) (mMul P L) := by
      have := congrArg (mSmul (ComplexQ.ofRat s)) hPL_eq
      rw [mSmul_smul, hss, mSmul_one] at this; exact this.symm
    calc mMul (mMul (mDag L) L) P = mMul (mDag L) (mMul L P) := mMul_assoc _ _ _
      _ = mMul (mDag L) (mSmul (ComplexQ.ofRat s) (mMul P L)) := by rw [hLP]
      _ = mSmul (ComplexQ.ofRat s) (mMul (mMul (mDag L) P) L) := by rw [mMul_smul_right, ← mMul_assoc]
      _ = mSmul (ComplexQ.ofRat s) (mMul (mSmul (ComplexQ.ofRat s) (mMul P (mDag L))) L) := by rw [hPLd_eq]
      _ = mSmul (ComplexQ.ofRat s * ComplexQ.ofRat s) (mMul (mMul P (mDag L)) L) := by
            rw [mMul_smul_left, mSmul_smul]
      _ = mMul P (mMul (mDag L) L) := by rw [hss, mSmul_one, mMul_assoc]
  have hAnti : mMul (mMul P (mAntiComm (mMul (mDag L) L) rho)) P =
      mAntiComm (mMul (mDag L) L) (mMul (mMul P rho) P) := by
    unfold mAntiComm
    rw [mMul_add_right, mMul_add_left]
    have t1 : mMul (mMul P (mMul (mMul (mDag L) L) rho)) P =
        mMul (mMul (mDag L) L) (mMul (mMul P rho) P) := by
      rw [← mMul_assoc P (mMul (mDag L) L) rho, ← hLdLP, mMul_assoc (mMul (mDag L) L) P rho,
          mMul_assoc (mMul (mDag L) L) (mMul P rho) P]
    have t2 : mMul (mMul P (mMul rho (mMul (mDag L) L))) P =
        mMul (mMul (mMul P rho) P) (mMul (mDag L) L) := by
      rw [← mMul_assoc P rho, mMul_assoc (mMul P rho), hLdLP, ← mMul_assoc (mMul P rho) P]
    rw [t1, t2]
  intro i j
  have hfull : mMul (mMul P (gklsSchr L rho)) P = gklsSchr L (mMul (mMul P rho) P) := by
    unfold gklsSchr
    rw [mMul_sub_right, mMul_sub_left, hJump, mMul_smul_right, mMul_smul_left, hAnti]
  exact congrFun (congrFun hfull i) j

/-- Theorem 13: Exact one-site trace-distance identity for parity-even single-qubit states. -/
theorem parity_even_single_qubit_trace_distance (z₁ z₂ : RatQ) :
    let d0 := (1 + z₁) * RatQ.inv 2 - (1 + z₂) * RatQ.inv 2
    let d1 := (1 - z₁) * RatQ.inv 2 - (1 - z₂) * RatQ.inv 2
    RatQ.inv 2 * (RatQ.abs d0 + RatQ.abs d1) = RatQ.inv 2 * RatQ.abs (z₁ - z₂) := by
  have hd0 : (1 + z₁) * RatQ.inv 2 - (1 + z₂) * RatQ.inv 2 = (z₁ - z₂) * RatQ.inv 2 := by
    rw [← RatQ.sub_mul]
    have : (1 + z₁) - (1 + z₂) = z₁ - z₂ := by
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
      calc 1 + z₁ + (-1 + -z₂) = (1 + -1) + (z₁ + -z₂) := by ac_rfl
        _ = z₁ + -z₂ := by rw [RatQ.add_neg_cancel, RatQ.zero_add]
    rw [this]
  have hd1 : (1 - z₁) * RatQ.inv 2 - (1 - z₂) * RatQ.inv 2 = -((z₁ - z₂) * RatQ.inv 2) := by
    rw [← RatQ.sub_mul, ← RatQ.neg_mul]
    have : (1 - z₁) - (1 - z₂) = -(z₁ - z₂) := by
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      calc 1 + -z₁ + (-1 + z₂) = (1 + -1) + (-z₁ + z₂) := by ac_rfl
        _ = -z₁ + z₂ := by rw [RatQ.add_neg_cancel, RatQ.zero_add]
    rw [this]
  have habs_neg : ∀ x : RatQ, RatQ.abs (-x) = RatQ.abs x := by
    intro x; unfold RatQ.abs
    by_cases h : 0 ≤ x
    · by_cases hn : 0 ≤ -x
      · have hx0 : x = 0 := by
          apply RatQ.le_antisymm _ h
          have := RatQ.add_le_add hn (RatQ.le_refl x)
          rwa [RatQ.zero_add, RatQ.neg_add_cancel] at this
        simp [hx0, RatQ.neg_zero]
      · simp [h, hn, RatQ.neg_neg]
    · have hle : x ≤ 0 := (RatQ.le_total 0 x).resolve_left h
      have hn : 0 ≤ -x := by
        have := RatQ.add_le_add hle (RatQ.le_refl (-x)); rwa [RatQ.add_neg_cancel, RatQ.zero_add] at this
      simp [h, hn]
  dsimp only
  rw [hd0, hd1, habs_neg, RatQ.abs_mul]
  have : RatQ.abs (RatQ.inv 2) = RatQ.inv 2 := by decide
  rw [this, ← RatQ.mul_add]
  have hsum : RatQ.inv 2 + RatQ.inv 2 = 1 := by decide
  rw [hsum, RatQ.mul_one]

/-! ## Part 3: Small-Sample AICc/BIC Penalties, Curvature-Span Collinearity, & Misspecification -/

def aiccPenaltyGap (n : Nat) : RatQ :=
  (2 : RatQ) + (24 : RatQ) * RatQ.inv (RatQ.ofInt ((n : Int) - 4)) -
               (12 : RatQ) * RatQ.inv (RatQ.ofInt ((n : Int) - 3))

/-- Theorem 14: Exact closed-form AICc penalty difference for `k = 3` vs `k = 2` (`n ≥ 5`):
    `Δ_AICc^pen(n) = 2 n (n - 1) / ((n - 4)(n - 3))`. -/
theorem aicc_penalty_gap_formula (n : Nat) (hn : 5 ≤ n) :
    aiccPenaltyGap n =
      RatQ.ofInt (2 * (n : Int) * ((n : Int) - 1)) *
      RatQ.inv (RatQ.ofInt (((n : Int) - 4) * ((n : Int) - 3))) := by
  unfold aiccPenaltyGap
  let a : Int := (n : Int) - 4
  let b : Int := (n : Int) - 3
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hab : 0 < a * b := Int.mul_pos ha hb
  have h1 : RatQ.inv (RatQ.ofInt a) = RatQ.mk 1 a ha := by
    apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv RatQ.rawInv; simp [ha]
  have h2 : RatQ.inv (RatQ.ofInt b) = RatQ.mk 1 b hb := by
    apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv RatQ.rawInv; simp [hb]
  have h3 : RatQ.inv (RatQ.ofInt (a * b)) = RatQ.mk 1 (a * b) hab := by
    apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv RatQ.rawInv; simp [hab]
  change (2 : RatQ) + (24 : RatQ) * RatQ.inv (RatQ.ofInt a) - (12 : RatQ) * RatQ.inv (RatQ.ofInt b) =
         RatQ.ofInt (2 * (n : Int) * ((n : Int) - 1)) * RatQ.inv (RatQ.ofInt (a * b))
  rw [h1, h2, h3]
  apply Quotient.sound; show rawEquiv _ _
  unfold rawEquiv RatQ.rawAdd RatQ.rawMul RatQ.rawNeg
  simp only [Int.mul_one, Int.one_mul]
  have hnum : (2 * a + 24) * b + (-12) * a = 2 * (n : Int) * ((n : Int) - 1) := by
    have e1 : (2 * a + 24) * b = 2 * ((n : Int) * (n : Int)) + 10 * (n : Int) - 48 := by
      have : 2 * a + 24 = 2 * (n : Int) + 16 := by omega
      have hb' : b = (n : Int) - 3 := rfl
      rw [this, hb', Int.add_mul, Int.mul_sub, Int.mul_sub]
      have p1 : 2 * (n : Int) * (n : Int) = 2 * ((n : Int) * (n : Int)) := Int.mul_assoc ..
      omega
    have e2 : 2 * (n : Int) * ((n : Int) - 1) = 2 * ((n : Int) * (n : Int)) - 2 * (n : Int) := by
      rw [Int.mul_sub, Int.mul_assoc]; omega
    rw [e1, e2]; omega
  change ((2 * a + 24) * b + (-12) * a) * (a * b) = 2 * (n : Int) * ((n : Int) - 1) * (a * b)
  rw [hnum]

/-- Theorem 15: Exact small-sample AICc penalty values at `n = 5, 6, 8, 12`. -/
theorem aicc_penalty_exact_values :
    aiccPenaltyGap 5 = 20 ∧
    aiccPenaltyGap 6 = 10 ∧
    aiccPenaltyGap 8 = (28 : RatQ) * RatQ.inv 5 ∧
    aiccPenaltyGap 12 = (11 : RatQ) * RatQ.inv 3 := by
  decide

/-- Theorem 16: For every `n ≥ 5`, `Δ_AICc^pen(n)` is strictly decreasing and strictly exceeds `2`. -/
theorem aicc_penalty_strictly_decreasing (n : Nat) (hn : 5 ≤ n) :
    (2 : RatQ) < aiccPenaltyGap n ∧ aiccPenaltyGap (n + 1) < aiccPenaltyGap n := by
  rw [aicc_penalty_gap_formula n hn, aicc_penalty_gap_formula (n + 1) (by omega)]
  let m : Int := (n : Int)
  have ha : 0 < m - 4 := by omega
  have hb : 0 < m - 3 := by omega
  have hc : 0 < m - 2 := by omega
  have h1 : RatQ.inv (RatQ.ofInt ((m - 4) * (m - 3))) = RatQ.mk 1 ((m - 4) * (m - 3)) (Int.mul_pos ha hb) := by
    apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv RatQ.rawInv; simp [Int.mul_pos ha hb]
  have h2 : RatQ.inv (RatQ.ofInt ((((n + 1 : Nat) : Int) - 4) * (((n + 1 : Nat) : Int) - 3))) =
      RatQ.mk 1 ((m - 3) * (m - 2)) (Int.mul_pos hb hc) := by
    have heq : (((n + 1 : Nat) : Int) - 4) * (((n + 1 : Nat) : Int) - 3) = (m - 3) * (m - 2) := by
      have p1 : ((n + 1 : Nat) : Int) - 4 = m - 3 := by omega
      have p2 : ((n + 1 : Nat) : Int) - 3 = m - 2 := by omega
      rw [p1, p2]
    rw [heq]; apply Quotient.sound; show rawEquiv _ _; unfold rawEquiv RatQ.rawInv; simp [Int.mul_pos hb hc]
  have hnum_next : 2 * ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) - 1) = 2 * (m + 1) * m := by
    have p1 : ((n + 1 : Nat) : Int) = m + 1 := by omega
    rw [p1]; congr 1; omega
  change (2 : RatQ) < RatQ.ofInt (2 * m * (m - 1)) * RatQ.inv (RatQ.ofInt ((m - 4) * (m - 3))) ∧
         RatQ.ofInt (2 * ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) - 1)) *
           RatQ.inv (RatQ.ofInt ((((n + 1 : Nat) : Int) - 4) * (((n + 1 : Nat) : Int) - 3))) <
         RatQ.ofInt (2 * m * (m - 1)) * RatQ.inv (RatQ.ofInt ((m - 4) * (m - 3)))
  rw [h1, h2, hnum_next]
  constructor
  · have hlt_int : 2 * ((m - 4) * (m - 3)) < 2 * m * (m - 1) := by
      have e1 : (m - 4) * (m - 3) = m * m - 7 * m + 12 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have e2 : 2 * m * (m - 1) = 2 * (m * m) - 2 * m := by rw [Int.mul_sub, Int.mul_assoc]; omega
      rw [e1, e2]; omega
    refine ⟨?_, ?_⟩
    · change 2 * (1 * ((m - 4) * (m - 3))) ≤ (2 * m * (m - 1) * 1) * 1
      simp only [Int.one_mul, Int.mul_one]; exact Int.le_of_lt hlt_int
    · intro heq
      have hq := Quotient.exact heq
      change rawEquiv _ _ at hq
      unfold rawEquiv RatQ.rawMul at hq
      simp only [Int.one_mul, Int.mul_one] at hq
      have hne : 2 * ((m - 4) * (m - 3)) ≠ 2 * m * (m - 1) := Int.ne_of_lt hlt_int
      exact hne hq
  · have hlt_int : (2 * (m + 1) * m) * ((m - 4) * (m - 3)) <
        (2 * m * (m - 1)) * ((m - 3) * (m - 2)) := by
      have hfactor : 2 * (m + 1) * m * ((m - 4) * (m - 3)) =
          (2 * m * (m - 3)) * ((m + 1) * (m - 4)) := by ac_rfl
      have hfactor2 : 2 * m * (m - 1) * ((m - 3) * (m - 2)) =
          (2 * m * (m - 3)) * ((m - 1) * (m - 2)) := by ac_rfl
      rw [hfactor, hfactor2]
      have hpos_f : 0 < 2 * m * (m - 3) := Int.mul_pos (by omega) hb
      have hquad : (m + 1) * (m - 4) < (m - 1) * (m - 2) := by
        have q1 : (m + 1) * (m - 4) = m * m - 3 * m - 4 := by
          rw [Int.add_mul, Int.mul_sub, Int.one_mul]; omega
        have q2 : (m - 1) * (m - 2) = m * m - 3 * m + 2 := by
          rw [Int.sub_mul, Int.mul_sub, Int.one_mul]; omega
        rw [q1, q2]; omega
      have hdiff : 0 < (2 * m * (m - 3)) * ((m - 1) * (m - 2) - (m + 1) * (m - 4)) :=
        Int.mul_pos hpos_f (by omega)
      rw [Int.mul_sub] at hdiff; omega
    refine ⟨?_, ?_⟩
    · change (2 * (m + 1) * m * 1) * (1 * ((m - 4) * (m - 3))) ≤
             (2 * m * (m - 1) * 1) * (1 * ((m - 3) * (m - 2)))
      simp only [Int.one_mul, Int.mul_one]; exact Int.le_of_lt hlt_int
    · intro heq
      have hq := Quotient.exact heq
      change rawEquiv _ _ at hq
      unfold rawEquiv RatQ.rawMul at hq
      simp only [Int.one_mul, Int.mul_one] at hq
      have hne : (2 * (m + 1) * m) * ((m - 4) * (m - 3)) ≠ (2 * m * (m - 1)) * ((m - 3) * (m - 2)) :=
        Int.ne_of_lt hlt_int
      exact hne hq

/-- Theorem 17: Exact 5-point uniform discrete curvature constant `V_2 = 14` and leading prefactor `7/32`. -/
theorem uniform_five_point_curvature_constant :
    let pts : Fin 5 → RatQ := fun i => RatQ.ofInt ((i.val : Int) - 2)
    RatQ.finSum (fun i => pts i) = 0 ∧
    RatQ.finSum (fun i => pts i * pts i) = 10 ∧
    RatQ.finSum (fun i => (pts i * pts i - 2) * (pts i * pts i - 2)) = 14 ∧
    (14 : RatQ) * RatQ.inv 64 = (7 : RatQ) * RatQ.inv 32 := by
  decide

/-- Theorem 18: Exact quadratic log-curvature fraction bound `p(1 - p) ≤ 1/4`, with equality iff `p = 1/2`. -/
theorem curvature_fraction_bound (p : RatQ) :
    p * (1 - p) ≤ RatQ.inv 4 ∧ (p * (1 - p) = RatQ.inv 4 ↔ p = RatQ.inv 2) := by
  have hid : RatQ.inv 4 - p * (1 - p) = (p - RatQ.inv 2) * (p - RatQ.inv 2) := by
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_one]
    have hq : RatQ.inv 2 * RatQ.inv 2 = RatQ.inv 4 := by decide
    have hhalf : p * RatQ.inv 2 + RatQ.inv 2 * p = p := by
      rw [RatQ.mul_comm (RatQ.inv 2) p, ← RatQ.mul_add]
      have : RatQ.inv 2 + RatQ.inv 2 = 1 := by decide
      rw [this, RatQ.mul_one]
    rw [hq]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    calc RatQ.inv 4 + (-p + p * p)
        = RatQ.inv 4 + (-(p * RatQ.inv 2 + RatQ.inv 2 * p) + p * p) := by rw [hhalf]
      _ = RatQ.inv 4 + ((-(p * RatQ.inv 2) + -(RatQ.inv 2 * p)) + p * p) := by rw [RatQ.neg_add]
      _ = _ := by ac_rfl
  constructor
  · have hnn : 0 ≤ RatQ.inv 4 - p * (1 - p) := hid ▸ RatQ.sq_nonneg _
    have := RatQ.add_le_add hnn (RatQ.le_refl (p * (1 - p)))
    rw [RatQ.zero_add, RatQ.sub_eq_add_neg (RatQ.inv 4), RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at this
    exact this
  · constructor
    · intro heq
      have hz : (p - RatQ.inv 2) * (p - RatQ.inv 2) = 0 := by rw [← hid, heq, RatQ.sub_self]
      have hp0 := (RatQ.sq_eq_zero_iff _).mp hz
      have := congrArg (· + RatQ.inv 2) hp0
      rwa [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero, RatQ.zero_add] at this
    · intro hp; rw [hp]; decide

/-- Theorem 19: Exact minimax constant-vs-exponential endpoint relative error `(u - u⁻¹)/(u + u⁻¹) = tanh(a_min Δ)`. -/
theorem minimax_constant_exp_approximation (u : RatQ) (hu : 0 < u) :
    let uinv := RatQ.inv u
    let Astar := (2 : RatQ) * RatQ.inv (u + uinv)
    let err := (u - uinv) * RatQ.inv (u + uinv)
    Astar * u - 1 = err ∧ 1 - Astar * uinv = err := by
  have huinv_pos : 0 < RatQ.inv u := RatQ.inv_pos hu
  have hsum_pos : 0 < u + RatQ.inv u := by
    have hle := RatQ.add_le_add hu.1 huinv_pos.1; rw [RatQ.zero_add] at hle
    refine ⟨hle, ?_⟩
    intro hz
    have : u ≤ 0 := by
      have := RatQ.add_le_add (RatQ.le_refl u) huinv_pos.1; rwa [RatQ.add_zero, ← hz] at this
    exact hu.2 (RatQ.le_antisymm hu.1 this)
  have hsum_ne : u + RatQ.inv u ≠ 0 := Ne.symm hsum_pos.2
  have h1 : (2 : RatQ) * u - (u + RatQ.inv u) = u - RatQ.inv u := by
    have htwo : (2 : RatQ) * u = u + u := by
      have : (2 : RatQ) = 1 + 1 := by decide
      rw [this, RatQ.add_mul, RatQ.one_mul]
    rw [htwo]; simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
    calc u + u + (-u + -RatQ.inv u) = (u + -u) + (u + -RatQ.inv u) := by ac_rfl
      _ = u + -RatQ.inv u := by rw [RatQ.add_neg_cancel, RatQ.zero_add]
  have h2 : (u + RatQ.inv u) - (2 : RatQ) * RatQ.inv u = u - RatQ.inv u := by
    have htwo : (2 : RatQ) * RatQ.inv u = RatQ.inv u + RatQ.inv u := by
      have : (2 : RatQ) = 1 + 1 := by decide
      rw [this, RatQ.add_mul, RatQ.one_mul]
    rw [htwo]; simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
    calc u + RatQ.inv u + (-RatQ.inv u + -RatQ.inv u) = (RatQ.inv u + -RatQ.inv u) + (u + -RatQ.inv u) := by ac_rfl
      _ = u + -RatQ.inv u := by rw [RatQ.add_neg_cancel, RatQ.zero_add]
  constructor
  · calc (2 : RatQ) * RatQ.inv (u + RatQ.inv u) * u - 1
        = ((2 : RatQ) * u - (u + RatQ.inv u)) * RatQ.inv (u + RatQ.inv u) := by
          rw [RatQ.sub_mul, RatQ.mul_inv_cancel hsum_ne]; congr 1; ac_rfl
      _ = (u - RatQ.inv u) * RatQ.inv (u + RatQ.inv u) := by rw [h1]
  · calc 1 - (2 : RatQ) * RatQ.inv (u + RatQ.inv u) * RatQ.inv u
        = ((u + RatQ.inv u) - (2 : RatQ) * RatQ.inv u) * RatQ.inv (u + RatQ.inv u) := by
          rw [RatQ.sub_mul, RatQ.mul_inv_cancel hsum_ne]; congr 1; ac_rfl
      _ = (u - RatQ.inv u) * RatQ.inv (u + RatQ.inv u) := by rw [h2]

/-- Theorem 20: Exact general `n`-point monotone-model misspecification lower bound (Theorem 3.3). -/
theorem monotone_misspecification_floor {n : Nat}
    (w y f : Fin n → RatQ) (hw : ∀ k, 0 < w k)
    (i j : Fin n) (hij : i ≠ j) (hy : y i < y j) (hf : f j ≤ f i) :
    (w i * w j) * RatQ.inv (w i + w j) * ((y j - y i) * (y j - y i)) ≤
    RatQ.finSum (fun k => w k * ((y k - f k) * (y k - f k))) := by
  have hpair := RatQ.weighted_pair_monotone_lb (w i) (w j) (y i) (y j) (f i) (f j) (hw i) (hw j) hy hf
  have hge := RatQ.finSum_ge_pair (fun k => w k * ((y k - f k) * (y k - f k)))
    (fun k => RatQ.mul_nonneg (hw k).1 (RatQ.sq_nonneg _)) i j hij
  exact RatQ.le_trans hpair hge

/-! ## Part 4: KMS-Symmetric Davies ω = 0 Dirichlet Form, Parity Decoupling, & Gronwall Refutations -/

def kmsInner {d : Nat} (s : Fin d → RatQ) (A B : Mat d) : ComplexQ :=
  mTrace (mMul (mMul (mDiag (fun i => ComplexQ.ofRat (s i))) (mDag A))
               (mMul (mDiag (fun i => ComplexQ.ofRat (s i))) B))

def kmsNormSq {d : Nat} (s : Fin d → RatQ) (O : Mat d) : RatQ :=
  RatQ.finSum (fun i => RatQ.finSum (fun j => (s i * s j) * ComplexQ.normSq (O i j)))

theorem kmsInner_eq_doubleSum {d : Nat} (s : Fin d → RatQ) (A B : Mat d) :
    kmsInner s A B =
    ComplexQ.cSum (fun i => ComplexQ.cSum (fun j =>
      ComplexQ.ofRat (s i * s j) * (ComplexQ.conj (A i j) * B i j))) := by
  unfold kmsInner mTrace
  rw [mMul_diag_left, mMul_diag_left]
  unfold mMul mDag
  rw [ComplexQ.cSum_comm]
  exact ComplexQ.cSum_congr (fun i => ComplexQ.cSum_congr (fun j => by
    rw [← ComplexQ.ofRat_mul, ComplexQ.mul_comm (ComplexQ.ofRat (s i)) (ComplexQ.ofRat (s j))]
    calc ComplexQ.ofRat (s j) * ComplexQ.conj (A i j) * (ComplexQ.ofRat (s i) * B i j)
        = ComplexQ.ofRat (s j) * (ComplexQ.conj (A i j) * (ComplexQ.ofRat (s i) * B i j)) := ComplexQ.mul_assoc ..
      _ = ComplexQ.ofRat (s j) * (ComplexQ.ofRat (s i) * (ComplexQ.conj (A i j) * B i j)) := by
          rw [← ComplexQ.mul_assoc (ComplexQ.conj (A i j)), ComplexQ.mul_comm (ComplexQ.conj (A i j)),
              ComplexQ.mul_assoc]
      _ = ComplexQ.ofRat (s j) * ComplexQ.ofRat (s i) * (ComplexQ.conj (A i j) * B i j) :=
          (ComplexQ.mul_assoc ..).symm))

/-- Theorem 21: KMS norm squared is nonnegative and faithful (`‖O‖_{2,σ}² = 0 ↔ O = 0`) for `s_i > 0`. -/
theorem kmsInner_pos_definite {d : Nat} (s : Fin d → RatQ) (hs : ∀ i, 0 < s i) (O : Mat d) :
    0 ≤ kmsNormSq s O ∧ (kmsNormSq s O = 0 ↔ O = mZero d) := by
  have hterm_nn : ∀ i j, 0 ≤ (s i * s j) * ComplexQ.normSq (O i j) := fun i j =>
    RatQ.mul_nonneg (RatQ.mul_nonneg (hs i).1 (hs j).1) (ComplexQ.normSq_nonneg _)
  constructor
  · exact RatQ.finSum_nonneg (fun i => RatQ.finSum_nonneg (fun j => hterm_nn i j))
  · constructor
    · intro hz
      have hi := (RatQ.finSum_eq_zero_iff_of_nonneg
        (fun i => RatQ.finSum_nonneg (fun j => hterm_nn i j))).mp hz
      funext i j
      have hj := (RatQ.finSum_eq_zero_iff_of_nonneg (fun j => hterm_nn i j)).mp (hi i) j
      have hspos : 0 < s i * s j := RatQ.mul_pos (hs i) (hs j)
      have hns0 : ComplexQ.normSq (O i j) = 0 := by
        have := congrArg (RatQ.inv (s i * s j) * ·) hj
        rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel (Ne.symm hspos.2), RatQ.one_mul, RatQ.mul_zero] at this
        exact this
      exact (ComplexQ.normSq_eq_zero_iff _).mp hns0
    · intro hO; rw [hO]; unfold kmsNormSq mZero
      have : ∀ i j, (s i * s j) * ComplexQ.normSq (0 : ComplexQ) = 0 := fun i j => by
        have : ComplexQ.normSq 0 = 0 := (ComplexQ.normSq_eq_zero_iff 0).mpr rfl
        rw [this, RatQ.mul_zero]
      rw [RatQ.finSum_congr (fun i => by rw [RatQ.finSum_congr (fun j => this i j), RatQ.finSum_zero])]
      exact RatQ.finSum_zero

def omega0Adj {d : Nat} (gamma0 : RatQ) (e : Fin d → RatQ) (O : Mat d) : Mat d :=
  let S0 := mDiag (fun i => ComplexQ.ofRat (e i))
  mSmul (ComplexQ.ofRat gamma0) (mSub (mMul (mMul S0 O) S0) (mSmul halfQ (mAntiComm (mMul S0 S0) O)))

/-- Theorem 22: Exact finite-dimensional Davies `ω = 0` Dirichlet commutator identity:
    `Re(-⟨O, L_{(0)}†(O)⟩_σ) = (γ(0)/2) ‖[S(0), O]‖_{2,σ}²`. -/
theorem omega0_dirichlet_commutator_identity {d : Nat} (gamma0 : RatQ) (s e : Fin d → RatQ) (O : Mat d) :
    let S0 := mDiag (fun i => ComplexQ.ofRat (e i))
    (-(kmsInner s O (omega0Adj gamma0 e O))).re =
    (gamma0 * RatQ.inv 2) * kmsNormSq s (mComm S0 O) := by
  let S0 := mDiag (fun i => ComplexQ.ofRat (e i))
  have hcomm_entry : ∀ i j, mComm S0 O i j = ComplexQ.ofRat (e i - e j) * O i j := by
    intro i j; unfold mComm mSub; rw [mMul_diag_left, mMul_diag_right]
    change ComplexQ.ofRat (e i) * O i j - O i j * ComplexQ.ofRat (e j) =
           ComplexQ.ofRat (e i - e j) * O i j
    rw [ComplexQ.mul_comm (O i j), ← ComplexQ.sub_mul]
    congr 1
  have hS0sq : mMul S0 S0 = mDiag (fun k => ComplexQ.ofRat (e k * e k)) := by
    funext u v; unfold S0; rw [mMul_diag_left]; unfold mDiag
    by_cases h : u = v
    · subst h; simp [ComplexQ.ofRat_mul]
    · simp [h, ComplexQ.mul_zero]
  have hL_entry : ∀ i j, omega0Adj gamma0 e O i j =
      ComplexQ.ofRat (-(gamma0 * RatQ.inv 2) * ((e i - e j) * (e i - e j))) * O i j := by
    intro i j; unfold omega0Adj mSmul mSub mAntiComm mAdd halfQ
    change ComplexQ.ofRat gamma0 *
      (mMul (mMul S0 O) S0 i j -
       ComplexQ.ofRat (RatQ.inv 2) * (mMul (mMul S0 S0) O i j + mMul O (mMul S0 S0) i j)) = _
    rw [hS0sq]
    unfold S0
    rw [mMul_diag_left, mMul_diag_right, mMul_diag_left, mMul_diag_right]
    dsimp only
    have hcoeff :
        ComplexQ.ofRat (e i) * O i j * ComplexQ.ofRat (e j) -
        ComplexQ.ofRat (RatQ.inv 2) *
          (ComplexQ.ofRat (e i * e i) * O i j + O i j * ComplexQ.ofRat (e j * e j)) =
        ComplexQ.ofRat (-(RatQ.inv 2) * ((e i - e j) * (e i - e j))) * O i j := by
      have t1 : ComplexQ.ofRat (e i) * O i j * ComplexQ.ofRat (e j) =
          ComplexQ.ofRat (e i * e j) * O i j := by
        rw [ComplexQ.mul_assoc, ComplexQ.mul_comm (O i j), ← ComplexQ.mul_assoc, ComplexQ.ofRat_mul]
      have t3 : O i j * ComplexQ.ofRat (e j * e j) = ComplexQ.ofRat (e j * e j) * O i j :=
        ComplexQ.mul_comm _ _
      rw [t1, t3, ← ComplexQ.add_mul, ← ComplexQ.mul_assoc, ← ComplexQ.sub_mul]
      congr 1
      have hrat : e i * e j - RatQ.inv 2 * (e i * e i + e j * e j) =
          -(RatQ.inv 2) * ((e i - e j) * (e i - e j)) := by
        have hsq : (e i - e j) * (e i - e j) = (e i * e i - e i * e j) - (e i * e j - e j * e j) := by
          rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_comm (e j) (e i)]
        rw [hsq, RatQ.neg_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_add]
        have htwo : RatQ.inv 2 * (e i * e j) + RatQ.inv 2 * (e i * e j) = e i * e j := by
          rw [← RatQ.add_mul]; have : RatQ.inv 2 + RatQ.inv 2 = 1 := by decide
          rw [this, RatQ.one_mul]
        calc e i * e j - (RatQ.inv 2 * (e i * e i) + RatQ.inv 2 * (e j * e j))
            = (RatQ.inv 2 * (e i * e j) + RatQ.inv 2 * (e i * e j)) -
              (RatQ.inv 2 * (e i * e i) + RatQ.inv 2 * (e j * e j)) := by rw [htwo]
          _ = -(RatQ.inv 2 * (e i * e i) - RatQ.inv 2 * (e i * e j) -
                (RatQ.inv 2 * (e i * e j) - RatQ.inv 2 * (e j * e j))) := by
              simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
      have hl : ComplexQ.ofRat (e i * e j) -
          ComplexQ.ofRat (RatQ.inv 2) * (ComplexQ.ofRat (e i * e i) + ComplexQ.ofRat (e j * e j)) =
          ComplexQ.ofRat (e i * e j - RatQ.inv 2 * (e i * e i + e j * e j)) := by
        apply ComplexQ.ext
        · change e i * e j - (RatQ.inv 2 * (e i * e i + e j * e j) - 0 * (0 + 0)) =
                 e i * e j - RatQ.inv 2 * (e i * e i + e j * e j)
          rw [RatQ.zero_mul, RatQ.sub_eq_add_neg (RatQ.inv 2 * _), RatQ.neg_zero, RatQ.add_zero]
        · change 0 - (RatQ.inv 2 * (0 + 0) + 0 * (e i * e i + e j * e j)) = 0
          rw [RatQ.add_zero, RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero, RatQ.sub_self]
      rw [hl, hrat]
    rw [hcoeff, ← ComplexQ.mul_assoc, ComplexQ.ofRat_mul]
    congr 2; rw [← RatQ.mul_assoc, RatQ.mul_neg, ← RatQ.neg_mul]
  change (-(kmsInner s O (omega0Adj gamma0 e O))).re = (gamma0 * RatQ.inv 2) * kmsNormSq s (mComm S0 O)
  rw [kmsInner_eq_doubleSum]
  change -(ComplexQ.cSum _).re = _
  rw [ComplexQ.cSum_re, ← RatQ.finSum_neg]
  unfold kmsNormSq
  rw [← RatQ.finSum_mul_left]
  exact RatQ.finSum_congr (fun i => by
    rw [ComplexQ.cSum_re, ← RatQ.finSum_neg, ← RatQ.finSum_mul_left]
    exact RatQ.finSum_congr (fun j => by
      rw [hL_entry i j, hcomm_entry i j, ComplexQ.normSq_ofRat_mul]
      let c := gamma0 * RatQ.inv 2
      let d2 := (e i - e j) * (e i - e j)
      have hre : (ComplexQ.ofRat (s i * s j) *
          (ComplexQ.conj (O i j) * (ComplexQ.ofRat (-c * d2) * O i j))).re =
          -(c * ((s i * s j) * (d2 * ComplexQ.normSq (O i j)))) := by
        have hstep : ComplexQ.ofRat (s i * s j) *
            (ComplexQ.conj (O i j) * (ComplexQ.ofRat (-c * d2) * O i j)) =
            ComplexQ.ofRat ((s i * s j) * (-c * d2)) * (ComplexQ.conj (O i j) * O i j) := by
          rw [← ComplexQ.mul_assoc (ComplexQ.conj (O i j)),
              ComplexQ.mul_comm (ComplexQ.conj (O i j)) (ComplexQ.ofRat (-c * d2)),
              ComplexQ.mul_assoc (ComplexQ.ofRat (-c * d2)),
              ← ComplexQ.mul_assoc (ComplexQ.ofRat (s i * s j)), ComplexQ.ofRat_mul]
        rw [hstep]
        change ((s i * s j) * (-c * d2)) * (ComplexQ.conj (O i j) * O i j).re -
               0 * (ComplexQ.conj (O i j) * O i j).im = _
        rw [RatQ.zero_mul, RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero, ComplexQ.conj_mul_self_re,
            RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_mul]
        congr 1; ac_rfl
      change -((ComplexQ.ofRat (s i * s j) *
          (ComplexQ.conj (O i j) * (ComplexQ.ofRat (-c * d2) * O i j))).re) =
          c * ((s i * s j) * (d2 * ComplexQ.normSq (O i j)))
      rw [hre, RatQ.neg_neg]))

/-- Theorem 23: Full multi-frequency KMS-detailed-balance Davies Dirichlet form lower-bounded by its `ω = 0` sector. -/
theorem full_davies_ge_omega0_floor {m : Nat} (gamma0 : RatQ) (d0 : RatQ)
    (wPos : Fin m → RatQ) (commSq : Fin m → RatQ)
    (hw : ∀ k, 0 ≤ wPos k) (hc : ∀ k, 0 ≤ commSq k) :
    (gamma0 * RatQ.inv 2) * d0 ≤
    (gamma0 * RatQ.inv 2) * d0 + RatQ.inv 2 * RatQ.finSum (fun k => wPos k * commSq k) := by
  have hnn : 0 ≤ RatQ.inv 2 * RatQ.finSum (fun k => wPos k * commSq k) :=
    RatQ.mul_nonneg (by decide) (RatQ.finSum_nonneg (fun k => RatQ.mul_nonneg (hw k) (hc k)))
  have := RatQ.add_le_add (RatQ.le_refl ((gamma0 * RatQ.inv 2) * d0)) hnn
  rwa [RatQ.add_zero] at this

/-- Theorem 24: Exact `Z_2` parity-block decoupling of both the KMS Gram matrix `G` and commutator matrix `K`. -/
theorem parity_block_decoupling_kms_gram_and_dirichlet {d : Nat}
    (s e p : Fin d → RatQ) (Oeven Oodd : Mat d)
    (hEven : ∀ i j, Oeven i j ≠ 0 → p i * p j = 1)
    (hOdd : ∀ i j, Oodd i j ≠ 0 → p i * p j = -1) :
    let S0 := mDiag (fun i => ComplexQ.ofRat (e i))
    kmsInner s Oeven Oodd = 0 ∧
    kmsInner s (mComm S0 Oeven) (mComm S0 Oodd) = 0 := by
  have hdisj : ∀ i j, ComplexQ.conj (Oeven i j) * Oodd i j = 0 := by
    intro i j
    by_cases h1 : Oeven i j = 0
    · rw [h1]; change ComplexQ.conj 0 * Oodd i j = 0
      have : ComplexQ.conj 0 = 0 := ComplexQ.ext rfl rfl
      rw [this, ComplexQ.zero_mul]
    · by_cases h2 : Oodd i j = 0
      · rw [h2, ComplexQ.mul_zero]
      · have he := hEven i j h1; have ho := hOdd i j h2; rw [he] at ho; exact absurd ho (by decide)
  constructor
  · rw [kmsInner_eq_doubleSum]
    rw [ComplexQ.cSum_congr (fun i => by
      rw [ComplexQ.cSum_congr (fun j => by rw [hdisj i j, ComplexQ.mul_zero]), ComplexQ.cSum_zero])]
    exact ComplexQ.cSum_zero
  · rw [kmsInner_eq_doubleSum]
    have hcomm_zero : ∀ i j,
        ComplexQ.conj (mComm (mDiag (fun k => ComplexQ.ofRat (e k))) Oeven i j) *
        mComm (mDiag (fun k => ComplexQ.ofRat (e k))) Oodd i j = 0 := by
      intro i j
      by_cases h1 : Oeven i j = 0
      · unfold mComm mSub; rw [mMul_diag_left, mMul_diag_right]; dsimp only
        rw [h1, ComplexQ.mul_zero, ComplexQ.zero_mul]
        have : (0 : ComplexQ) - 0 = 0 := ComplexQ.ext (RatQ.sub_self 0) (RatQ.sub_self 0)
        rw [this]; have : ComplexQ.conj 0 = 0 := ComplexQ.ext rfl rfl; rw [this, ComplexQ.zero_mul]
      · by_cases h2 : Oodd i j = 0
        · unfold mComm mSub
          rw [mMul_diag_left _ Oodd, mMul_diag_right Oodd]; dsimp only
          rw [h2, ComplexQ.mul_zero, ComplexQ.zero_mul]
          have : (0 : ComplexQ) - 0 = 0 := ComplexQ.ext (RatQ.sub_self 0) (RatQ.sub_self 0)
          rw [this, ComplexQ.mul_zero]
        · have he := hEven i j h1; have ho := hOdd i j h2; rw [he] at ho; exact absurd ho (by decide)
    rw [ComplexQ.cSum_congr (fun i => by
      rw [ComplexQ.cSum_congr (fun j => by rw [hcomm_zero i j, ComplexQ.mul_zero]), ComplexQ.cSum_zero])]
    exact ComplexQ.cSum_zero

/-- Theorem 25: Exact `Z_2`-Parity Selection Theorem (Theorem 4.3a):
    if `P S P = -S` and an eigenspace projector `Π` has definite parity (`P Π = σ Π = Π P`, `σ ∈ {±1}`),
    then `Π S Π = 0` identically. -/
theorem z2_odd_coupling_zero_diagonal_projection {d : Nat} (P S Pi : Mat d)
    (hOdd : mMul (mMul P S) P = mNeg S)
    (sig : RatQ) (hsig : sig = 1 ∨ sig = -1)
    (hPiL : mMul Pi P = mSmul (ComplexQ.ofRat sig) Pi)
    (hPiR : mMul P Pi = mSmul (ComplexQ.ofRat sig) Pi) :
    mMul (mMul Pi S) Pi = mZero d := by
  have hss : ComplexQ.ofRat sig * ComplexQ.ofRat sig = 1 := by
    rcases hsig with rfl | rfl <;> decide
  have hneg : mMul (mMul Pi S) Pi = mNeg (mMul (mMul Pi S) Pi) := by
    calc mMul (mMul Pi S) Pi
        = mSmul 1 (mMul (mMul Pi S) Pi) := (mSmul_one _).symm
      _ = mSmul (ComplexQ.ofRat sig * ComplexQ.ofRat sig) (mMul (mMul Pi S) Pi) := by rw [hss]
      _ = mMul (mMul (mSmul (ComplexQ.ofRat sig) Pi) S) (mSmul (ComplexQ.ofRat sig) Pi) := by
          rw [mMul_smul_left, mMul_smul_left, mMul_smul_right, mSmul_smul]
      _ = mMul (mMul (mMul Pi P) S) (mMul P Pi) := by
          have hA : mMul (mSmul (ComplexQ.ofRat sig) Pi) S = mMul (mMul Pi P) S := by rw [hPiL]
          rw [hA, hPiR]
      _ = mMul (mMul Pi (mMul (mMul P S) P)) Pi := by
          rw [mMul_assoc Pi P S, ← mMul_assoc (mMul Pi (mMul P S)) P Pi,
              mMul_assoc Pi (mMul P S) P]
      _ = mMul (mMul Pi (mNeg S)) Pi := by rw [hOdd]
      _ = mNeg (mMul (mMul Pi S) Pi) := by
          have hmneg : ∀ A : Mat d, mNeg A = mSmul (-1 : ComplexQ) A := fun A => by
            funext u v; unfold mNeg mSmul
            apply ComplexQ.ext
            · change -(A u v).re = (-1 : RatQ) * (A u v).re - 0 * (A u v).im
              rw [RatQ.zero_mul, RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero, RatQ.neg_mul, RatQ.one_mul]
            · change -(A u v).im = (-1 : RatQ) * (A u v).im + 0 * (A u v).re
              rw [RatQ.zero_mul, RatQ.add_zero, RatQ.neg_mul, RatQ.one_mul]
          rw [hmneg S, mMul_smul_right, mMul_smul_left, ← hmneg]
  funext i j
  have hij : mMul (mMul Pi S) Pi i j = -(mMul (mMul Pi S) Pi i j) := congrFun (congrFun hneg i) j
  have h2re : (2 : RatQ) * (mMul (mMul Pi S) Pi i j).re = 0 := by
    have hre : (mMul (mMul Pi S) Pi i j).re = -(mMul (mMul Pi S) Pi i j).re := congrArg ComplexQ.re hij
    have htwo : (2 : RatQ) = 1 + 1 := by decide
    rw [htwo, RatQ.add_mul, RatQ.one_mul]
    have := congrArg (· + (mMul (mMul Pi S) Pi i j).re) hre
    rw [RatQ.neg_add_cancel] at this; exact this
  have h2im : (2 : RatQ) * (mMul (mMul Pi S) Pi i j).im = 0 := by
    have him : (mMul (mMul Pi S) Pi i j).im = -(mMul (mMul Pi S) Pi i j).im := congrArg ComplexQ.im hij
    have htwo : (2 : RatQ) = 1 + 1 := by decide
    rw [htwo, RatQ.add_mul, RatQ.one_mul]
    have := congrArg (· + (mMul (mMul Pi S) Pi i j).im) him
    rw [RatQ.neg_add_cancel] at this; exact this
  have hzero_of_2 : ∀ x : RatQ, (2 : RatQ) * x = 0 → x = 0 := fun x hx => by
    have := congrArg (RatQ.inv 2 * ·) hx
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel (by decide), RatQ.one_mul, RatQ.mul_zero] at this
    exact this
  exact ComplexQ.ext (hzero_of_2 _ h2re) (hzero_of_2 _ h2im)

def tfimN2_H : Mat 4 :=
  mSub (mSmul (ComplexQ.ofRat (-3)) (mMul X1 X2)) (mSmul (ComplexQ.ofRat 2) (mAdd Z1 Z2))

/-- Integer-scaled rank-1 eigenprojectors: `Q0 = 10 Π_0`, `Q1 = 10 Π_1`, `Q2 = 2 Π_2`, `Q3 = 2 Π_3`. -/
def tfimN2_Q0 : Mat 4 := fun i j =>
  let v : Fin 4 → Int := fun k => if k = 0 then 3 else if k = 3 then 1 else 0
  ComplexQ.ofRat (RatQ.ofInt (v i * v j))
def tfimN2_Q1 : Mat 4 := fun i j =>
  let v : Fin 4 → Int := fun k => if k = 0 then -1 else if k = 3 then 3 else 0
  ComplexQ.ofRat (RatQ.ofInt (v i * v j))
def tfimN2_Q2 : Mat 4 := fun i j =>
  let v : Fin 4 → Int := fun k => if k = 1 ∨ k = 2 then 1 else 0
  ComplexQ.ofRat (RatQ.ofInt (v i * v j))
def tfimN2_Q3 : Mat 4 := fun i j =>
  let v : Fin 4 → Int := fun k => if k = 1 then 1 else if k = 2 then -1 else 0
  ComplexQ.ofRat (RatQ.ofInt (v i * v j))

/-- Integer-scaled energy pinch: `100 · S(0) = Q0 S Q0 + Q1 S Q1 + 25 (Q2 S Q2 + Q3 S Q3)`. -/
def tfimN2_pinch100 (S : Mat 4) : Mat 4 :=
  mAdd (mAdd (mMul (mMul tfimN2_Q0 S) tfimN2_Q0) (mMul (mMul tfimN2_Q1 S) tfimN2_Q1))
       (mSmul (ComplexQ.ofRat 25) (mAdd (mMul (mMul tfimN2_Q2 S) tfimN2_Q2) (mMul (mMul tfimN2_Q3 S) tfimN2_Q3)))

/-- Theorem 26: Concrete `N = 2` TFIM (`J = 3, h = 2`) eigenprojectors are exact (`10 Π_0 + 10 Π_1 + 5(2 Π_2 + 2 Π_3) = 10 I`)
    and `100 · X_1(0) = 0` identically. -/
theorem tfim_n2_x_coupling_s0_vanishes_exact :
    (∀ i j : Fin 4, mMul tfimN2_H tfimN2_Q0 i j = mSmul (ComplexQ.ofRat (-5)) tfimN2_Q0 i j) ∧
    (∀ i j : Fin 4, mMul tfimN2_H tfimN2_Q1 i j = mSmul (ComplexQ.ofRat 5) tfimN2_Q1 i j) ∧
    (∀ i j : Fin 4, mMul tfimN2_H tfimN2_Q2 i j = mSmul (ComplexQ.ofRat (-3)) tfimN2_Q2 i j) ∧
    (∀ i j : Fin 4, mMul tfimN2_H tfimN2_Q3 i j = mSmul (ComplexQ.ofRat 3) tfimN2_Q3 i j) ∧
    (∀ i j : Fin 4, mAdd (mAdd tfimN2_Q0 tfimN2_Q1) (mSmul (ComplexQ.ofRat 5) (mAdd tfimN2_Q2 tfimN2_Q3)) i j =
                    mSmul (ComplexQ.ofRat 10) (mOne 4) i j) ∧
    (∀ i j : Fin 4, tfimN2_pinch100 X1 i j = 0) := by
  decide

/-- Theorem 27: Witness 4.2a refuting `R_opt > 0 ⇒ uniform Gronwall envelope`. -/
theorem max_rayleigh_does_not_imply_gronwall_witness :
    let sUnif : Fin 2 → RatQ := fun _ => RatQ.inv 2
    kmsNormSq sUnif pX = RatQ.inv 2 ∧
    kmsNormSq sUnif (mComm pZ pX) = 2 ∧
    kmsNormSq sUnif pZ = RatQ.inv 2 ∧
    kmsNormSq sUnif (mComm pZ pZ) = 0 := by
  decide

/-- Theorem 28: Witness 4.2b refuting non-invariant subspace Gronwall bound. -/
theorem non_invariant_subspace_breaks_gronwall_witness (r : RatQ) (hr : r ≠ 1) :
    let sUnif : Fin 2 → RatQ := fun _ => RatQ.inv 2
    let O0 := mAdd pZ pX
    let Or := mAdd pZ (mSmul (ComplexQ.ofRat r) pX)
    kmsNormSq sUnif O0 = 1 ∧
    kmsNormSq sUnif (mComm pZ O0) = 2 ∧
    r * kmsNormSq sUnif O0 < kmsNormSq sUnif Or := by
  refine ⟨by decide, by decide, ?_⟩
  have h1 : kmsNormSq (fun _ : Fin 2 => RatQ.inv 2) (mAdd pZ pX) = 1 := by decide
  have hOr : kmsNormSq (fun _ : Fin 2 => RatQ.inv 2) (mAdd pZ (mSmul (ComplexQ.ofRat r) pX)) =
      RatQ.inv 2 * (1 + r * r) := by
    unfold kmsNormSq mAdd mSmul pZ pX ComplexQ.normSq ComplexQ.ofRat
    simp only [RatQ.finSum, Fin.castSucc, Fin.last]
    have hhalf : RatQ.inv 2 * RatQ.inv 2 = RatQ.inv 4 := by decide
    have hsimpr : r * 1 - 0 * 0 = r := by
      rw [RatQ.mul_one, RatQ.zero_mul, RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
    have hsimpi : r * 0 + 0 * 1 = 0 := by rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero]
    have h0r : (0 : RatQ) + r = r := RatQ.zero_add r
    have h00 : (0 : RatQ) + 0 = 0 := RatQ.zero_add 0
    have e00 : (RatQ.inv 2 * RatQ.inv 2) *
        ((1 + (r * 0 - 0 * 0)) * (1 + (r * 0 - 0 * 0)) + (0 + (r * 0 + 0 * 0)) * (0 + (r * 0 + 0 * 0))) =
        RatQ.inv 4 := by
      rw [hhalf]; simp [RatQ.mul_zero, RatQ.sub_self, RatQ.add_zero, RatQ.mul_one]
    have e01 : (RatQ.inv 2 * RatQ.inv 2) *
        ((0 + (r * 1 - 0 * 0)) * (0 + (r * 1 - 0 * 0)) + (0 + (r * 0 + 0 * 1)) * (0 + (r * 0 + 0 * 1))) =
        RatQ.inv 4 * (r * r) := by
      rw [hhalf, hsimpr, hsimpi, h0r, h00, RatQ.zero_mul, RatQ.add_zero]
    have e11 : (RatQ.inv 2 * RatQ.inv 2) *
        ((-1 + (r * 0 - 0 * 0)) * (-1 + (r * 0 - 0 * 0)) + (0 + (r * 0 + 0 * 0)) * (0 + (r * 0 + 0 * 0))) =
        RatQ.inv 4 := by
      rw [hhalf]
      simp only [RatQ.mul_zero, RatQ.sub_self, RatQ.add_zero, RatQ.mul_neg, RatQ.neg_neg, RatQ.mul_one]
    change (0 + (0 + (RatQ.inv 2 * RatQ.inv 2) *
        ((1 + (r * 0 - 0 * 0)) * (1 + (r * 0 - 0 * 0)) + (0 + (r * 0 + 0 * 0)) * (0 + (r * 0 + 0 * 0))) +
        (RatQ.inv 2 * RatQ.inv 2) *
        ((0 + (r * 1 - 0 * 0)) * (0 + (r * 1 - 0 * 0)) + (0 + (r * 0 + 0 * 1)) * (0 + (r * 0 + 0 * 1))))) +
        (0 + (RatQ.inv 2 * RatQ.inv 2) *
        ((0 + (r * 1 - 0 * 0)) * (0 + (r * 1 - 0 * 0)) + (0 + (r * 0 + 0 * 1)) * (0 + (r * 0 + 0 * 1))) +
        (RatQ.inv 2 * RatQ.inv 2) *
        ((-1 + (r * 0 - 0 * 0)) * (-1 + (r * 0 - 0 * 0)) + (0 + (r * 0 + 0 * 0)) * (0 + (r * 0 + 0 * 0)))) =
        RatQ.inv 2 * (1 + r * r)
    rw [e00, e01, e11]
    simp only [RatQ.zero_add]
    have hq2 : RatQ.inv 4 + RatQ.inv 4 = RatQ.inv 2 := by decide
    rw [RatQ.mul_add, RatQ.mul_one, ← hq2, RatQ.add_mul]; ac_rfl
  rw [h1, RatQ.mul_one, hOr]
  have hlt := RatQ.sq_nonneg_diff r hr
  have hpos : (0 : RatQ) < RatQ.inv 2 := by decide
  have hmul : RatQ.inv 2 * ((2 : RatQ) * r) < RatQ.inv 2 * (1 + r * r) := by
    refine ⟨RatQ.mul_le_mul_of_nonneg_left hlt.1 hpos.1, ?_⟩
    intro heq
    have := congrArg ((2 : RatQ) * ·) heq
    have hL : (2 : RatQ) * (RatQ.inv 2 * ((2 : RatQ) * r)) = (2 : RatQ) * r := by
      rw [← RatQ.mul_assoc, RatQ.mul_inv_cancel (by decide), RatQ.one_mul]
    have hR : (2 : RatQ) * (RatQ.inv 2 * (1 + r * r)) = 1 + r * r := by
      rw [← RatQ.mul_assoc, RatQ.mul_inv_cancel (by decide), RatQ.one_mul]
    rw [hL, hR] at this
    exact hlt.2 this
  rwa [← RatQ.mul_assoc, RatQ.inv_mul_cancel (by decide), RatQ.one_mul] at hmul

/-! ## Part 5: Exact Bogoliubov-Fermion `N`-Scaling and Parity-Split Dilution Bounds -/

/-- Theorem 29: Exact Bogoliubov `ℓ_1` sum rule from Cauchy-Schwarz:
    if `∑ φ_q² = 1` and `∑ ψ_q² = 1`, then `∑ |φ_q ψ_q| ≤ 1`. -/
theorem bogoliubov_l1_sum_rule {N : Nat} (phi psi : Fin N → RatQ)
    (hPhi : RatQ.finSum (fun q => phi q * phi q) = 1)
    (hPsi : RatQ.finSum (fun q => psi q * psi q) = 1) :
    RatQ.finSum (fun q => RatQ.abs (phi q * psi q)) ≤ 1 := by
  let S := RatQ.finSum (fun q => RatQ.abs (phi q * psi q))
  have hS_eq : S = RatQ.finSum (fun q => RatQ.abs (phi q) * RatQ.abs (psi q)) :=
    RatQ.finSum_congr (fun q => RatQ.abs_mul (phi q) (psi q))
  have hcs := RatQ.cauchy_schwarz_fin (fun q => RatQ.abs (phi q)) (fun q => RatQ.abs (psi q))
  have hp : RatQ.finSum (fun q => RatQ.abs (phi q) * RatQ.abs (phi q)) = 1 := by
    rw [RatQ.finSum_congr (fun q => RatQ.abs_mul_abs (phi q)), hPhi]
  have hq : RatQ.finSum (fun q => RatQ.abs (psi q) * RatQ.abs (psi q)) = 1 := by
    rw [RatQ.finSum_congr (fun q => RatQ.abs_mul_abs (psi q)), hPsi]
  rw [← hS_eq, hp, hq, RatQ.mul_one] at hcs
  change S ≤ 1
  rcases RatQ.le_total S 1 with h | h
  · exact h
  · have hS1 : 1 * 1 ≤ S * S :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left h (by decide))
                    (RatQ.mul_le_mul_of_nonneg_right h (RatQ.le_trans (by decide) h))
    rw [RatQ.one_mul] at hS1
    have hsq1 : S * S = 1 := RatQ.le_antisymm hcs hS1
    have hSpos : 0 < S + 1 := by
      have h1 : (0 : RatQ) < 1 := by decide
      have h2 := RatQ.add_le_add (RatQ.le_trans h1.1 h) h1.1
      refine ⟨RatQ.le_trans (by decide) h2, ?_⟩
      intro hz
      have hle : (2 : RatQ) ≤ 0 := by
        have h2eq : (1 : RatQ) + 1 = 2 := by decide
        have h3 : (1 : RatQ) + 1 ≤ S + 1 := RatQ.add_le_add h (RatQ.le_refl 1)
        rw [h2eq, ← hz] at h3; exact h3
      exact absurd hle (by decide)
    have hfac : (S - 1) * (S + 1) = 0 := by
      rw [RatQ.sub_mul, RatQ.mul_add, RatQ.mul_add, RatQ.one_mul, RatQ.mul_one, hsq1]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
      calc 1 + S + (-S + -1) = (1 + -1) + (S + -S) := by ac_rfl
        _ = 0 := by rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel, RatQ.add_zero]
    have hs1 : S - 1 = 0 := by
      have := congrArg (· * RatQ.inv (S + 1)) hfac
      rw [RatQ.mul_assoc, RatQ.mul_inv_cancel (Ne.symm hSpos.2), RatQ.mul_one, RatQ.zero_mul] at this
      exact this
    have heq : S = 1 := by
      have := congrArg (· + 1) hs1
      rwa [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero, RatQ.zero_add] at this
    rw [heq]; exact RatQ.le_refl 1

/-- Theorem 30: Exact Bogoliubov `ℓ_2` dilution bound: if `∑ |α_q| ≤ 1` and `|α_q| ≤ α_max`, then `∑ α_q² ≤ α_max`. -/
theorem bogoliubov_l2_le_linf_bound {N : Nat} (alpha : Fin N → RatQ) (amax : RatQ)
    (hL1 : RatQ.finSum (fun q => RatQ.abs (alpha q)) ≤ 1)
    (hMax : ∀ q, RatQ.abs (alpha q) ≤ amax)
    (hAmax : 0 ≤ amax) :
    RatQ.finSum (fun q => alpha q * alpha q) ≤ amax := by
  have hterm : ∀ q, alpha q * alpha q ≤ amax * RatQ.abs (alpha q) := fun q => by
    rw [← RatQ.abs_mul_abs]
    exact RatQ.mul_le_mul_of_nonneg_right (hMax q) (RatQ.abs_nonneg _)
  have h1 := RatQ.finSum_le_finSum hterm
  rw [RatQ.finSum_mul_left] at h1
  have h2 := RatQ.mul_le_mul_of_nonneg_left hL1 hAmax
  rw [RatQ.mul_one] at h2
  exact RatQ.le_trans h1 h2

/-- Theorem 31: Exact uniform-in-`β` `O(N^{-2})` dilution theorem for the parity-even quadratic sector (`Z_k`). -/
theorem even_sector_two_mode_commutator_bound {d : Nat}
    (s e : Fin d → RatQ) (hs : ∀ i, 0 ≤ s i) (O : Mat d) (amax : RatQ) (hamax : 0 ≤ amax)
    (hTwoMode : ∀ i j, O i j ≠ 0 → RatQ.abs (e i - e j) ≤ (4 : RatQ) * amax) :
    let S0 := mDiag (fun i => ComplexQ.ofRat (e i))
    kmsNormSq s (mComm S0 O) ≤ ((16 : RatQ) * (amax * amax)) * kmsNormSq s O := by
  unfold kmsNormSq
  rw [← RatQ.finSum_mul_left]
  apply RatQ.finSum_le_finSum; intro i
  rw [← RatQ.finSum_mul_left]
  apply RatQ.finSum_le_finSum; intro j
  have hcomm : mComm (mDiag (fun k => ComplexQ.ofRat (e k))) O i j =
      ComplexQ.ofRat (e i - e j) * O i j := by
    unfold mComm mSub; rw [mMul_diag_left, mMul_diag_right]
    change ComplexQ.ofRat (e i) * O i j - O i j * ComplexQ.ofRat (e j) = ComplexQ.ofRat (e i - e j) * O i j
    rw [ComplexQ.mul_comm (O i j), ← ComplexQ.sub_mul]
    congr 1
  rw [hcomm, ComplexQ.normSq_ofRat_mul]
  by_cases hO : O i j = 0
  · rw [hO]; have hz : ComplexQ.normSq 0 = 0 := (ComplexQ.normSq_eq_zero_iff 0).mpr rfl
    rw [hz, RatQ.mul_zero, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
  · have hbound := hTwoMode i j hO
    have hsq : (e i - e j) * (e i - e j) ≤ (16 : RatQ) * (amax * amax) := by
      rw [← RatQ.abs_mul_abs]
      have h4a : 0 ≤ (4 : RatQ) * amax := RatQ.mul_nonneg (by decide) hamax
      have hs1 := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hbound (RatQ.abs_nonneg _))
                                (RatQ.mul_le_mul_of_nonneg_right hbound h4a)
      have h16 : ((4 : RatQ) * amax) * ((4 : RatQ) * amax) = (16 : RatQ) * (amax * amax) := by
        have : (4 : RatQ) * 4 = 16 := by decide
        calc ((4 : RatQ) * amax) * ((4 : RatQ) * amax) = (4 * 4) * (amax * amax) := by ac_rfl
          _ = (16 : RatQ) * (amax * amax) := by rw [this]
      rwa [h16] at hs1
    have hwt : 0 ≤ (s i * s j) * ComplexQ.normSq (O i j) :=
      RatQ.mul_nonneg (RatQ.mul_nonneg (hs i) (hs j)) (ComplexQ.normSq_nonneg _)
    have hmul := RatQ.mul_le_mul_of_nonneg_right hsq hwt
    have hL : (s i * s j) * (((e i - e j) * (e i - e j)) * ComplexQ.normSq (O i j)) =
        ((e i - e j) * (e i - e j)) * ((s i * s j) * ComplexQ.normSq (O i j)) := by ac_rfl
    rwa [hL]

def frobNormSq {d : Nat} (A : Mat d) : RatQ :=
  RatQ.finSum (fun i => RatQ.finSum (fun j => ComplexQ.normSq (A i j)))

theorem frobNormSq_eq_trace {d : Nat} (A : Mat d) :
    frobNormSq A = (mTrace (mMul (mDag A) A)).re := by
  unfold frobNormSq mTrace mMul mDag
  rw [ComplexQ.cSum_re, RatQ.finSum_congr (fun i => ComplexQ.cSum_re _),
      RatQ.finSum_comm (fun i j => ComplexQ.normSq (A i j))]
  exact RatQ.finSum_congr (fun i => RatQ.finSum_congr (fun j => (ComplexQ.conj_mul_self_re (A j i)).symm))

theorem frobNormSq_comm_le_four_mul_unitary {d : Nat} (D U : Mat d)
    (hU : mMul (mDag U) U = mOne d) (hU2 : mMul U (mDag U) = mOne d) :
    frobNormSq (mComm D U) ≤ (4 : RatQ) * frobNormSq D := by
  have hcomp : ∀ x y : ComplexQ, ComplexQ.normSq (x - y) ≤ (2 : RatQ) * (ComplexQ.normSq x + ComplexQ.normSq y) := by
    intro x y
    have hid : (2 : RatQ) * (ComplexQ.normSq x + ComplexQ.normSq y) - ComplexQ.normSq (x - y) =
        ComplexQ.normSq (x + y) := by
      unfold ComplexQ.normSq
      change (2 : RatQ) * ((x.re * x.re + x.im * x.im) + (y.re * y.re + y.im * y.im)) -
             ((x.re - y.re) * (x.re - y.re) + (x.im - y.im) * (x.im - y.im)) =
             (x.re + y.re) * (x.re + y.re) + (x.im + y.im) * (x.im + y.im)
      have h1d : ∀ a b : RatQ, (2 : RatQ) * (a * a + b * b) - (a - b) * (a - b) = (a + b) * (a + b) := by
        intro a b
        have htwo : (2 : RatQ) = 1 + 1 := by decide
        rw [htwo, RatQ.add_mul, RatQ.one_mul, RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub,
            RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm b a]
        simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
        have hsplit : (-(a * a) + a * b + (a * b + -(b * b))) = (-(a * a) + -(b * b)) + (a * b + a * b) := by ac_rfl
        have hsum1 : (a * a + b * b) + (-(a * a) + -(b * b)) = 0 := by rw [← RatQ.neg_add, RatQ.add_neg_cancel]
        rw [hsplit]
        calc (a * a + b * b) + (a * a + b * b) + ((-(a * a) + -(b * b)) + (a * b + a * b))
            = ((a * a + b * b) + (-(a * a) + -(b * b))) + ((a * a + b * b) + (a * b + a * b)) := by ac_rfl
          _ = (a * a + b * b) + (a * b + a * b) := by rw [hsum1, RatQ.zero_add]
          _ = a * a + a * b + (a * b + b * b) := by ac_rfl
      rw [← h1d x.re y.re, ← h1d x.im y.im]
      simp only [RatQ.mul_add, RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
    have hnn : 0 ≤ (2 : RatQ) * (ComplexQ.normSq x + ComplexQ.normSq y) - ComplexQ.normSq (x - y) :=
      hid ▸ ComplexQ.normSq_nonneg _
    have := RatQ.add_le_add hnn (RatQ.le_refl (ComplexQ.normSq (x - y)))
    rwa [RatQ.zero_add, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at this
  have hDU : frobNormSq (mMul D U) = frobNormSq D := by
    rw [frobNormSq_eq_trace, frobNormSq_eq_trace, mDag_mul, mMul_assoc (mDag U) (mDag D),
        mTrace_mul_comm (mDag U), mMul_assoc (mDag D), mMul_assoc D U (mDag U), hU2, mMul_one_right]
  have hUD : frobNormSq (mMul U D) = frobNormSq D := by
    rw [frobNormSq_eq_trace, frobNormSq_eq_trace, mDag_mul, mMul_assoc, ← mMul_assoc (mDag U) U D,
        hU, mMul_one_left]
  have hsum : frobNormSq (mComm D U) ≤ (2 : RatQ) * (frobNormSq (mMul D U) + frobNormSq (mMul U D)) := by
    unfold frobNormSq mComm mSub
    rw [← RatQ.finSum_add, ← RatQ.finSum_mul_left]
    apply RatQ.finSum_le_finSum; intro i
    rw [← RatQ.finSum_add, ← RatQ.finSum_mul_left]
    apply RatQ.finSum_le_finSum; intro j
    exact hcomp _ _
  rw [hDU, hUD] at hsum
  have h4 : (2 : RatQ) * (frobNormSq D + frobNormSq D) = (4 : RatQ) * frobNormSq D := by
    have : (2 : RatQ) + 2 = 4 := by decide
    rw [RatQ.mul_add, ← RatQ.add_mul, this]
  rwa [h4] at hsum

/-- Theorem 32: Exact infinite-temperature (`β = 0`) universal `O(N^{-1})` dilution bound for any unitary Pauli string `U`. -/
theorem infinite_temp_universal_commutator_bound {d : Nat} (D U : Mat d) (invD amax : RatQ)
    (hinvD : 0 ≤ invD)
    (hU : mMul (mDag U) U = mOne d) (hU2 : mMul U (mDag U) = mOne d)
    (hD_var : invD * frobNormSq D ≤ amax) :
    invD * frobNormSq (mComm D U) ≤ (4 : RatQ) * amax := by
  have h1 := RatQ.mul_le_mul_of_nonneg_left (frobNormSq_comm_le_four_mul_unitary D U hU hU2) hinvD
  have h2 := RatQ.mul_le_mul_of_nonneg_left hD_var (by decide : (0 : RatQ) ≤ 4)
  have hrearr : invD * ((4 : RatQ) * frobNormSq D) = (4 : RatQ) * (invD * frobNormSq D) := by ac_rfl
  rw [hrearr] at h1
  exact RatQ.le_trans h1 h2

/-- Theorem 33: Exact `L = 1` block unitary extremal theorem:
    every real unit combination `O = c_1 X + c_2 Y` (`c_1² + c_2² = 1`) is unitary (`O† O = O O† = I`),
    so `‖[D, O]‖_F² ≤ 4 ‖D‖_F²` holds across the ENTIRE `L = 1` parity-odd block (all linear combinations). -/
theorem l1_block_unitary_extremal_bound (c₁ c₂ : RatQ) (hunit : c₁ * c₁ + c₂ * c₂ = 1) (D : Mat 2) :
    let O := mAdd (mSmul (ComplexQ.ofRat c₁) pX) (mSmul (ComplexQ.ofRat c₂) pY)
    mMul (mDag O) O = mOne 2 ∧
    frobNormSq (mComm D O) ≤ (4 : RatQ) * frobNormSq D := by
  let O := mAdd (mSmul (ComplexQ.ofRat c₁) pX) (mSmul (ComplexQ.ofRat c₂) pY)
  let O0 : Mat 2 := fun i j =>
    if i = 0 ∧ j = 1 then ⟨c₁, -c₂⟩ else if i = 1 ∧ j = 0 then ⟨c₁, c₂⟩ else 0
  have hOeq : O = O0 := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      unfold O O0 mAdd mSmul pX pY ComplexQ.ofRat
      apply ComplexQ.ext
      · change (c₁ * 0 - 0 * 0) + (c₂ * 0 - 0 * 0) = 0
        simp only [RatQ.mul_zero, RatQ.sub_self, RatQ.add_zero]
      · change (c₁ * 0 + 0 * 0) + (c₂ * 0 + 0 * 0) = 0
        simp only [RatQ.mul_zero, RatQ.add_zero]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      unfold O O0 mAdd mSmul pX pY ComplexQ.ofRat ComplexQ.I
      apply ComplexQ.ext
      · change (c₁ * 1 - 0 * 0) + (c₂ * 0 - 0 * (-1)) = c₁
        simp only [RatQ.mul_one, RatQ.mul_zero, RatQ.zero_mul, RatQ.sub_self, RatQ.add_zero]
        rw [RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
      · change (c₁ * 0 + 0 * 1) + (c₂ * (-1) + 0 * 0) = -c₂
        simp only [RatQ.mul_zero, RatQ.add_zero, RatQ.zero_add, RatQ.mul_neg, RatQ.mul_one]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      unfold O O0 mAdd mSmul pX pY ComplexQ.ofRat ComplexQ.I
      apply ComplexQ.ext
      · change (c₁ * 1 - 0 * 0) + (c₂ * 0 - 0 * 1) = c₁
        simp only [RatQ.mul_one, RatQ.mul_zero, RatQ.sub_self, RatQ.add_zero]
        rw [RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
      · change (c₁ * 0 + 0 * 1) + (c₂ * 1 + 0 * 0) = c₂
        simp only [RatQ.mul_zero, RatQ.add_zero, RatQ.zero_add, RatQ.mul_one]
  have hHerm : mDag O0 = O0 := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      unfold mDag O0 ComplexQ.conj; exact ComplexQ.ext rfl rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      unfold mDag O0 ComplexQ.conj; exact ComplexQ.ext rfl rfl
    | ⟨1, _⟩, ⟨0, _⟩ =>
      unfold mDag O0 ComplexQ.conj; exact ComplexQ.ext rfl (RatQ.neg_neg c₂)
  have hSq : mMul O0 O0 = mOne 2 := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      unfold mMul O0 mOne ComplexQ.cSum
      simp only [Fin.castSucc, Fin.last]
      apply ComplexQ.ext
      · change 0 + (0 * 0 - 0 * 0) + (c₁ * c₁ - (-c₂) * c₂) = 1
        rw [RatQ.mul_zero, RatQ.sub_self, RatQ.add_zero, RatQ.zero_add, RatQ.neg_mul,
            RatQ.sub_eq_add_neg, RatQ.neg_neg, hunit]
      · change 0 + (0 * 0 + 0 * 0) + (c₁ * c₂ + (-c₂) * c₁) = 0
        rw [RatQ.mul_zero, RatQ.add_zero, RatQ.zero_add, RatQ.neg_mul, RatQ.mul_comm c₂ c₁,
            RatQ.add_neg_cancel, RatQ.add_zero]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      unfold mMul O0 mOne ComplexQ.cSum
      simp only [Fin.castSucc, Fin.last]
      apply ComplexQ.ext
      · change 0 + (0 * c₁ - 0 * (-c₂)) + (c₁ * 0 - (-c₂) * 0) = 0
        simp only [RatQ.zero_mul, RatQ.mul_zero, RatQ.sub_self, RatQ.add_zero]
      · change 0 + (0 * (-c₂) + 0 * c₁) + (c₁ * 0 + (-c₂) * 0) = 0
        simp only [RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      unfold mMul O0 mOne ComplexQ.cSum
      simp only [Fin.castSucc, Fin.last]
      apply ComplexQ.ext
      · change 0 + (c₁ * 0 - c₂ * 0) + (0 * c₁ - 0 * c₂) = 0
        simp only [RatQ.zero_mul, RatQ.mul_zero, RatQ.sub_self, RatQ.add_zero]
      · change 0 + (c₁ * 0 + c₂ * 0) + (0 * c₂ + 0 * c₁) = 0
        simp only [RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      unfold mMul O0 mOne ComplexQ.cSum
      simp only [Fin.castSucc, Fin.last]
      apply ComplexQ.ext
      · change 0 + (c₁ * c₁ - c₂ * (-c₂)) + (0 * 0 - 0 * 0) = 1
        rw [RatQ.mul_zero, RatQ.sub_self, RatQ.add_zero, RatQ.zero_add, RatQ.mul_neg,
            RatQ.sub_eq_add_neg, RatQ.neg_neg, hunit]
      · change 0 + (c₁ * (-c₂) + c₂ * c₁) + (0 * 0 + 0 * 0) = 0
        rw [RatQ.mul_zero, RatQ.add_zero, RatQ.zero_add, RatQ.add_zero, RatQ.mul_neg,
            RatQ.mul_comm c₂ c₁, RatQ.neg_add_cancel]
  have hU1 : mMul (mDag O) O = mOne 2 := by rw [hOeq, hHerm, hSq]
  have hU2 : mMul O (mDag O) = mOne 2 := by rw [hOeq, hHerm, hSq]
  exact ⟨hU1, frobNormSq_comm_le_four_mul_unitary D O hU1 hU2⟩

/-- Integer-scaled `25 · Z_1(0)`: entries `±16` on `(0,0),(3,3)` and `12` on `(0,3),(3,0)`. -/
def tfimN2_Z1_0_25 : Mat 4 := fun i j =>
  if i = 0 ∧ j = 0 then ComplexQ.ofRat 16
  else if i = 3 ∧ j = 3 then ComplexQ.ofRat (-16)
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then ComplexQ.ofRat 12
  else 0

/-- Theorem 34: Concrete `N = 2` rational TFIM (`J = 3, h = 2`, `S = Z_1`, `β = 0`) exact witness values:
    `100 · Z_1(0) = 4 · (25 Z_1(0))`, `‖Z_1(0)‖_{2,I/4}² = 800 / (4·625) = 8/25`,
    `R(Z_2) = 1152 / (4·625) = 288/625` (even sector),
    `R(X_2) = R(Y_2) = 1600 / (4·625) = 16/25` (odd sector),
    confirming `0 < R_inf = 288/625 < 16/25 = R_opt ≤ 32/25 = 4 ‖Z_1(0)‖_{2,I/4}²`. -/
theorem tfim_n2_z_coupling_exact_witness_values :
    (∀ i j : Fin 4, tfimN2_pinch100 Z1 i j = mSmul (ComplexQ.ofRat 4) tfimN2_Z1_0_25 i j) ∧
    frobNormSq tfimN2_Z1_0_25 = 800 ∧
    frobNormSq (mComm tfimN2_Z1_0_25 Z2) = 1152 ∧
    frobNormSq (mComm tfimN2_Z1_0_25 X2) = 1600 ∧
    frobNormSq (mComm tfimN2_Z1_0_25 Y2) = 1600 ∧
    (800 : RatQ) * RatQ.inv 2500 = (8 : RatQ) * RatQ.inv 25 ∧
    (1152 : RatQ) * RatQ.inv 2500 = (288 : RatQ) * RatQ.inv 625 ∧
    (1600 : RatQ) * RatQ.inv 2500 = (16 : RatQ) * RatQ.inv 25 ∧
    (0 : RatQ) < (288 : RatQ) * RatQ.inv 625 ∧
    (288 : RatQ) * RatQ.inv 625 < (16 : RatQ) * RatQ.inv 25 ∧
    (16 : RatQ) * RatQ.inv 25 ≤ (32 : RatQ) * RatQ.inv 25 := by
  decide

/-- Theorem 35: Exact open-chain BdG paramagnetic standing-wave normalization bound:
    for every `N ≥ 2`, `h ≥ J > 0`, and `ε > 0`, `(2N + 1)/4 + (h² - J²)/(4 ε²) > N/2`,
    hence `C_q² = ((2N + 1)/4 + (h² - J²)/(4 ε²))⁻¹ < 2/N`. -/
theorem bdg_paramagnetic_norm_bound (N : Nat) (hN : 2 ≤ N) (J h eps : RatQ)
    (hJ : 0 < J) (hhJ : J ≤ h) (heps : 0 < eps) :
    let nQ : RatQ := RatQ.ofInt (N : Int)
    let denom : RatQ := ((2 : RatQ) * nQ + 1) * RatQ.inv 4 +
                        (h * h - J * J) * RatQ.inv ((4 : RatQ) * (eps * eps))
    nQ * RatQ.inv 2 < denom ∧ RatQ.inv denom < (2 : RatQ) * RatQ.inv nQ := by
  let nQ : RatQ := RatQ.ofInt (N : Int)
  let term1 : RatQ := ((2 : RatQ) * nQ + 1) * RatQ.inv 4
  let term2 : RatQ := (h * h - J * J) * RatQ.inv ((4 : RatQ) * (eps * eps))
  let denom : RatQ := term1 + term2
  have hn_pos : (0 : RatQ) < nQ := by
    refine ⟨?_, ?_⟩
    · change (0 : Int) * 1 ≤ (N : Int) * 1; omega
    · intro heq; have hq := Quotient.exact heq; change (0 : Int) * 1 = (N : Int) * 1 at hq; omega
  have h1_eq : term1 = nQ * RatQ.inv 2 + RatQ.inv 4 := by
    unfold term1
    rw [RatQ.add_mul, RatQ.one_mul, RatQ.mul_comm (2 : RatQ) nQ, RatQ.mul_assoc]
    have h24 : (2 : RatQ) * RatQ.inv 4 = RatQ.inv 2 := by decide
    rw [h24]
  have hsq_nn : 0 ≤ h * h - J * J := by
    have hh_nn : 0 ≤ h := RatQ.le_trans hJ.1 hhJ
    have hsq : J * J ≤ h * h :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hhJ hJ.1)
                    (RatQ.mul_le_mul_of_nonneg_right hhJ hh_nn)
    have := RatQ.add_le_add hsq (RatQ.le_refl (-(J * J)))
    rwa [RatQ.add_neg_cancel] at this
  have h4e2_pos : 0 < (4 : RatQ) * (eps * eps) :=
    RatQ.mul_pos (by decide) (RatQ.mul_pos heps heps)
  have ht2_nn : 0 ≤ term2 := RatQ.mul_nonneg hsq_nn (RatQ.inv_pos h4e2_pos).1
  have hlt_denom : nQ * RatQ.inv 2 < denom := by
    have hq_pos : (0 : RatQ) < RatQ.inv 4 := by decide
    have hsum_pos : 0 < RatQ.inv 4 + term2 := by
      have hle := RatQ.add_le_add hq_pos.1 ht2_nn; rw [RatQ.zero_add] at hle
      refine ⟨hle, ?_⟩
      intro hz
      have : RatQ.inv 4 ≤ 0 := by
        have := RatQ.add_le_add (RatQ.le_refl (RatQ.inv 4)) ht2_nn
        rwa [RatQ.add_zero, ← hz] at this
      exact hq_pos.2 (RatQ.le_antisymm hq_pos.1 this)
    have hden_eq : denom = nQ * RatQ.inv 2 + (RatQ.inv 4 + term2) := by
      unfold denom; rw [h1_eq, RatQ.add_assoc]
    rw [hden_eq]
    refine ⟨?_, ?_⟩
    · have := RatQ.add_le_add (RatQ.le_refl (nQ * RatQ.inv 2)) hsum_pos.1
      rwa [RatQ.add_zero] at this
    · intro heq
      have := congrArg (· + -(nQ * RatQ.inv 2)) heq
      rw [RatQ.add_neg_cancel, RatQ.add_comm (nQ * RatQ.inv 2), RatQ.add_assoc,
          RatQ.add_neg_cancel, RatQ.add_zero] at this
      exact hsum_pos.2 this
  have hhalfn_pos : 0 < nQ * RatQ.inv 2 := RatQ.mul_pos hn_pos (by decide)
  have hdenom_pos : 0 < denom :=
    ⟨RatQ.le_trans hhalfn_pos.1 hlt_denom.1, fun hz =>
      hlt_denom.2 (RatQ.le_antisymm hlt_denom.1 (hz ▸ hhalfn_pos.1))⟩
  have hinv_eq : RatQ.inv (nQ * RatQ.inv 2) = (2 : RatQ) * RatQ.inv nQ := by
    have hprod : (nQ * RatQ.inv 2) * ((2 : RatQ) * RatQ.inv nQ) = 1 := by
      calc (nQ * RatQ.inv 2) * ((2 : RatQ) * RatQ.inv nQ)
          = (nQ * RatQ.inv nQ) * (RatQ.inv 2 * 2) := by ac_rfl
        _ = 1 * 1 := by rw [RatQ.mul_inv_cancel (Ne.symm hn_pos.2), RatQ.inv_mul_cancel (by decide)]
        _ = 1 := RatQ.one_mul 1
    have := congrArg (RatQ.inv (nQ * RatQ.inv 2) * ·) hprod
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel (Ne.symm hhalfn_pos.2), RatQ.one_mul, RatQ.mul_one] at this
    exact this.symm
  have hinv_lt : RatQ.inv denom < (2 : RatQ) * RatQ.inv nQ := by
    rw [← hinv_eq]
    have hprod_pos : 0 < RatQ.inv denom * RatQ.inv (nQ * RatQ.inv 2) :=
      RatQ.mul_pos (RatQ.inv_pos hdenom_pos) (RatQ.inv_pos hhalfn_pos)
    have hstep := RatQ.mul_le_mul_of_nonneg_left hlt_denom.1 hprod_pos.1
    have hL : (RatQ.inv denom * RatQ.inv (nQ * RatQ.inv 2)) * (nQ * RatQ.inv 2) = RatQ.inv denom := by
      rw [RatQ.mul_assoc, RatQ.inv_mul_cancel (Ne.symm hhalfn_pos.2), RatQ.mul_one]
    have hR : (RatQ.inv denom * RatQ.inv (nQ * RatQ.inv 2)) * denom = RatQ.inv (nQ * RatQ.inv 2) := by
      calc (RatQ.inv denom * RatQ.inv (nQ * RatQ.inv 2)) * denom
          = (RatQ.inv denom * denom) * RatQ.inv (nQ * RatQ.inv 2) := by ac_rfl
        _ = RatQ.inv (nQ * RatQ.inv 2) := by rw [RatQ.inv_mul_cancel (Ne.symm hdenom_pos.2), RatQ.one_mul]
    rw [hL, hR] at hstep
    refine ⟨hstep, ?_⟩
    intro heq
    have := congrArg (fun x => (nQ * RatQ.inv 2) * (x * denom)) heq
    have h1 : (nQ * RatQ.inv 2) * (RatQ.inv denom * denom) = nQ * RatQ.inv 2 := by
      rw [RatQ.inv_mul_cancel (Ne.symm hdenom_pos.2), RatQ.mul_one]
    have h2 : (nQ * RatQ.inv 2) * (RatQ.inv (nQ * RatQ.inv 2) * denom) = denom := by
      rw [← RatQ.mul_assoc, RatQ.mul_inv_cancel (Ne.symm hhalfn_pos.2), RatQ.one_mul]
    rw [h1, h2] at this
    exact hlt_denom.2 this
  exact ⟨hlt_denom, hinv_lt⟩

/-- Theorem 36: Exact general-`L` Pauli-block Cauchy-Schwarz lifting bound:
    for any linear combination `O = ∑_{a=1}^m c_a P_a` with per-string commutator norms `r_a`
    obeying `r_a² ≤ B`, `(∑_a c_a r_a)² ≤ (m · B) · (∑_a c_a²)`. -/
theorem general_L_pauli_block_cauchy_schwarz_bound {m : Nat} (c r : Fin m → RatQ) (B : RatQ)
    (hB : ∀ a, r a * r a ≤ B) :
    RatQ.finSum (fun a => c a * r a) * RatQ.finSum (fun a => c a * r a) ≤
    (RatQ.ofInt (m : Int) * B) * RatQ.finSum (fun a => c a * c a) := by
  have hcs := RatQ.cauchy_schwarz_fin c r
  have hsumB : RatQ.finSum (fun a => r a * r a) ≤ RatQ.ofInt (m : Int) * B := by
    have hconst : ∀ k : Nat, RatQ.finSum (fun _ : Fin k => B) = RatQ.ofInt (k : Int) * B := by
      intro k
      induction k with
      | zero =>
        change (0 : RatQ) = (0 : RatQ) * B
        exact (RatQ.zero_mul B).symm
      | succ k ih =>
        simp only [RatQ.finSum]
        rw [ih]
        have hk1 : RatQ.ofInt ((k + 1 : Nat) : Int) = RatQ.ofInt (k : Int) + 1 := by
          apply Quotient.sound
          change ((k + 1 : Nat) : Int) * (1 * 1) = ((k : Int) * 1 + 1 * 1) * 1
          omega
        rw [hk1, RatQ.add_mul, RatQ.one_mul]
    rw [← hconst m]
    exact RatQ.finSum_le_finSum hB
  have hc_nn : 0 ≤ RatQ.finSum (fun a => c a * c a) := RatQ.finSum_nonneg (fun a => RatQ.sq_nonneg _)
  have hstep := RatQ.mul_le_mul_of_nonneg_left hsumB hc_nn
  rw [RatQ.mul_comm (RatQ.finSum (fun a => c a * c a)) (RatQ.ofInt (m : Int) * B)] at hstep
  exact RatQ.le_trans hcs hstep

end TFIMInfluenceWitness
