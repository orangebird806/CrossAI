import Std

namespace SpineCapacity

/-- Zero-based position of the singleton among the 12 representatives. -/
abbrev Rank := Fin 12

def tailOrders (s : Rank) : Nat :=
  let deadlines := (List.range 12).filter (fun i => i != s.val)
  deadlines.zipIdx.foldl (fun a pair => a * (pair.1 + 1 + pair.2)) 1

inductive Band where | first | second | middle | upper deriving DecidableEq

def band (s : Rank) : Band :=
  if s.val = 0 then .first else if s.val = 1 then .second
  else if s.val ≤ 6 then .middle else .upper

def needed : Band → Nat
  | .first => 37
  | .second => 36
  | .middle => 35
  | .upper => 34

theorem rounding : ∀ s : Rank,
    2^(needed (band s) - 1) < tailOrders s ∧
    tailOrders s ≤ 2^needed (band s) := by decide

theorem residual_lower (s : Rank) (r : Nat) (h : tailOrders s ≤ 2^r) :
    needed (band s) ≤ r := by
  have t := (rounding s).1
  apply Classical.byContradiction
  intro hr
  have le : r ≤ needed (band s)-1 := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) le
  omega

inductive Tree where
  | stop (s : Rank)
  | branch (left right : Tree)

def expense : Tree → Nat
  | .stop s => needed (band s)
  | .branch a b => (max (expense a) (expense b))+1

def reserve : Tree → Nat
  | .stop s => 2^(needed (band s))
  | .branch a b => reserve a + reserve b

def count (b : Band) : Tree → Nat
  | .stop s => if band s = b then 1 else 0
  | .branch l r => count b l + count b r

theorem capacity (t : Tree) : reserve t ≤ 2^expense t := by
  induction t with
  | stop s => exact Nat.le_refl _
  | branch a b ha hb =>
    have pa := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left (expense a) (expense b))
    have pb := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right (expense a) (expense b))
    change reserve a + reserve b ≤ 2^(max (expense a) (expense b)+1)
    rw [Nat.pow_succ]
    omega

theorem reserve_by_rank (t : Tree) : reserve t =
    137438953472 * count .first t + 68719476736 * count .second t +
    34359738368 * count .middle t + 17179869184 * count .upper t := by
  induction t with
  | stop s =>
    cases h : band s <;> simp [reserve, count, h, needed]
  | branch a b ha hb =>
    simp only [reserve, count]
    omega

/-- The four hypotheses are the numbers of representative orders in the four
rank bands. The skeleton may be an arbitrary binary decision tree. -/
theorem no_64_after_pairing (t : Tree)
    (c1 : count .first t ≥ 39916800) (c2 : count .second t ≥ 39916800)
    (c3 : count .middle t ≥ 199584000) (c4 : count .upper t ≥ 199584000) :
    64 < expense t := by
  have hi := capacity t
  have lo := reserve_by_rank t
  apply Classical.byContradiction
  intro h
  have below : expense t ≤ 64 := by omega
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) below
  have num : (2:Nat)^64 = 18446744073709551616 := by decide
  omega

#print axioms no_64_after_pairing
end SpineCapacity
