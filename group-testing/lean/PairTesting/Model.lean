import Std

/-!
Adaptive noiseless group testing. A pattern labels each item by a Boolean,
with true meaning defective. Only labels in the population matter. A test is
the OR of its two labels. When singles are allowed, testing (i,i) is a
singleton. The strict model requires distinct endpoints at **every** node.

A tree identifies the items if its transcript determines their labels.
In particular, leaves may not leave two different answers possible.
-/
namespace PairTesting

abbrev Labels := Nat → Bool
abbrev Family := Labels → Prop
abbrev Items := List Nat
abbrev Edge := Nat × Nat
abbrev Matching := List Edge

def answer (x y : Nat) (f : Labels) : Bool := f x || f y

def legal (U : Items) (singles : Bool) (x y : Nat) : Prop :=
  x ∈ U ∧ y ∈ U ∧ (x ≠ y ∨ singles = true)

def Agree (I : Items) (f g : Labels) : Prop := ∀ x ∈ I, f x = g x

def weight (I : Items) (d : Nat) : Family := fun f => I.countP f = d

def hit (E : Matching) (f : Labels) : Prop :=
  ∀ e ∈ E, answer e.1 e.2 f = true

/-- The active labels, with each matched pair listed before the free items. -/
def items : Matching → Items → Items
  | [], R => R
  | (x,y) :: E, R => x :: y :: items E R

@[simp] theorem items_nil (R : Items) : items [] R = R := rfl
@[simp] theorem items_cons (x y : Nat) (E : Matching) (R : Items) :
    items ((x,y)::E) R = x :: y :: items E R := rfl

@[simp] theorem items_length (E : Matching) (R : Items) :
    (items E R).length = 2*E.length + R.length := by
  induction E with
  | nil => simp
  | cons e _ ih => obtain ⟨x,y⟩ := e; simp; omega

@[simp] theorem hit_cons (x y : Nat) (E : Matching) (f : Labels) :
    hit ((x,y)::E) f ↔ answer x y f = true ∧ hit E f := by
  simp [hit]

theorem items_free (E : Matching) (R : Items) : R ⊆ items E R := by
  induction E with
  | nil => exact fun _ h => h
  | cons e _ ih =>
    obtain ⟨x,y⟩ := e
    intro i hi
    simp only [items, List.mem_cons]
    exact .inr (.inr (ih hi))

theorem items_perm (E : Matching) {R S : Items} (h : R.Perm S) :
    (items E R).Perm (items E S) := by
  induction E with
  | nil => exact h
  | cons e _ ih =>
    obtain ⟨x,y⟩ := e
    exact ih.cons y |>.cons x

theorem items_pull (E : Matching) (i : Nat) (R : Items) :
    (items E (i::R)).Perm (i :: items E R) := by
  induction E with
  | nil => exact .refl _
  | cons e _ ih =>
    obtain ⟨x,y⟩ := e
    exact ((ih.cons y).cons x).trans
      (((List.Perm.swap i y _).cons x).trans (List.Perm.swap i x _))

theorem count_ge {E : Matching} {R : Items} {f : Labels} (h : hit E f) :
    E.length + R.countP f ≤ (items E R).countP f := by
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hxy, he⟩ := (hit_cons _ _ _ _).mp h
    specialize ih he
    simp only [answer, Bool.or_eq_true] at hxy
    simp only [items_cons, List.countP_cons, List.length_cons]
    rcases hxy with h1 | h2
    · simp only [h1, if_true]; omega
    · simp only [h2, if_true]; omega

inductive Tree where
  | done
  | test (x y : Nat) (no yes : Tree)

namespace Tree

def depth : Tree → Nat
  | .done => 0
  | .test _ _ l r => max l.depth r.depth + 1

def valid (U : Items) (singles : Bool) : Tree → Prop
  | .done => True
  | .test x y l r => legal U singles x y ∧ valid U singles l ∧ valid U singles r

def trace : Tree → Labels → List Bool
  | .done, _ => []
  | .test x y l r, f =>
    answer x y f :: (if answer x y f then trace r f else trace l f)

def identifies (t : Tree) (I : Items) (S : Family) : Prop :=
  ∀ f g, S f → S g → t.trace f = t.trace g → Agree I f g

end Tree

/-- U is the physical population, I the requested labels and S the promise. -/
def Solves (U : Items) (singles : Bool) (I : Items) (S : Family) (k : Nat) : Prop :=
  ∃ t : Tree, t.valid U singles ∧ t.depth ≤ k ∧ t.identifies I S

/-- The unconditioned problem on items numbered 0 through n-1. -/
def Can (singles : Bool) (n d k : Nat) : Prop :=
  Solves (List.range n) singles (List.range n) (weight (List.range n) d) k

/-- All defect counts in [a,d] are possible. No free good item is given. -/
def CanInterval (b : Bool) (n a d k : Nat) : Prop :=
  let U := List.range n
  Solves U b U (fun f => a ≤ U.countP f ∧ U.countP f ≤ d) k

/-- Upper bound and matching lower bound, in the same adaptive model. -/
def Optimum (singles : Bool) (n d k : Nat) : Prop :=
  Can singles n d k ∧ ∀ h, Can singles n d h → k ≤ h

def cost (n d : Nat) : Nat := (n + 3*d) / 2 - 1

def conjectured (n d : Nat) : Nat := (n+1)/2 + 2*d - 3

end PairTesting
