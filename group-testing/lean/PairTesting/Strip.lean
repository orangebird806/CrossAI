import PairTesting.Examples

/-!
Arithmetic around the simultaneous equality case.

The theorems below check which parameters in 2g < d ≤ 3g require the
additional graph argument. In exceptional cases we certify the old
lower bound, the one-step upper bound, and the strict gap for all block
plans. No assumption about the new graph argument is made here.
-/

namespace PairTesting.Blocks
open Graph

variable {b : Bool} {d g n k a : Nat}

/-- The two exceptional families inside the enlarged strip. -/
def exception (b : Bool) (d g : Nat) : Prop :=
  (2*g < d ∧ d+3 ≤ 3*g ∧ (g+b.toNat)/2 = 6) ∨
  (d = 3*g ∧ (g+b.toNat)/2 = 9)

instance (b : Bool) (d g : Nat) : Decidable (exception b d g) := by
  unfold exception
  infer_instance

/-- In the new exact range, the two elementary graph bounds suffice
everywhere except these two families. -/
private def audit (b : Bool) (d g : Nat) : Bool :=
  if 2*g < d ∧ d ≤ 3*g ∧ 3 ≤ g then
    let x := (g+b.toNat)/2
    let td := atD d g
    let ta := atA d g
    let gap := decide (threshold d g td < x ∧ x < threshold d g ta)
    if gap then
      decide (exception b d g ∧ targetD d g = targetA b d g ∧ td+1 = ta ∧
        planCost b d g td = targetD d g+1)
    else decide (¬exception b d g)
  else true

private def auditStrip (b : Bool) : Bool :=
  (List.range 20).all fun r => (List.range (3*r+1)).all fun s => audit b s r

private theorem stripChecked (b : Bool) : auditStrip b = true := by
  cases b <;> decide

theorem strip_cases (b : Bool) (hg : 3 ≤ g) (lo : 2*g < d) (hi : d ≤ 3*g) :
    (¬exception b d g ∧ closes b d g) ∨
    (exception b d g ∧ ¬closes b d g ∧ targetD d g = targetA b d g ∧
      atD d g + 1 = atA d g ∧ planCost b d g (atD d g) = targetD d g + 1) := by
  by_cases small : g < 20
  · have h := List.all_eq_true.mp (List.all_eq_true.mp (stripChecked b) g
      (List.mem_range.mpr small)) d (List.mem_range.mpr (by omega))
    simp only [audit,lo,hi,hg,and_self,if_true] at h
    unfold closes
    split at h
    · rename_i ht
      simp only [decide_eq_true_eq] at h ht
      exact .inr ⟨h.1,by omega,h.2⟩
    · rename_i ht
      simp only [decide_eq_true_eq] at h ht
      exact .inl ⟨h,by omega⟩
  · have two : 2 = (d-1)/g := by
      apply Eq.symm
      apply Nat.div_eq_of_lt_le (by omega) (by omega)
    have t := early_threshold hg two
    refine .inl ⟨?_,.inr ?_⟩
    · unfold exception; omega
    · omega

theorem strip_budget (b : Bool) (hg : 3 ≤ g) (lo : 2*g < d) (hi : d ≤ 3*g) :
    let price := bound b d g + if exception b d g then 1 else 0
    (∃ t, t < d ∧ planCost b d g t ≤ price) ∧
      ∀ t, t < d → price ≤ planCost b d g t := by
  dsimp only
  rcases strip_cases b hg lo hi with ⟨notEx,ok⟩|⟨ex,no,eq,_,att⟩
  · rw [if_neg notEx, Nat.add_zero]
    refine ⟨sufficient hg (by omega) ok,?_⟩
    intro t lt
    rw [target_bound]
    have := (late_lower hg lt).1
    have := (early_lower b hg lt).1
    unfold planCost
    omega
  · rw [if_pos ex]
    constructor
    · refine ⟨_,(late_min hg (by omega : 2 ≤ d)).1,?_⟩
      rw [target_bound,att,eq,Nat.max_self]
      exact Nat.le_refl _
    · intro t lt
      have h : ¬planCost b d g t ≤ bound b d g :=
        fun bad => no ((criterion b hg lo).mp ⟨t,lt,bad⟩)
      omega

end PairTesting.Blocks
