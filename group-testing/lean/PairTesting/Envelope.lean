import PairTesting.Exact

/-!
Each filling of r cliques has B(m,r) >= q m - r binom(q+1,2).
Equality holds precisely on the entire layer rq <= m <= r(q+1).
This gives necessary as well as sufficient conditions for a split of
the vertices to attain the balanced cost.
-/
namespace PairTesting.Graph
open Blocks

variable {m r s u v q : Nat}

theorem B_layer (m : Nat) (hr : 0 < r) : B (m+r) r = m+B m r := by
  have e := Nat.div_add_mod m r
  have h := Nat.le_of_lt (Nat.mod_lt m hr)
  rw [B_value (q := m/r+1) (s := m%r) hr h (by rw [Nat.mul_succ]; omega),
      B_formula m hr,tri_succ,Nat.mul_add,Nat.succ_mul]
  omega

def Layer (m r q : Nat) : Prop := r*q ≤ m ∧ m ≤ r*(q+1)

theorem support (hr : 0 < r) (q m : Nat) :
    q*m ≤ B m r + r*tri (q+1) ∧
    (q*m = B m r + r*tri (q+1) ↔ Layer m r q) := by
  induction q generalizing m with
  | zero =>
    simp only [Nat.zero_mul,tri_succ,tri_zero,Nat.add_zero,Nat.mul_zero,Nat.mul_one,
      Nat.zero_le,true_and,Layer]
    by_cases h : m ≤ r
    · simp [B_small h,h]
    · have e : B m r = m-r+B (m-r) r := by
        simpa only [Nat.sub_add_cancel (show r ≤ m by omega)] using B_layer (m-r) hr
      omega
  | succ q ih =>
    by_cases h : m < r
    · have a := Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos q)
      have b := Nat.mul_le_mul_left r (Nat.succ_pos q)
      rw [Nat.mul_comm (q+1) r] at a
      rw [Nat.mul_one] at b
      have e : r*tri (q+1+1) = r*tri (q+1) + r*(q+1) := by rw [tri_succ,Nat.mul_add]
      unfold Layer
      simp only [Nat.succ_eq_add_one] at a b ⊢
      omega
    · obtain ⟨n,rfl⟩ : ∃ n, m = n+r := ⟨m-r,by omega⟩
      have i := ih n
      unfold Layer at i ⊢
      rw [B_layer n hr,tri_succ (q+1),Nat.mul_add r (tri (q+1)),Nat.mul_add (q+1),
        Nat.mul_comm (q+1) r,Nat.succ_mul q n,Nat.mul_succ r (q+1),Nat.mul_succ r q]
      rw [Nat.mul_succ r q] at i
      omega

theorem split_exact (hr : 0 < r) (hs : 0 < s) (sz : u+v=m) (h : Layer m (r+s) q) :
    B m (r+s) ≤ B u r + B v s ∧
    (B m (r+s) = B u r + B v s ↔ Layer u r q ∧ Layer v s q) := by
  have e := (support (by omega : 0 < r+s) q m).2.mpr h
  have a := support hr q u
  have b := support hs q v
  rw [← sz,Nat.mul_add,Nat.add_mul,sz] at e
  rw [← a.2,← b.2]
  have := a.1
  have := b.1
  omega

theorem layer_of_div (hr : 0 < r) (m : Nat) :
    r*(m/r) ≤ m ∧ m < r*(m/r+1) := by
  have a := Nat.div_add_mod m r
  have c := Nat.mod_lt m hr
  rw [Nat.mul_succ]
  omega

/-- The smallest left subtotal of a balanced split. -/
def leftMin (m r s : Nat) :=
  let q := m/(r+s)
  max (r*q) (m - s*(q+1))

/-- The largest left subtotal of a balanced split. -/
def leftMax (m r s : Nat) :=
  let q := m/(r+s)
  min (r*(q+1)) (m - s*q)

theorem split_interval (hr : 0 < r) (hs : 0 < s) (hu : u ≤ m) :
    B m (r+s) ≤ B u r + B (m-u) s ∧
    (B m (r+s) = B u r + B (m-u) s ↔ leftMin m r s ≤ u ∧ u ≤ leftMax m r s) := by
  have h := layer_of_div (by omega : 0 < r+s) m
  have e := split_exact (u := u) (v := m-u) (m := m) hr hs (by omega)
    (q := m/(r+s)) ⟨h.1,Nat.le_of_lt h.2⟩
  simp only [Nat.add_mul] at h
  unfold Layer at e
  unfold leftMin leftMax
  dsimp only
  omega

theorem split_nonempty (m : Nat) (hr : 0 < r) (hs : 0 < s) :
    leftMin m r s ≤ leftMax m r s ∧ leftMax m r s ≤ m := by
  have h := layer_of_div (by omega : 0 < r+s) m
  simp only [Nat.add_mul] at h
  have a := Nat.mul_le_mul_left r (Nat.le_succ (m/(r+s)))
  have b := Nat.mul_le_mul_left s (Nat.le_succ (m/(r+s)))
  unfold leftMin leftMax
  dsimp only
  simp only [Nat.succ_eq_add_one] at a b
  omega

end PairTesting.Graph
