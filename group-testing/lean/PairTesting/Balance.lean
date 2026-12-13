import PairTesting.Assembly
import PairTesting.GraphLower

/-!
The edge count from the graph peeling argument is also the number of
edges in a union of balanced cliques. We allow a final full layer in
B_value, so decreasing the largest block needs no divisibility cases.
-/
namespace PairTesting
namespace Blocks

theorem tri_add (x y : Nat) : tri (x+y) = tri x + tri y + x*y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← Nat.add_assoc,tri_succ,ih,tri_succ,Nat.mul_succ]
    omega

theorem tri_twice (m : Nat) : 2 * tri m = m * (m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tri_succ,Nat.mul_add,ih,Nat.succ_sub_one,Nat.succ_mul m m]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one,Nat.mul_succ (m+1) m]
      omega

end Blocks

namespace Graph
open Blocks

variable {m r q s k : Nat}

theorem layers_small (k : Nat) (h : m ≤ r) : layers k m r = 0 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => rw [layers,Nat.sub_eq_zero_of_le h,ih (Nat.zero_le _),Nat.zero_add]

theorem layers_value (hs : s ≤ r) (hk : q ≤ k) :
    layers k (r*q+s) r = r * tri q + q*s := by
  induction q generalizing k with
  | zero => simpa using layers_small k hs
  | succ q ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,Nat.mul_succ,show r*q+r+s-r = r*q+s by omega,ih (by omega),
          tri_succ,Nat.mul_add,Nat.succ_mul q s]
      omega

theorem B_value (hr : 0 < r) (hs : s ≤ r) (e : m = r*q+s) :
    B m r = r * tri q + q*s := by
  subst m
  apply layers_value hs
  have h := Nat.mul_le_mul_right q hr
  rw [Nat.one_mul] at h
  omega

theorem B_formula (m : Nat) (hr : 0 < r) :
    B m r = r * tri (m/r) + m/r * (m%r) :=
  B_value hr (Nat.le_of_lt (Nat.mod_lt m hr)) (Nat.div_add_mod m r).symm

theorem B_succ (m : Nat) (hr : 0 < r) : B (m+1) r = B m r + m/r := by
  have h := Nat.mod_lt m hr
  have e := Nat.div_add_mod m r
  rw [B_value (q := m/r) (s := m%r+1) hr (by omega) (by omega),
    B_formula m hr,Nat.mul_succ,Nat.add_assoc]

theorem B_small (h : m ≤ r) : B m r = 0 := layers_small _ h

theorem B_one (m : Nat) : B m 1 = tri m := by simp [B_formula m (by decide : 0 < 1), Nat.mod_one]

theorem B_two {u v : Nat} (lo : u ≤ v) (hi : v ≤ u+1) :
    B (u+v) 2 = tri u + tri v := by
  rcases Nat.eq_or_lt_of_le lo with e|e
  · subst v
    rw [B_value (q := u) (s := 0) (by decide : 0 < 2) (by decide) (by omega)]
    simp [Nat.two_mul]
  · rw [show v = u+1 by omega,
      B_value (q := u) (s := 1) (by decide : 0 < 2) (by decide) (by omega),tri_succ]
    omega

theorem B_halves (t : Nat) :
    B t 2 + (t/2)*((t+1)/2) = tri t := by
  have h : t/2 + (t+1)/2 = t := by omega
  have eq := B_two (u := t/2) (v := (t+1)/2) (by omega) (by omega)
  have sum := tri_add (t/2) ((t+1)/2)
  rw [h] at eq sum
  rw [eq,← sum]

theorem halves_mul (t : Nat) : (t/2)*((t+1)/2) = t*t/4 := by
  have decomp : t = 2*(t/2) ∨ t = 2*(t/2)+1 := by omega
  rcases decomp with h|h
  · have e : (t+1)/2 = t/2 := by omega
    have he := congrArg (fun a : Nat => a*a) h
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at he
    rw [e]; omega
  · have e : (t+1)/2 = t/2+1 := by omega
    have he := congrArg (fun a : Nat => a*a) h
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at he
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at he
    rw [e,Nat.mul_succ]; omega

/-- Only the first two peeling terms can be nonzero in this range. -/
theorem B_short (hr : 0 < r) (h : m ≤ 3*r) :
    B m r = (m-r)+(m-2*r) := by
  by_cases a : m ≤ r
  · rw [B_small a]; omega
  by_cases b : m ≤ 2*r
  · rw [B_value (q := 1) (s := m-r) hr (by omega) (by omega)]
    simp [tri]
    omega
  · rw [B_value (q := 2) (s := m-2*r) hr (by omega) (by omega)]
    simp [tri]
    omega

end Graph
end PairTesting
