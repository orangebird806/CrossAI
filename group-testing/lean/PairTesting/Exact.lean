import PairTesting.Partition

/-!
Both promises attain the same pair of graph bounds with the relevant
floor term.  Theorem 3: for d <= 2g the two terms of the upper bound
can simultaneously be individually optimal.
-/
namespace PairTesting
open Graph Blocks Upper

variable {U : Items} {S : Family} {b : Bool} {d g n k a t : Nat}

theorem cost_decomp (d g : Nat) (b : Bool) :
    cost (d+g+b.toNat) d = 2*d+(g+b.toNat)/2-1 := by unfold cost; omega

/-- One split t balances both the decremented and the merged vector. -/
theorem balanced_plan (hd : 0 < d) (hg : 3 ≤ g) (range : d ≤ 2*g) :
    ∃ t, t < d ∧ B t 2 + B (d-1-t) (g-2) = B (d-1) g ∧
      tri t + B (d-t) (g-2) = B d (g-1) := by
  have a := B_short (m := d-1) (r := g) (by omega) (by omega)
  have c := B_short (m := d) (r := g-1) (by omega) (by omega)
  have b := fun t (lim : d-t ≤ 3*(g-2)) =>
    B_short (m := d-1-t) (r := g-2) (by omega) (by omega)
  have e := fun t (lim : d-t ≤ 3*(g-2)) =>
    B_short (m := d-t) (r := g-2) (by omega) lim
  by_cases lo : d ≤ g-2
  · refine ⟨0,hd,?_⟩
    rw [a,c,b 0 (by omega),e 0 (by omega),show B 0 2 = 0 by rfl,tri_zero]
    omega
  by_cases near : d = g-1
  · refine ⟨1,by omega,?_⟩
    rw [a,c,b 1 (by omega),e 1 (by omega),show B 1 2 = 0 by rfl,show tri 1 = 0 by rfl]
    omega
  by_cases mid : d ≤ 2*g-2
  · refine ⟨2,by omega,?_⟩
    rw [a,c,b 2 (by omega),e 2 (by omega),show B 2 2 = 0 by rfl,show tri 2 = 1 by rfl]
    omega
  · refine ⟨3,by omega,?_⟩
    rw [a,c,b 3 (by omega),e 3 (by omega),show B 3 2 = 1 by rfl,show tri 3 = 3 by rfl]
    omega

theorem attain (nd : U.Nodup) (sz : U.length = d+g) (hd : 0 < d) (hg : 2 ≤ g)
    (range : d ≤ 2*g ∨ g = 2) (known : ∀ f, S f → Count b U d f)
    (pay : bound b d g ≤ k) : Solves U false U S k := by
  unfold bound at pay
  by_cases two : g = 2
  · subst g
    rw [show 2-1 = 1 by rfl,B_one] at pay
    exact two_blocks nd sz hd known (by omega)
  obtain ⟨t,ht,eq,eq'⟩ := balanced_plan hd (by omega : 3 ≤ g) (by omega)
  apply plan nd sz (by omega) ht known
  unfold planCost earlyCost lateCost
  rw [cost_decomp, Nat.add_assoc,eq, Nat.add_assoc (2*d),eq']
  omega

theorem pairs_dense {n d : Nat} (hd : 0 < d) (hg : d+2 ≤ n)
    (range : 3*d ≤ 2*n ∨ n = d+2) :
    Optimum false n d (bound false d (n-d)) :=
  ⟨attain (g := n-d) List.nodup_range (by simp; omega) hd (by omega) (by omega)
     (fun _ h => Count.exact h) (Nat.le_refl _),
    fun _ => lower_exact hd hg⟩

theorem pairs_dense_interval (ad : a < d) (hg : d+2 ≤ n)
    (range : 3*d ≤ 2*n ∨ n = d+2) :
    CanInterval false n a d k ↔ bound true d (n-d) ≤ k :=
  ⟨lower_interval ad hg,fun pay =>
    attain List.nodup_range (by simp; omega) (by omega) (by omega) (by omega)
      (fun _ h => ⟨h.2,by simp⟩) pay⟩

end PairTesting
