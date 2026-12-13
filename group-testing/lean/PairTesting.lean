import PairTesting.Conditioned
import PairTesting.Strip

namespace PairTesting

/-- Every positive defect count strictly below half the population.
The algorithm receives no known clean item and tests exactly two at a time. -/
theorem pairs_exact {n d : Nat} (hd : 0 < d) (h : 2*d < n) :
    Optimum false n d ((n + 3*d)/2 - 1) :=
  ⟨pairs_upper hd h, fun _ => pairs_lower hd (by omega)⟩

/-- The corresponding model with singleton and two-item probes. -/
theorem singles_exact {n d : Nat} (hd : 0 < d) (h : d < n) :
    Optimum true n d (min (n-1) ((n + 3*d)/2 - 1)) :=
  ⟨singles_upper, fun _ => singles_lower hd h⟩

/-- In the domain of Conjecture 4.4 of arXiv:1407.3631, its
asserted equality holds exactly on the following two slices. -/
theorem equality_cases {n d : Nat} (hd : 3 ≤ d) (h : d ≤ n/2 - 1) :
    Optimum false n d (conjectured n d) ↔ d = 3 ∨ (d = 4 ∧ n % 2 = 0) := by
  have opt := pairs_exact (n := n) (d := d) (by omega) (by omega)
  constructor
  · intro e
    have a := e.2 _ opt.1
    have b := opt.2 _ e.1
    unfold conjectured at a b
    omega
  · intro e
    rw [show conjectured n d = (n + 3*d)/2 - 1 by unfold conjectured; omega]
    exact opt

theorem counterexample :
    Optimum false 11 4 10 ∧ conjectured 11 4 = 11 :=
  ⟨pairs_exact (n := 11) (d := 4) (by decide) (by decide), rfl⟩

private theorem interval_root {b : Bool} {n a d k : Nat} :
    CanInterval b n a d k ↔ Interval b [] (List.range n) a d k := by
  simp only [CanInterval, Interval, items_nil, hit, List.not_mem_nil, false_implies,
    implies_true, and_true]

/-- The uncertainty surcharge is exactly the effect of appending one item. -/
theorem pairs_interval {n a d k : Nat} (ad : a < d) (h : 2*d < n) :
    CanInterval false n a d k ↔ (n+1+3*d)/2 - 1 ≤ k := by
  rw [interval_root, interval_exact (E := []) (R := List.range n) List.nodup_range (Nat.zero_le _)
    (by simp; omega) ad (by simp; omega)]
  simp [Lower.score,show 0 ≠ d by omega,cost]

/-- Includes the case a = 0, d = n, in which every assignment is possible. -/
theorem singles_interval {n a d k : Nat} (ad : a < d) (h : d ≤ n) :
    CanInterval true n a d k ↔ min n ((n+1+3*d)/2 - 1) ≤ k := by
  rw [interval_root, interval_exact (E := []) (R := List.range n) List.nodup_range (Nat.zero_le _)
    (by simpa using h) ad (by simp)]
  simp [Lower.score,show 0 ≠ d by omega,cost]

/-- The additive excess in the 2014 expression, including both parities. -/
theorem conjecture_gap {n d : Nat} (hd : 3 ≤ d) :
    conjectured n d = cost n d + ((d + n%2 + 1)/2 - 2) := by
  unfold conjectured cost
  by_cases hn : n % 2 = 0 <;> by_cases he : d % 2 = 0 <;> omega

/-- No smaller population in the conjecture's domain is a counterexample. -/
theorem minimal_counterexample {n d : Nat} (hd : 3 ≤ d) (h : d ≤ n/2 - 1)
    (bad : ¬Optimum false n d (conjectured n d)) : 11 ≤ n := by
  rw [equality_cases hd h] at bad
  omega

#print axioms pairs_dense
#print axioms pairs_dense_interval
#print axioms Blocks.plan
#print axioms Blocks.criterion
#print axioms fixed_clean
#print axioms fixed_clean_interval
#print axioms early_threshold
#print axioms pairs_certified
#print axioms interval_certified
#print axioms gap37
#print axioms gap34
#print axioms Blocks.strip_cases
#print axioms Blocks.strip_budget
#print axioms all_before_37
#print axioms all_before_34
#print axioms Graph.lower_exact
#print axioms Graph.lower_interval
#print axioms Blocks.crossing
#print axioms interval_exact
#print axioms pairs_interval
#print axioms singles_interval
#print axioms conjecture_gap
#print axioms minimal_counterexample
#print axioms conditioned_exact
#print axioms pairs_exact
#print axioms singles_exact
#print axioms equality_cases
#print axioms counterexample

end PairTesting
