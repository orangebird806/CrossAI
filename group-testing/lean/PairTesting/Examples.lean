import PairTesting.Consequences

/-!
The first strict gaps between the original bounds. All arithmetic in these
examples is checked by the kernel. The smaller cases use only the finite
criterion and Theorem 3, not a search through arbitrary decision trees.
-/
namespace PairTesting
open Graph Blocks Upper

/-- Bound checks for a rectangular collection of finite parameters
sliced by n=d+g. No claim about a gap in the true optimum is made. -/
def testGap (b : Bool) (n d : Nat) : Bool :=
  let g := n-d
  decide (2*g < d ∧ 3 ≤ g ∧
    threshold d g (atD d g) < (g+b.toNat)/2 ∧
    (g+b.toNat)/2 < threshold d g (atA d g))

def below (b : Bool) (n : Nat) : Bool :=
  (List.range n).all fun m => (List.range m).all fun d => !testGap b m d

theorem smaller_ok {b : Bool} {m n d : Nat}
    (h : below b n = true) (sm : m < n) (hg : d+2 ≤ m) :
    certified b d (m-d) := by
  have c := List.all_eq_true.mp
    (List.all_eq_true.mp h m (List.mem_range.mpr sm)) d (List.mem_range.mpr (by omega))
  simp only [testGap,Bool.not_eq_true',decide_eq_false_iff_not] at c
  unfold certified closes
  omega

theorem all_before_37 {n d : Nat} (hd : 0 < d) (hg : d+2 ≤ n) (h : n < 37) :
    Optimum false n d (bound false d (n-d)) :=
  pairs_certified hd hg (smaller_ok (by decide : below false 37 = true) h hg)

theorem all_before_34 {n d a k : Nat} (ad : a < d) (hg : d+2 ≤ n) (h : n < 34) :
    CanInterval false n a d k ↔ bound true d (n-d) ≤ k :=
  interval_certified ad hg (smaller_ok (by decide : below true 34 = true) h hg)

theorem gap37 :
    (∀ k, Can false 37 25 k → 67 ≤ k) ∧ Can false 37 25 68 ∧
    (∀ t, t < 25 → 68 ≤ planCost false 25 12 t) := by
  refine ⟨fun _ => lower_exact (by decide) (by decide),?_,?_⟩
  · exact plan (t := 3) (d := 25) (g := 12) List.nodup_range (by decide)
      (by decide) (by decide) (fun _ h => Count.exact h) (by decide)
  · have no : ¬closes false 25 12 := by unfold closes; decide
    intro t ht
    apply Classical.byContradiction
    intro bad
    exact no ((criterion false (by decide) (by decide)).mp ⟨t,ht,
      by rw [show bound false 25 12 = 67 by decide]; omega⟩)

theorem gap34 {a : Nat} (h : a < 23) :
    (∀ k, CanInterval false 34 a 23 k → 62 ≤ k) ∧ CanInterval false 34 a 23 63 ∧
    (∀ t, t < 23 → 63 ≤ planCost true 23 11 t) := by
  refine ⟨fun _ => lower_interval h (by decide),?_,?_⟩
  · exact plan (t := 3) (d := 23) (g := 11) (b := true) List.nodup_range
      (by decide) (by decide) (by decide) (fun _ u => ⟨u.2,by simp⟩) (by decide)
  · have no : ¬closes true 23 11 := by unfold closes; decide
    intro t ht
    apply Classical.byContradiction
    intro bad
    exact no ((criterion true (by decide) (by decide)).mp ⟨t,ht,
      by rw [show bound true 23 11 = 62 by decide]; omega⟩)

end PairTesting
