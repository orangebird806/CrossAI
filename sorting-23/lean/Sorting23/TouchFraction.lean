import Std

namespace TouchFraction

/-- The search supplies the cap 10120 for a node with two untouched keys.
This theorem checks the subsequent counting bound, not that search. -/
theorem more_than_quarter (late early lateNodes otherNodes : Nat)
    (nodeCap : lateNodes + otherNodes ≤ 2305843009213693952)
    (histories : late + early = 25852016738884976640000)
    (lateCap : late ≤ 10120 * lateNodes)
    (otherCap : early ≤ 16384 * otherNodes) :
    4 * early > 25852016738884976640000 := by omega

#print axioms more_than_quarter
end TouchFraction
