import PairTesting.Envelope

/-!
A finite criterion for the gap between the two explicit bounds. This
does not assert that an arbitrary adaptive tree has to follow a block
strategy. It identifies precisely when these bounds give the answer.
-/
namespace PairTesting.Blocks
open Graph

variable {b : Bool} {t u d g n a k : Nat}

def targetA (b : Bool) (d g : Nat) := cost (d+g+b.toNat) d + B (d-1) g
def targetD (d g : Nat) := 2*d+B d (g-1)

theorem target_bound (b : Bool) (d g : Nat) :
    bound b d g = max (targetD d g) (targetA b d g) := by
  simp [bound,targetD,targetA,cost_decomp]

def atA (d g : Nat) := leftMin (d-1) 2 (g-2)
def atD (d g : Nat) := leftMax d 1 (g-2)
def threshold (d g t : Nat) := 1+t*t/4+(d-1-t)/(g-2)

theorem difference (b : Bool) (hg : 3 ≤ g) (ht : t < d) :
    lateCost d g t + (g+b.toNat)/2 = earlyCost b d g t + threshold d g t := by
  have div := B_halves t
  rw [halves_mul] at div
  have eq := B_succ (d-1-t) (show 0 < g-2 by omega)
  rw [show d-1-t+1 = d-t by omega] at eq
  unfold earlyCost lateCost threshold
  rw [cost_decomp,eq,div.symm]
  omega

theorem threshold_step (d : Nat) (hg : 3 ≤ g) (pos : 1 ≤ t) :
    threshold d g t ≤ threshold d g (t+1) := by
  have more : t*t/4+1 ≤ (t+1)*(t+1)/4 := by
    by_cases one : t = 1
    · subst t; decide
    · rw [Nat.succ_mul,Nat.mul_succ t t]
      omega
  have h := layer_of_div (show 0 < g-2 by omega) (d-1-t)
  have h' := layer_of_div (show 0 < g-2 by omega) (d-1-(t+1))
  have fewer : (d-1-t)/(g-2) ≤ (d-1-(t+1))/(g-2)+1 := by
    apply (Nat.div_le_iff_le_mul (by omega : 0 < g-2)).mpr
    rw [Nat.mul_comm]
    omega
  unfold threshold
  omega

theorem threshold_mono (d : Nat) (hg : 3 ≤ g) (pos : 1 ≤ t) (le : t ≤ u) :
    threshold d g t ≤ threshold d g u := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (threshold_step d hg (Nat.le_trans pos h))

theorem early_min (b : Bool) (d : Nat) (hg : 3 ≤ g) :
    atA d g ≤ d-1 ∧ earlyCost b d g (atA d g) = targetA b d g := by
  have h := split_nonempty (d-1) (by decide : 0 < 2) (show 0 < g-2 by omega)
  have le := Nat.le_trans h.1 h.2
  have eq := (split_interval (by decide : 0 < 2) (show 0 < g-2 by omega) le).2.mpr
    ⟨Nat.le_refl _,h.1⟩
  rw [show 2+(g-2)=g by omega] at eq
  refine ⟨le,?_⟩
  unfold earlyCost targetA atA
  rw [Nat.add_assoc,← eq]

theorem early_lower (b : Bool) (hg : 3 ≤ g) (ht : t < d) :
    targetA b d g ≤ earlyCost b d g t ∧
    (earlyCost b d g t = targetA b d g → atA d g ≤ t) := by
  have h := split_interval (by decide : 0 < 2) (show 0 < g-2 by omega)
    (show t ≤ d-1 by omega)
  rw [show 2+(g-2)=g by omega] at h
  unfold targetA earlyCost atA
  omega

theorem late_min (hg : 3 ≤ g) (hd : 2 ≤ d) :
    atD d g < d ∧ lateCost d g (atD d g) = targetD d g := by
  have h := split_nonempty d (by decide : 0 < 1) (show 0 < g-2 by omega)
  have eq := (split_interval (by decide : 0 < 1) (show 0 < g-2 by omega) h.2).2.mpr
    ⟨h.1,Nat.le_refl _⟩
  rw [show 1+(g-2)=g-1 by omega,B_one] at eq
  constructor
  · have a := Nat.div_lt_self (n := d) (k := 1+(g-2)) (by omega) (by omega)
    by_cases z : d/(1+(g-2)) = 0
    · simp [atD,leftMax,z]; omega
    · have p := Nat.mul_pos (show 0 < g-2 by omega) (Nat.pos_of_ne_zero z)
      unfold atD leftMax
      dsimp only
      omega
  · unfold lateCost targetD atD
    rw [Nat.add_assoc,← eq]

theorem late_lower (hg : 3 ≤ g) (ht : t < d) :
    targetD d g ≤ lateCost d g t ∧
    (lateCost d g t = targetD d g → d/(g-1) ≤ t ∧ t ≤ atD d g) := by
  have h := split_interval (by decide : 0 < 1) (show 0 < g-2 by omega)
    (show t ≤ d by omega)
  rw [show 1+(g-2)=g-1 by omega,B_one] at h
  have le : d/(g-1) ≤ leftMin d 1 (g-2) := by
    simp [leftMin,show 1+(g-2)=g-1 by omega]
    omega
  unfold targetD lateCost atD
  omega

def closes (b : Bool) (d g : Nat) : Prop :=
  (g+b.toNat)/2 ≤ threshold d g (atD d g) ∨
    threshold d g (atA d g) ≤ (g+b.toNat)/2

/-- For d >= 2 each of the two comparisons supplies a concrete split
that attains the general lower bound. -/
theorem sufficient (hg : 3 ≤ g) (hd : 2 ≤ d) (ok : closes b d g) :
    ∃ t, t < d ∧ planCost b d g t ≤ bound b d g := by
  rw [target_bound]
  unfold planCost
  rcases ok with a|a
  · obtain ⟨h,e⟩ := late_min hg hd
    have := difference b hg h
    exact ⟨_,h,by omega⟩
  · obtain ⟨h,e⟩ := early_min b d hg
    have lim : atA d g < d := by omega
    have := difference b hg lim
    exact ⟨_,lim,by omega⟩

/-- In the only remaining range, d > 2g, the same criterion is necessary
for the two bounds to coincide. It is not a lower bound on other trees. -/
theorem criterion (b : Bool) (hg : 3 ≤ g) (hd : 2*g < d) :
    (∃ t, t < d ∧ planCost b d g t ≤ bound b d g) ↔ closes b d g := by
  refine ⟨?_,sufficient hg (by omega)⟩
  rintro ⟨t,ht,pay⟩
  rw [target_bound] at pay
  unfold planCost at pay
  have gap := difference b hg ht
  by_cases dom : targetA b d g ≤ targetD d g
  · obtain ⟨le,imp⟩ := late_lower hg ht
    obtain ⟨lo,hi⟩ := imp (by omega)
    have p : 1 ≤ d/(g-1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have := threshold_mono d hg (Nat.le_trans p lo) hi
    exact .inl (by omega)
  · obtain ⟨le,imp⟩ := early_lower b hg ht
    have hi := imp (by omega)
    have p : 1 ≤ (d-1)/(2+(g-2)) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have lo : 1 ≤ atA d g := by unfold atA leftMin; dsimp only; omega
    have := threshold_mono d hg lo hi
    exact .inr (by omega)

end PairTesting.Blocks
