import PairTesting.Threshold

/-!
Using the threshold test, and two simpler sufficient conditions for
the extreme regimes. They confine any gap to d of order g^(3/2).
-/
namespace PairTesting
open Graph Blocks Upper

variable {U : Items} {S : Family} {b : Bool} {d g n k a q p : Nat}

theorem verified_plan (nd : U.Nodup) (sz : U.length = d+g)
    (hg : 3 ≤ g) (hd : 2 ≤ d) (ok : closes b d g)
    (known : ∀ f, S f → Count b U d f) (pay : bound b d g ≤ k) :
    Solves U false U S k := by
  obtain ⟨t,ht,price⟩ := sufficient hg hd ok
  exact plan nd sz hg ht known (Nat.le_trans price pay)

def certified (b : Bool) (d g : Nat) :=
  (d ≤ 2*g ∨ g = 2) ∨ closes b d g

theorem verified_upper (nd : U.Nodup) (sz : U.length = d+g)
    (hg : 2 ≤ g) (hd : 0 < d) (ok : certified b d g)
    (known : ∀ f, S f → Count b U d f) (pay : bound b d g ≤ k) :
    Solves U false U S k := by
  by_cases easy : d ≤ 2*g ∨ g = 2
  · exact attain nd sz hd hg easy known pay
  · exact verified_plan nd sz (by omega) (by omega) (ok.resolve_left easy) known pay

theorem pairs_certified (hd : 0 < d) (hg : d+2 ≤ n) (ok : certified false d (n-d)) :
    Optimum false n d (bound false d (n-d)) :=
  ⟨verified_upper List.nodup_range (by simp; omega) (by omega) hd ok
    (fun _ h => Count.exact h) (Nat.le_refl _),fun _ => lower_exact hd hg⟩

theorem interval_certified (ad : a < d) (hg : d+2 ≤ n) (ok : certified true d (n-d)) :
    CanInterval false n a d k ↔ bound true d (n-d) ≤ k :=
  ⟨lower_interval ad hg,fun pay =>
    verified_upper List.nodup_range (by simp; omega) (by omega) (by omega) ok
      (fun _ h => ⟨h.2,by simp⟩) pay⟩

/-- The dense sufficient condition in version 1 of the manuscript. -/
theorem dense_plan (hg : 3 ≤ g) (e : q = d/(g-1)) (pos : 1 ≤ q)
    (pay : (g+b.toNat)/2 ≤ q + q*q/4) :
    q < d ∧ planCost b d g q ≤ targetD d g := by
  let s := d%(g-1)
  have rem : s ≤ g-2 := by
    have h : s < g-1 := Nat.mod_lt d (by omega)
    omega
  have eq : (g-1)*q+s = d := by rw [e]; exact Nat.div_add_mod _ _
  have eq' : (g-2)*q+q+s = d := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,show g-2+1 = g-1 by omega,eq]
  have h := Nat.mul_pos (show 0 < g-2 by omega) pos
  have less : q < d := by omega
  have late : lateCost d g q = targetD d g := by
    unfold lateCost targetD
    rw [B_value (q := q) (by omega : 0 < g-2) rem (by omega),
      B_value (by omega : 0 < g-1) (by omega : s ≤ g-1) eq.symm]
    have mul : (g-2)*tri q + tri q = (g-1)*tri q := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,show g-2+1 = g-1 by omega]
    omega
  have enough : q-1 ≤ (d-1-q)/(g-2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < g-2)).mpr
    have e' := Nat.mul_succ (g-2) (q-1)
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pos] at e'
    rw [Nat.mul_comm]; omega
  have diff := difference b hg less
  unfold threshold at diff
  unfold planCost
  exact ⟨less,by omega⟩

theorem fixed_clean (hd : 0 < d) (hg : d+3 ≤ n) (e : q = d/(n-d-1))
    (pos : 1 ≤ q) (pay : (n-d)/2 ≤ q + q*q/4) :
    Optimum false n d (targetD d (n-d)) := by
  obtain ⟨lim,cost⟩ := dense_plan (g := n-d) (b := false) (by omega) e pos
    (by simpa using pay)
  refine ⟨plan (g := n-d) List.nodup_range (by simp; omega) (by omega) lim
    (fun _ h => Count.exact h) cost,?_⟩
  intro k can
  have h := lower_exact hd (by omega) can
  rw [target_bound] at h; omega

theorem fixed_clean_interval (ad : a < d) (hg : d+3 ≤ n) (e : q = d/(n-d-1))
    (pos : 1 ≤ q) (pay : (n-d+1)/2 ≤ q + q*q/4) :
    CanInterval false n a d k ↔ targetD d (n-d) ≤ k := by
  constructor
  · intro can
    have h := lower_interval ad (by omega) can
    rw [target_bound] at h; omega
  · intro h
    obtain ⟨lim,cost⟩ := dense_plan (g := n-d) (b := true) (by omega) e pos pay
    exact plan List.nodup_range (by simp; omega) (by omega) lim
      (fun _ u => ⟨u.2,by simp⟩) (Nat.le_trans cost h)

/-- A sufficient threshold when the defect-to-clean ratio is bounded. -/
theorem early_threshold (hg : 3 ≤ g) (e : p = (d-1)/g) :
    threshold d g (atA d g) ≤ (p+1)*(p+1)+1 := by
  have h := layer_of_div (by omega : 0 < g) (d-1)
  rw [← e,Nat.mul_succ] at h
  have exp : (g-2)*p + 2*p = g*p := by rw [← Nat.add_mul,Nat.sub_add_cancel (show 2 ≤ g by omega)]
  have eq : atA d g = max (2*p) (d-1- (g-2)*(p+1)) := by
    unfold atA leftMin
    simp only [show 2+(g-2) = g by omega,← e]
  have small : atA d g ≤ 2*p+1 := by rw [eq,Nat.mul_succ]; omega
  have val : (d-1-atA d g)/(g-2) ≤ p+1 := by
    apply Nat.div_le_of_le_mul
    rw [eq]
    omega
  have mul := Nat.mul_le_mul small small
  have q : (2*p+1)*(2*p+1) = 4*(p*p)+4*p+1 := by
    rw [Nat.succ_mul,Nat.mul_succ, Nat.mul_assoc, Nat.mul_left_comm p 2 p]
    omega
  unfold threshold
  rw [Nat.succ_mul p (p+1),Nat.mul_succ p p]
  omega

end PairTesting
