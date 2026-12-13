import PairTesting.Balance

/-!
The general block bound. A plan specifies the last vertex added and
the two blocks crossed at the end of the all-positive branch. The
integer parameter t allocates extra vertices to the crossed blocks.
-/
namespace PairTesting.Blocks
open Upper Graph

variable {U A C H : Items} {x n d g k p m r q s t : Nat}
  {L M : Groups} {S : Family} {b : Bool}

/-- H receives x last, and A,C are crossed. We allow these roles to
overlap, which is necessary with only two blocks. -/
theorem partition (sub : ((x::H)::M).flatten ⊆ U)
    (nd : ((x::H)::M).flatten.Nodup) (full : Full (H::M))
    (pr : ((x::H)::M).Perm (A::C::L))
    (known : ∀ f, S f → Count b ((x::H)::M).flatten d f)
    (sz : ((x::H)::M).flatten.length = d + ((x::H)::M).length)
    (early : cost (((x::H)::M).flatten.length+b.toNat) d + waste (H::M) ≤ k)
    (late : 2*d + waste ((x::H)::M) + (A.length-1)*(C.length-1) ≤ k) :
    Solves U false ((x::H)::M).flatten S k := by
  apply last (r := d + (A.length-1)*(C.length-1)) sub nd full known sz early (by omega)
  have perm := pr.flatten
  have all : Full ((x::H)::M) := full_cons.mpr ⟨by simp,(full_cons.mp full).2⟩
  have fl := all.perm pr
  obtain ⟨ha,h'⟩ := full_cons.mp fl
  obtain ⟨hc,hl⟩ := full_cons.mp h'
  have bound := hl.size
  rw [perm.length_eq,pr.length_eq] at sz
  simp only [List.flatten_cons,List.length_append,List.length_cons] at sz
  have plus : A.length*C.length =
      (A.length-1)*(C.length-1)+(A.length-1)+(C.length-1)+1 := by
    calc
      _ = (A.length-1+1)*(C.length-1+1) := by
        rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hc]
      _ = _ := by rw [Nat.succ_mul,Nat.mul_succ]; omega
  apply Solves.permute _ perm.symm
  apply crossing (b := b) (p := L.flatten.length-L.length) (d := d)
    (fun _ h => sub (perm.mem_iff.mpr h)) (perm.nodup nd) fl
  · exact fun _ h => ⟨(known _ h.1).perm perm.symm,h.2.perm pr⟩
  · omega
  · omega
  · omega

private theorem cut (h : r ≤ U.length) :
    ∃ A C : Items, U = A++C ∧ A.length = r ∧ C.length = U.length-r :=
  ⟨U.take r,U.drop r,(List.take_append_drop _ _).symm,
    by rw [List.length_take,Nat.min_eq_left h],List.length_drop⟩

/-- Partition the vertices. Each block has 1+q or 2+q members, with
exactly s blocks of the larger size. Only aggregate costs are needed. -/
theorem fill (hs : s ≤ r) (sz : U.length = r*q+s+r) :
    ∃ L : Groups, U = L.flatten ∧ Full L ∧ L.length = r ∧ waste L = r*tri q + q*s := by
  induction r generalizing s U with
  | zero =>
    have : U = [] := List.eq_nil_of_length_eq_zero (by simp at sz; omega)
    exact ⟨[],by simp [this,Full,show s = 0 by omega]⟩
  | succ r ih =>
    rw [Nat.succ_mul] at sz
    cases s with
    | zero =>
      obtain ⟨A,C,split,len,rest⟩ := cut (U := U) (r := q+1) (by omega)
      obtain ⟨L,h,f,l,w⟩ := ih (s := 0) (U := C) (by omega) (by omega)
      refine ⟨A::L,by rw [List.flatten_cons,← h,split],
        full_cons.mpr ⟨by omega,f⟩,by rw [List.length_cons,l],?_⟩
      rw [waste_cons,w,len,Nat.succ_sub_one,Nat.succ_mul]; omega
    | succ s =>
      obtain ⟨A,C,split,len,rest⟩ := cut (U := U) (r := q+2) (by omega)
      obtain ⟨L,h,f,l,w⟩ := ih (s := s) (U := C) (by omega) (by omega)
      refine ⟨A::L,by rw [List.flatten_cons,← h,split],
        full_cons.mpr ⟨by omega,f⟩,by rw [List.length_cons,l],?_⟩
      rw [waste_cons,w,len,Nat.succ_sub_one,tri_succ,Nat.succ_mul,Nat.mul_succ]; omega

/-- Mark one vertex of a largest block. Both the current and the
decremented vector have exactly the balanced cost. -/
theorem mark (hm : 0 < m) (hr : 0 < r) (sz : U.length = m+r) :
    ∃ (x : Nat) (H : Items) (L : Groups), U = ((x::H)::L).flatten ∧ Full (H::L) ∧
      (H::L).length = r ∧ waste (H::L) = B (m-1) r ∧ waste ((x::H)::L) = B m r := by
  obtain _|m := m
  · omega
  obtain _|r := r
  · omega
  let q := m/(r+1)
  let s := m%(r+1)
  have rem : s ≤ r := Nat.le_of_lt_succ (Nat.mod_lt m hr)
  have e : (r+1)*q + s = m := Nat.div_add_mod _ _
  have eq := e
  rw [Nat.succ_mul] at eq
  obtain ⟨J,C,split,len,rest⟩ := cut (U := U) (r := q+2) (by omega)
  obtain ⟨L,h,f,l,w⟩ := fill (q := q) (U := C) rem (by omega)
  match J with
  | [] => simp at len
  | x::H =>
    rw [List.length_cons] at len
    have hlen : H.length = q+1 := by omega
    refine ⟨x,H,L,by rw [List.flatten_cons,← h,split],full_cons.mpr ⟨by rw [hlen]; exact Nat.succ_pos _,f⟩,
      by rw [List.length_cons,l],?_,?_⟩
    · rw [Nat.succ_sub_one,B_value hr (by omega : s ≤ r+1) e.symm,waste_cons,hlen,w,
        Nat.succ_sub_one,Nat.succ_mul]; omega
    · rw [B_succ m hr,B_value hr (by omega : s ≤ r+1) e.symm,waste_cons,
        List.length_cons,Nat.succ_sub_one,hlen,tri_succ,w,Nat.succ_mul]
      change _ = _ + q
      omega

def earlyCost (b : Bool) (d g t : Nat) :=
  cost (d+g+b.toNat) d + B t 2 + B (d-1-t) (g-2)
def lateCost (d g t : Nat) := 2*d + tri t + B (d-t) (g-2)
def planCost (b : Bool) (d g t : Nat) := max (earlyCost b d g t) (lateCost d g t)

/-- For every permitted value of t there is an adaptive decision tree.
In particular a minimizing t may be used. -/
theorem plan (nd : U.Nodup) (sz : U.length = d+g) (hg : 3 ≤ g) (ht : t < d)
    (known : ∀ f, S f → Count b U d f) (pay : planCost b d g t ≤ k) :
    Solves U false U S k := by
  let u := t/2
  let v := (t+1)/2
  have halves : u+v=t := by unfold u v; omega
  have same : B t 2 = tri u + tri v := by
    rw [← halves]
    exact B_two (by unfold u v; omega) (by unfold u v; omega)
  have sum : tri t = tri u + tri v + u*v := by rw [← halves,tri_add]
  obtain ⟨A,V,sp1,la,lv⟩ := cut (U := U) (r := u+1) (by omega)
  obtain ⟨C,W,sp2,lc,lw⟩ := cut (U := V) (r := v+1) (by omega)
  obtain ⟨x,H,L,sp3,full,sz',a,c⟩ := mark (U := W) (m := d-t) (r := g-2)
    (by omega) (by omega) (by omega)
  have pr : ((x::H)::A::C::L).Perm (A::C::(x::H)::L) :=
    (List.Perm.swap A (x::H) _).trans ((List.Perm.swap C (x::H) L).cons A)
  have flatten : (A::C::(x::H)::L).flatten = U := by
    rw [List.flatten_cons,List.flatten_cons,← sp3,← sp2,← sp1]
  have perm : ((x::H)::A::C::L).flatten.Perm U := flatten ▸ pr.flatten
  have len := perm.length_eq.trans sz
  have le : ((x::H)::A::C::L).length = g := by
    rw [List.length_cons] at sz'
    simp only [List.length_cons]; omega
  have size : ((x::H)::A::C::L).flatten.length = d + ((x::H)::A::C::L).length := by
    rw [le,len]
  have fl : Full (H::A::C::L) := by
    simp only [full_cons] at full ⊢
    exact ⟨full.1,by omega,by omega,full.2⟩
  apply Solves.permute _ perm
  apply partition (d := d) (b := b) (fun _ h => perm.mem_iff.mp h) (perm.symm.nodup nd)
    fl pr (fun _ h => (known _ h).perm perm) size
  · unfold planCost earlyCost at pay
    rw [same,show d-1-t = d-t-1 by omega,← a,waste_cons] at pay
    rw [len,waste_cons,waste_cons,waste_cons,la,lc,Nat.succ_sub_one,Nat.succ_sub_one]
    omega
  · unfold planCost lateCost at pay
    rw [sum,← c,waste_cons] at pay
    rw [waste_cons,waste_cons,waste_cons,la,lc,Nat.succ_sub_one,Nat.succ_sub_one]
    omega

/-- The case of two guaranteed clean items, also for interval counts. -/
theorem two_blocks (nd : U.Nodup) (sz : U.length = d+2) (hd : 0 < d)
    (known : ∀ f, S f → Count b U d f) (pay : 2*d + tri d ≤ k) :
    Solves U false U S k := by
  obtain ⟨A,C,sp,la,lc⟩ := cut (U := U) (r := d+1) (by omega)
  have le : C.length = 1 := by omega
  match A with
  | [] => simp at la
  | x::H =>
    rw [List.length_cons] at la
    have len : H.length = d := by omega
    have eq : ((x::H)::C::[]).flatten = U := by simp [sp]
    have sz' : ((x::H)::C::[]).flatten.length = d+((x::H)::C::[]).length := by
      rw [eq,sz]; rfl
    apply Solves.permute _ (List.Perm.of_eq eq)
    apply partition (d := d) (b := b) (A := x::H) (C := C) (L := [])
      (M := [C]) (x := x) (H := H)
      (by rw [eq]; exact fun _ a => a) (by rw [eq]; exact nd)
      (by simp [full_cons,len,le,hd,Full]) (.refl _)
      (by rw [eq]; exact known) sz'
    · have mono : tri (d-1) ≤ tri d := by
        have inc := tri_succ (d-1)
        rw [Nat.sub_add_cancel hd] at inc
        omega
      have e := b.toNat_le
      simp [eq,sz,cost,len,le]
      omega
    · simpa [len,le] using pay

end PairTesting.Blocks
