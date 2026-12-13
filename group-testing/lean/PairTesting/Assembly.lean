import PairTesting.Cross

/-!
Building positive blocks by single-vertex additions. Before any addition
the price of a negative answer is at most F plus the sum of binomial
coefficients on the *old* extra vertices. Positive answers cost exactly
one for each internal edge. We keep track of the last addition separately.
-/
namespace PairTesting.Blocks
open Upper

variable {U A : Items} {x d k p r : Nat} {L M : Groups} {b : Bool} {S : Family}

/-- Number of pairs of distinct vertices among s vertices. -/
def tri : Nat → Nat
  | 0 => 0
  | s+1 => tri s + s

@[simp] theorem tri_zero : tri 0 = 0 := rfl
@[simp] theorem tri_succ (s : Nat) : tri (s+1) = tri s+s := rfl

def waste : Groups → Nat
  | [] => 0
  | A::L => tri (A.length-1) + waste L

@[simp] theorem waste_nil : waste [] = 0 := rfl
@[simp] theorem waste_cons : waste (A::L) = tri (A.length-1)+waste L := rfl

theorem waste_single : waste ([x]::L) = waste L := by simp

theorem waste_perm (pr : L.Perm M) : waste L = waste M := by
  induction pr with
  | nil => rfl
  | cons _ _ h => rw [waste_cons,waste_cons,h]
  | swap => simp only [waste_cons]; omega
  | trans _ _ l r => exact l.trans r

theorem Clique.add {f : Labels} (c : Clique A f) (h : hit (product [x] A) f) :
    Clique (x::A) f := by
  intro y hy z hz ne
  rcases List.mem_cons.mp hy with rfl|hy' <;> rcases List.mem_cons.mp hz with rfl|hz'
  · exact (ne rfl).elim
  · exact h (y,z) (in_product.mpr ⟨by simp,hz'⟩)
  · rw [answer,Bool.or_comm]
    exact h (z,y) (in_product.mpr ⟨by simp,hy'⟩)
  · exact c y hy' z hz' ne

/-- Add x to a positive, nonempty block A. When one probe is
negative, all other members of A are known defective. -/
theorem grow (sub : x::(A++L.flatten) ⊆ U) (nd : (x::(A++L.flatten)).Nodup)
    (full : Full (A::L))
    (known : ∀ f, S f → Count b (x::(A++L.flatten)) d f ∧ Positive (A::L) f)
    (sz : (A++L.flatten).length = p+L.length) (pd : p ≤ d)
    (budget : cost ((x::(A++L.flatten)).length + b.toNat) d + 1 ≤ k+p)
    (paid : A.length+r ≤ k)
    (go : Solves U false (x::(A++L.flatten))
      (fun f => S f ∧ Positive ((x::A)::L) f) r) :
    Solves U false (x::(A++L.flatten)) S k := by
  obtain ⟨nx,tail⟩ := List.nodup_cons.mp nd
  obtain ⟨da,dl,_⟩ := split_nd tail
  obtain ⟨ne,fl⟩ := full_cons.mp full
  have hi := fl.size
  have low : L.flatten ⊆ U := (List.append_subset.mp (tailSub sub)).2
  have off : x ∉ L.flatten := fun h => nx (List.mem_append.mpr (.inr h))
  have xu : x ∈ U := sub (by simp)
  rw [List.length_append] at sz
  simp only [cost,List.length_cons,List.length_append] at budget
  apply scan (skip := false) (E := product [x] A) (r := k-A.length)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := in_product.mp h
    simp only [List.mem_singleton] at hi
    subst i
    have h' : j ∈ A++L.flatten := List.mem_append.mpr (.inl hj)
    exact ⟨xu,tailSub sub h',.inl (fun (e : x = j) => nx (e ▸ h'))⟩
  · simp; omega
  · rintro ⟨i,j⟩ h
    obtain ⟨i_eq,hj⟩ := in_product.mp h
    simp only [List.mem_singleton] at i_eq
    subst i
    refine extendGoal (J := L.flatten) ?_ ?_
    · apply resolve (p := p-A.length) (d := d+1-A.length) (b := b) low dl fl
      · exact readable_clean low xu off (fun _ h => (Bool.or_eq_false_iff.mp h.2).1)
      · intro f hf
        obtain ⟨co,po⟩ := known f hf.1
        obtain ⟨c,o⟩ := pos_cons.mp po
        obtain ⟨gx,gj⟩ := Bool.or_eq_false_iff.mp hf.2
        have e := c.known da hj gj
        simp only [Count,List.countP_cons,gx,Bool.false_eq_true,if_false,
          List.countP_append] at co
        exact ⟨⟨by omega,fun u => by have := co.2 u; omega⟩,o⟩
      · omega
      · omega
      · omega
      · unfold cost; omega
    · intro f g hf hg h
      obtain ⟨fx,fj⟩ := Bool.or_eq_false_iff.mp hf.2
      obtain ⟨gx,gj⟩ := Bool.or_eq_false_iff.mp hg.2
      have cf := (pos_cons.mp (known f hf.1).2).1
      have cg := (pos_cons.mp (known g hg.1).2).1
      exact agree_cons (fx.trans gx.symm) (agree_append (cf.fixed cg hj fj gj) h)
  · apply go.weaken _ (by omega)
    intro f h
    obtain ⟨c,o⟩ := pos_cons.mp (known f h.1).2
    exact ⟨h.1,pos_cons.mpr ⟨c.add h.2,o⟩⟩
  · simp

/-- Build all blocks, allowing a continuation of depth r if all
internal probes were positive. The budget includes every probe. -/
def Prepares (U : Items) (S : Family) (L : Groups) (k r : Nat) :=
  Solves U false L.flatten (fun f => S f ∧ Positive L f) r → Solves U false L.flatten S k

theorem Prepares.perm (h : Prepares U S L k r) (pr : L.Perm M) :
    Prepares U S M k r := by
  intro go
  apply Solves.permute _ pr.flatten
  apply h
  apply (go.permute pr.symm.flatten).weaken _ (Nat.le_refl _)
  exact fun _ a => ⟨a.1,a.2.perm pr⟩

theorem join (sub : ((x::A)::L).flatten ⊆ U) (nd : ((x::A)::L).flatten.Nodup)
    (full : Full (A::L)) (known : ∀ f, S f → Count b ((x::A)::L).flatten d f)
    (sz : ((x::A)::L).flatten.length = p + ((x::A)::L).length) (pd : p ≤ d)
    (budget : cost (((x::A)::L).flatten.length + b.toNat) d + waste (A::L) ≤ k)
    (paid : p + waste ((x::A)::L) + r ≤ k)
    (previous : ∀ q, p-1 + waste (A::L) + q ≤ k → Prepares U S ([x]::A::L) k q) :
    Prepares U S ((x::A)::L) k r := by
  intro go
  have pos := (full_cons.mp full).1
  have hi := (full_cons.mp full).2.size
  have delta : waste ((x::A)::L) = waste (A::L) + (A.length-1) := by
    have eq : tri A.length = tri (A.length-1) + (A.length-1) :=
      by simpa [Nat.sub_add_cancel pos] using tri_succ (A.length-1)
    simp only [waste_cons,List.length_cons,Nat.succ_sub_one,eq]
    omega
  rw [delta] at paid
  have len : (A++L.flatten).length = p+L.length := by
    simp only [List.flatten_cons,List.length_append,List.length_cons] at sz
    rw [List.length_append]; omega
  let q := k - (p-1 + waste (A::L))
  have pr : p-1 + waste (A::L) + q ≤ k := by unfold q; omega
  apply previous q pr
  have sub' : x::(A++L.flatten) ⊆ U := sub
  have nd' : (x::(A++L.flatten)).Nodup := nd
  apply grow (b := b) (d := d) (r := r) sub' nd' full _ len pd
  · simp only [List.flatten_cons,List.length_cons,List.length_append] at budget ⊢
    unfold cost at budget ⊢
    unfold q
    rw [List.length_append] at len
    omega
  · unfold q; rw [List.length_append] at len; omega
  · exact go.weaken (fun _ h => ⟨h.1.1,h.2⟩) (Nat.le_refl _)
  · exact fun _ h => ⟨known _ h.1,(pos_cons.mp h.2).2⟩

theorem prepare (sub : L.flatten ⊆ U) (nd : L.flatten.Nodup)
    (full : Full L) (known : ∀ f, S f → Count b L.flatten d f)
    (sz : L.flatten.length = p + L.length) (pd : p ≤ d)
    (budget : cost (L.flatten.length+b.toNat) d + waste L ≤ k)
    (paid : p + waste L + r ≤ k) :
    Prepares U S L k r := by
  induction p generalizing L r with
  | zero =>
    intro go
    apply go.weaken _ (by omega)
    intro f h
    refine ⟨h,?_⟩
    intro A ha x hx y hy ne
    obtain ⟨M,pr⟩ : ∃ M, L.Perm (A::M) := ⟨_,List.perm_cons_erase ha⟩
    have le := (full_cons.mp (full.perm pr)).2.size
    have a := pr.length_eq
    have e := pr.flatten.length_eq
    rw [List.flatten_cons,List.length_append] at e
    rw [List.length_cons] at a
    have len : A.length ≤ 1 := by omega
    match A with
    | [] => simp at hx
    | [z] => simp at hx hy; exact (ne (hx.trans hy.symm)).elim
    | _::_::_ => simp at len
  | succ p ih =>
    obtain ⟨A,ha,long⟩ := big (L := L) (by omega)
    match A with
    | [] => simp at long
    | x::A =>
      obtain ⟨M,pr⟩ : ∃ M, L.Perm ((x::A)::M) := ⟨_,List.perm_cons_erase ha⟩
      have perm := pr.flatten
      have s : ((x::A)::M).flatten ⊆ U := fun _ h => sub (perm.mem_iff.mpr h)
      have n := perm.nodup nd
      have w : ∀ f, S f → Count b ((x::A)::M).flatten d f :=
        fun _ h => (known _ h).perm perm.symm
      have fl : Full (A::M) := full_cons.mpr
        ⟨by rw [List.length_cons] at long; omega,(full_cons.mp (full.perm pr)).2⟩
      rw [perm.length_eq,pr.length_eq] at sz
      rw [perm.length_eq,waste_perm pr] at budget
      rw [waste_perm pr] at paid
      have le : waste (A::M) ≤ waste ((x::A)::M) := by
        simp only [waste_cons,List.length_cons,Nat.succ_sub_one]
        cases A.length <;> simp [tri]
      have newbudget := Nat.le_trans (Nat.add_le_add_left le _) budget
      apply Prepares.perm _ pr.symm
      apply join s n fl w sz pd newbudget paid
      intro q pay
      apply ih (L := [x]::A::M) s n (full_cons.mpr ⟨by simp,fl⟩) w
      · simp only [List.flatten_cons,List.length_append,List.length_cons,
          List.length_nil] at sz ⊢; omega
      · omega
      · rw [waste_single]; exact newbudget
      · rw [waste_single]; exact pay

theorem last (sub : ((x::A)::L).flatten ⊆ U) (nd : ((x::A)::L).flatten.Nodup)
    (full : Full (A::L)) (known : ∀ f, S f → Count b ((x::A)::L).flatten d f)
    (sz : ((x::A)::L).flatten.length = d + ((x::A)::L).length)
    (budget : cost (((x::A)::L).flatten.length + b.toNat) d + waste (A::L) ≤ k)
    (paid : d + waste ((x::A)::L) + r ≤ k) :
    Prepares U S ((x::A)::L) k r := by
  apply join sub nd full known sz (Nat.le_refl _) budget paid
  intro q pay
  apply prepare (p := d-1) (L := [x]::A::L) sub nd (full_cons.mpr ⟨by simp,full⟩) known
  · have hi := full.size
    simp only [List.flatten_cons,List.length_append,List.length_cons,
      List.length_nil] at hi sz ⊢; omega
  · omega
  · rw [waste_single]; exact budget
  · rw [waste_single]; exact pay

end PairTesting.Blocks
