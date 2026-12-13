import PairTesting.Upper

/-!
A positive block has at most one clean item. Given a clean helper,
a nonempty block of size s yields s-1 defective items in at most s-1
readings. If the first item is clean, the entire tail is defective.
A sequence of such blocks generalizes the matching in Upper.resolve.
-/
namespace PairTesting

variable {U A C I J : Items} {S T : Family} {b : Bool} {x y d k p l : Nat}

theorem Solves.weaken (sol : Solves U b I S k) (sub : ∀ f, T f → S f) (le : k ≤ l) :
    Solves U b I T l := by
  obtain ⟨t,h,g,id⟩ := sol
  exact ⟨t,h,Nat.le_trans g le,fun f f' hf hf' => id f f' (sub _ hf) (sub _ hf')⟩

theorem Solves.permute (sol : Solves U b I S k) (pr : I.Perm J) : Solves U b J S k :=
  Upper.extendGoal sol (fun _ _ _ _ h => Upper.agree_perm pr h)

namespace Blocks
open Upper

abbrev Groups := List Items
def Full (L : Groups) : Prop := ∀ A ∈ L, 0 < A.length
def Clique (A : Items) (f : Labels) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → answer x y f = true
def Positive (L : Groups) (f : Labels) := ∀ A ∈ L, Clique A f

variable {L M : Groups} {f g : Labels}

@[simp] theorem full_cons :
    Full (A::L) ↔ 0 < A.length ∧ Full L := by simp [Full]
@[simp] theorem pos_cons :
    Positive (A::L) f ↔ Clique A f ∧ Positive L f := by simp [Positive]

theorem Full.perm (h : Full L) (pr : L.Perm M) : Full M :=
  fun _ a => h _ (pr.mem_iff.mpr a)
theorem Positive.perm (h : Positive L f) (pr : L.Perm M) : Positive M f :=
  fun _ a => h _ (pr.mem_iff.mpr a)
theorem Clique.tail (c : Clique (x::A) f) : Clique A f :=
  fun _ a _ b => c _ (List.mem_cons_of_mem _ a) _ (List.mem_cons_of_mem _ b)

theorem Clique.at (c : Clique A f) (hx : x ∈ A) (good : f x = false)
    (hy : y ∈ A) (ne : y ≠ x) : f y = true :=
  other (c x hx y hy ne.symm) good

theorem Clique.fixed (c : Clique A f) (c' : Clique A g) (hx : x ∈ A)
    (good : f x = false) (good' : g x = false) : Agree A f g := by
  intro y hy
  by_cases e : y = x
  · rw [e,good,good']
  · rw [c.at hx good hy e,c'.at hx good' hy e]

theorem Clique.known (c : Clique A f) (nd : A.Nodup) (hx : x ∈ A) (good : f x = false) :
    A.countP f + 1 = A.length := by
  have pr := List.perm_cons_erase hx
  have all : (A.erase x).countP f = (A.erase x).length :=
    List.countP_eq_length.mpr (fun y hy => c.at hx good (nd.mem_erase_iff.mp hy).2
      (nd.mem_erase_iff.mp hy).1)
  rw [pr.countP_eq,pr.length_eq]
  simp [List.countP_cons,good,all]

theorem clean_of_less (h : A.countP f < A.length) : ∃ x ∈ A, f x = false := by
  apply Classical.byContradiction
  intro neg
  have all : A.countP f = A.length := List.countP_eq_length.mpr (by
    intro x hx
    cases eq : f x
    · exact (neg ⟨x,hx,eq⟩).elim
    · rfl)
  omega

theorem Clique.minimum (c : Clique A f) (nd : A.Nodup) :
    A.length ≤ A.countP f + 1 := by
  by_cases h : A.countP f < A.length
  · obtain ⟨x,hx,hg⟩ := clean_of_less h
    exact Nat.le_of_eq (c.known nd hx hg).symm
  omega

theorem split_nd (h : (A++C).Nodup) :
    A.Nodup ∧ C.Nodup ∧ (∀ x ∈ A, ∀ y ∈ C, x ≠ y) :=
  List.pairwise_append.mp h

theorem agree_append (a : Agree A f g) (c : Agree C f g) : Agree (A++C) f g :=
  fun i hi => (List.mem_append.mp hi).elim (a i) (c i)

theorem Positive.minimum (h : Positive L f) (nd : L.flatten.Nodup) :
    L.flatten.length ≤ L.flatten.countP f + L.length := by
  induction L with
  | nil => simp
  | cons A L ih =>
    obtain ⟨c,o⟩ := pos_cons.mp h
    obtain ⟨da,dl,_⟩ := split_nd nd
    have := c.minimum da
    have := ih o dl
    rw [List.flatten_cons,List.length_append,List.countP_append,List.length_cons]; omega

theorem Full.size (h : Full L) : L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons A L ih =>
    obtain ⟨pos,r⟩ := full_cons.mp h
    have := ih r
    rw [List.flatten_cons,List.length_append,List.length_cons]; omega

theorem big (sz : L.length < L.flatten.length) : ∃ A ∈ L, 2 ≤ A.length := by
  induction L with
  | nil => simp at sz
  | cons A L ih =>
    by_cases h : 2 ≤ A.length
    · exact ⟨A,by simp,h⟩
    rw [List.flatten_cons,List.length_append,List.length_cons] at sz
    obtain ⟨C,mc,sc⟩ := ih (by omega)
    exact ⟨C,List.mem_cons_of_mem _ mc,sc⟩

/-- p is the number of defects accounted for by the positive blocks. -/
theorem resolve (sub : L.flatten ⊆ U) (nd : L.flatten.Nodup) (full : Full L)
    (can : Readable U false L.flatten S)
    (known : ∀ f, S f → Count b L.flatten d f ∧ Positive L f)
    (sz : L.flatten.length = p+L.length) (pd : p ≤ d) (pk : p ≤ k)
    (budget : p = d ∨ cost (L.flatten.length + b.toNat) d ≤ k+p) :
    Solves U false L.flatten S k := by
  induction k using Nat.strongRecOn generalizing p S L d with
  | ind k ih =>
    by_cases z : p = 0
    · by_cases eq : d = 0
      · subst d
        exact agree_known (d := 0) (fun _ h => (known _ h).1.zero) (.inl rfl)
      apply finish sub nd can (fun _ h => (known _ h).1)
      omega
    obtain ⟨A,ha,long⟩ := big (L := L) (by omega)
    match A with
    | [] | [_] => simp at long
    | x::y::C =>
      let R := y::C
      obtain ⟨M,pr⟩ : ∃ M, L.Perm ((x::R)::M) := ⟨_,List.perm_cons_erase ha⟩
      have perm : L.flatten.Perm (x::(R++M.flatten)) := pr.flatten
      have fl := (full_cons.mp (full.perm pr)).2
      have nd' := perm.nodup nd
      have dy := (List.nodup_cons.mp nd').2
      have nr := (split_nd dy).2.1
      have ne : 0 < R.length := Nat.succ_pos _
      have hi := fl.size
      have len := perm.length_eq
      have sum := pr.length_eq
      simp only [List.length_cons,List.length_append] at len sum
      have all : ∀ f, S f → Count b (x::(R++M.flatten)) d f ∧
          Clique (x::R) f ∧ Positive M f :=
        fun f h => ⟨(known f h).1.perm perm.symm,pos_cons.mp ((known f h).2.perm pr)⟩
      have su : x::(R++M.flatten) ⊆ U := fun _ h => sub (perm.mem_iff.mpr h)
      have rd := can.restrict (J := x::(R++M.flatten)) (T := S)
        (fun _ h => perm.mem_iff.mpr h) (fun _ h => h)
      apply Solves.permute _ perm.symm
      apply askOne (x := x) (by omega) rd (by simp)
      intro a
      cases a
      · have da := (split_nd nd' (A := x::R) (C := M.flatten)).1
        refine extendGoal (J := M.flatten) ?_ ?_
        · apply ih (k-1) (by omega) (p := p-R.length) (d := d-R.length)
            (fun _ h => su (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)))) nr fl
          · exact rd.restrict (fun _ h => by simp [h]) (fun _ h => h.1)
          · intro f h
            obtain ⟨co,c,pm⟩ := all f h.1
            have w := c.known da (by simp) h.2
            simp only [List.countP_cons,List.countP_append,Count,List.length_cons] at co w
            exact ⟨⟨by omega, fun e => by have := co.2 e; omega⟩,pm⟩
          · omega
          · omega
          · omega
          · unfold cost at budget ⊢; omega
        · intro f g hf hg agr
          exact agree_append ((all f hf.1).2.1.fixed (all g hg.1).2.1 (by simp) hf.2 hg.2) agr
      · refine extendGoal (J := (R::M).flatten) ?_
          (fun _ _ hf hg agr => agree_cons (hf.2.trans hg.2.symm) agr)
        apply ih (k-1) (by omega) (L := R::M) (p := p-1) (d := d-1) (tailSub su) dy
          (full_cons.mpr ⟨ne,fl⟩)
        · exact rd.restrict (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h.1)
        · intro f h
          obtain ⟨co,c,pm⟩ := all f h.1
          exact ⟨drop_one co h.2,pos_cons.mpr ⟨c.tail,pm⟩⟩
        · rw [List.flatten_cons,List.length_append,List.length_cons (as := M)]; omega
        · omega
        · omega
        · rw [List.flatten_cons,List.length_append]
          unfold cost at budget ⊢; omega

end Blocks
end PairTesting
