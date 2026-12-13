import PairTesting.Cliques

/-!
If all the blocks are positive, the count forces one clean vertex
per block. Exactly one pair across two chosen blocks is negative.
Only the first |A||C|-1 pairs need to be tested. This also works
when both chosen blocks have size one and no query is needed.
-/
namespace PairTesting.Blocks
open Upper

variable {U I A C : Items} {x y k p d r : Nat} {L : Groups} {b : Bool} {S : Family}

/-- Scan a list of edges. If the all-positive outcome is impossible,
the last edge can be inferred. The budget r remains for either outcome. -/
theorem scan {E : List Edge} {skip : Bool}
    (leg : ∀ e ∈ E, legal U false e.1 e.2) (budget : E.length + r ≤ k + skip.toNat)
    (found : ∀ e ∈ E, Solves U false I (fun f => S f ∧ answer e.1 e.2 f = false) r)
    (rest : Solves U false I (fun f => S f ∧ hit E f) r)
    (sure : skip = true → ∀ f, S f → ¬hit E f) :
    Solves U false I S k := by
  induction E generalizing k S with
  | nil =>
    cases skip
    · exact rest.weaken (fun _ h => ⟨h,by simp [hit]⟩) (by simpa using budget)
    · exact terminal (fun f _ h _ => (sure rfl f h (by simp [hit])).elim)
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    rw [List.length_cons] at budget
    by_cases last : skip = true ∧ E = []
    · apply (found (x,y) (by simp)).weaken _ (by have := skip.toNat_le; omega)
      intro f h
      refine ⟨h,Bool.eq_false_iff.mpr ?_⟩
      intro a
      apply sure last.1 f h
      rw [last.2,hit_cons]
      exact ⟨a,by simp [hit]⟩
    have paid : r+1 ≤ k := by
      have := skip.toNat_le
      by_cases nil : E = []
      · have s : skip = false := Bool.eq_false_iff.mpr (fun e => last ⟨e,nil⟩)
        simp [s,nil] at budget; omega
      · have : 0 < E.length := List.length_pos_iff.mpr nil
        omega
    apply query (q := answer x y) (by omega) (leg _ (List.mem_cons_self ..)) (fun _ _ => rfl)
    intro a
    cases a
    · exact (found (x,y) (by simp)).weaken (fun _ h => h) (by omega)
    · apply ih (fun _ h => leg _ (List.mem_cons_of_mem _ h)) (by omega)
      · exact fun _ h => (found _ (List.mem_cons_of_mem _ h)).weaken
          (fun _ u => ⟨u.1.1,u.2⟩) (Nat.le_refl _)
      · exact rest.weaken (fun _ u => ⟨u.1.1,(hit_cons _ _ _ _).mpr ⟨u.1.2,u.2⟩⟩)
          (Nat.le_refl _)
      · exact fun e _ h a => sure e _ h.1 ((hit_cons _ _ _ _).mpr ⟨h.2,a⟩)

def product (A C : Items) : List Edge := A.flatMap fun x => C.map (fun y => (x,y))

@[simp] theorem in_product : (x,y) ∈ product A C ↔ x ∈ A ∧ y ∈ C := by
  simp [product]

@[simp] theorem product_length : (product A C).length = A.length * C.length := by
  induction A with
  | nil => simp [product]
  | cons x A ih =>
    unfold product at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem crossing (sub : (A::C::L).flatten ⊆ U) (nd : (A::C::L).flatten.Nodup)
    (full : Full (A::C::L))
    (known : ∀ f, S f → Count b (A::C::L).flatten d f ∧ Positive (A::C::L) f)
    (sz : L.flatten.length = p+L.length) (total : d+2 = A.length+C.length+p)
    (budget : A.length * C.length + p ≤ k+1) :
    Solves U false (A::C::L).flatten S k := by
  simp only [List.flatten_cons] at sub nd known ⊢
  simp only [full_cons] at full
  simp only [pos_cons] at known
  obtain ⟨da,dcL,crossA⟩ := split_nd nd
  obtain ⟨dc,dl,_⟩ := split_nd dcL
  have suc := (List.append_subset.mp sub).2
  have su := (List.append_subset.mp suc).2
  have sale : p ≤ k := by
    have hp := Nat.mul_pos full.1 full.2.1
    omega
  have counts : ∀ f, S f → A.countP f < A.length ∧ C.countP f < C.length ∧
      L.flatten.countP f = p := by
    intro f hf
    obtain ⟨⟨cap,_⟩,a,c,h⟩ := known _ hf
    simp only [List.countP_append] at cap
    have := a.minimum da
    have := c.minimum dc
    have := h.minimum dl
    omega
  have no : ∀ f, S f → ¬hit (product A C) f := by
    intro f hf h
    obtain ⟨x,hx,gx⟩ := clean_of_less (counts f hf).1
    obtain ⟨y,hy,gy⟩ := clean_of_less (counts f hf).2.1
    have := h (x,y) (in_product.mpr ⟨hx,hy⟩)
    simp [answer,gx,gy] at this
  apply scan (skip := true) (E := product A C) (r := p)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := in_product.mp h
    exact ⟨(List.append_subset.mp sub).1 hx,(List.append_subset.mp suc).1 hy,
      .inl (crossA x hx y (List.mem_append.mpr (.inl hy)))⟩
  · simpa using budget
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := in_product.mp h
    refine extendGoal (J := L.flatten) ?_ ?_
    · apply resolve (b := false) (p := p) (d := p) su dl full.2.2 _ _ sz
        (Nat.le_refl _) (Nat.le_refl _) (.inl rfl)
      · apply readable_clean su ((List.append_subset.mp sub).1 hx)
        · exact fun he => crossA x hx x (List.mem_append.mpr (.inr he)) rfl
        · exact fun _ h => (Bool.or_eq_false_iff.mp h.2).1
      · exact fun f h => ⟨Count.exact (counts f h.1).2.2,(known f h.1).2.2.2⟩
    · intro f g hf hg agree
      obtain ⟨fx,fy⟩ := Bool.or_eq_false_iff.mp hf.2
      obtain ⟨gx,gy⟩ := Bool.or_eq_false_iff.mp hg.2
      obtain ⟨_,a,c,_⟩ := known f hf.1
      obtain ⟨_,a',c',_⟩ := known g hg.1
      exact agree_append (a.fixed a' hx fx gx) (agree_append (c.fixed c' hy fy gy) agree)
  · exact terminal (fun _ _ h _ => (no _ h.1 h.2).elim)
  · exact fun _ => no

end PairTesting.Blocks
