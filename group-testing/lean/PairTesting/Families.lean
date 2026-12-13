import PairTesting.Model

/-!
Hard subfamilies. Outside the live list all labels are fixed by a background
assignment w. The live list is a matching of known positive pairs followed
by free items. No other constraints are imposed. All permutations below are
on lists of names and preserve the physical labels.
-/
namespace PairTesting.Lower

def fix (w : Labels) (x : Nat) (a : Bool) : Labels :=
  fun i => if i = x then a else w i

def off (I : Items) (w f : Labels) : Prop := ∀ i, i ∉ I → f i = w i

def family (E : Matching) (R : Items) (d : Nat) (w : Labels) : Family :=
  fun f => weight (items E R) d f ∧ hit E f ∧ off (items E R) w f

variable {w f : Labels} {x y : Nat} {I R : Items} {a b : Bool}

theorem read_fixed (h : off I (fix w x a) f) (hx : x ∉ I) : f x = a := by
  simp [h x hx, fix]

theorem undo (h : off I (fix w x a) f) : off (x::I) w f := by
  intro i hi
  simp only [List.mem_cons, not_or] at hi
  simp [h i hi.2, fix, hi.1]

theorem undo_two (h : off I (fix (fix w x a) y b) f)
    (nd : (x::y::I).Nodup) :
    f x = a ∧ f y = b ∧ off (x::y::I) w f := by
  obtain ⟨nx, ny⟩ := List.nodup_cons.mp nd
  exact ⟨read_fixed (undo h) nx, read_fixed h (List.nodup_cons.mp ny).1, undo (undo h)⟩

theorem off.perm {J : Items} (h : off I w f) (p : I.Perm J) : off J w f :=
  fun i hi => h i (fun h => hi (p.mem_iff.mp h))

/-- The hard family is nonempty for all admissible parameters, independently
of the labels outside it. -/
theorem feasible (E : Matching) (R : Items) (d : Nat) (w : Labels)
    (nd : (items E R).Nodup) (pd : E.length ≤ d) (dn : d ≤ (items E R).length) :
    ∃ f, family E R d w f := by
  induction E generalizing R d w with
  | nil =>
    simp only [items_nil] at nd dn
    induction R generalizing d w with
    | nil =>
      have hd : d = 0 := by simpa using dn
      exact ⟨w, by simp [family, weight, hit, hd, off]⟩
    | cons x R ih =>
      obtain ⟨nx, dr⟩ := List.nodup_cons.mp nd
      simp only [List.length_cons] at dn
      obtain ⟨f, hw, _, ho⟩ := ih (d-1) (fix w x (decide (0 < d))) dr
        (Nat.zero_le _) (by omega)
      refine ⟨f, ?_, by simp [hit], undo ho⟩
      simp only [weight, items_nil] at hw ⊢
      rw [List.countP_cons, hw, read_fixed ho nx]
      simp only [decide_eq_true_eq]; split <;> omega
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨nx, dy⟩ := List.nodup_cons.mp nd
    have perm := items_pull E y R
    have sz := perm.length_eq
    simp only [List.length_cons] at pd
    simp only [items_cons, List.length_cons] at dn sz
    obtain ⟨f, hw, hh, ho⟩ := ih (y::R) (d-1) (fix w x true)
      (perm.nodup_iff.mpr dy) (by omega) (by omega)
    have ho' := ho.perm perm
    have hx := read_fixed ho' nx
    refine ⟨f, ?_, (hit_cons _ _ _ _).mpr ⟨by simp [answer,hx],hh⟩, undo ho'⟩
    unfold weight at *
    rw [items_cons, List.countP_cons_of_pos hx, ← perm.countP_eq f, hw]
    omega

/-- Either orientation of the first pair extends to an admissible input. -/
theorem orientation {E : Matching} {d : Nat} (w : Labels)
    (nd : (x::y::items E R).Nodup) (pd : E.length < d)
    (dn : d < (x::y::items E R).length) (a : Bool) :
    ∃ f, family E R (d-1) (fix (fix w x a) y (!a)) f ∧
      weight (x::y::items E R) d f ∧ f x = a ∧
      answer x y f = true ∧ off (x::y::items E R) w f := by
  have dr := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  simp only [List.length_cons] at dn
  obtain ⟨f, hf⟩ := feasible E R (d-1) (fix (fix w x a) y (!a)) dr (by omega) (by omega)
  obtain ⟨hx,hy,ho⟩ := undo_two hf.2.2 nd
  refine ⟨f, hf, ?_, hx, by cases a <;> simp [answer,hx,hy], ho⟩
  have hw := hf.1
  unfold weight at hw ⊢
  cases a <;> simp [List.countP_cons,hx,hy,hw] <;> omega

/-- No leaf can identify one of the adversary's nonterminal families. -/
theorem ambiguous (E : Matching) (R : Items) (d : Nat) (w : Labels)
    (nd : (items E R).Nodup) (pd : E.length ≤ d)
    (hd : 0 < d) (dn : d < (items E R).length) :
    ∃ f g, family E R d w f ∧ family E R d w g ∧ ¬Agree (items E R) f g := by
  cases E with
  | nil =>
    simp only [items_nil] at nd dn
    match R with
    | [] => simp at dn
    | [_] => simp at dn; omega
    | x::y::R =>
      obtain ⟨f, _, fw, fx, _, fo⟩ :=
        orientation (E := []) (R := R) w nd hd dn false
      obtain ⟨g, _, gw, gx, _, go⟩ :=
        orientation (E := []) (R := R) w nd hd dn true
      refine ⟨f,g,⟨fw,by simp [hit],fo⟩,⟨gw,by simp [hit],go⟩,?_⟩
      intro h
      exact Bool.false_ne_true (fx.symm.trans ((h x (by simp)).trans gx))
  | cons e E =>
    obtain ⟨x,y⟩ := e
    obtain ⟨f, hf, fw, fx, fc, fo⟩ :=
      orientation (x := x) (y := y) (E := E) (R := R) w nd pd dn false
    obtain ⟨g, hg, gw, gx, gc, go⟩ :=
      orientation (x := x) (y := y) (E := E) (R := R) w nd pd dn true
    refine ⟨f,g,⟨fw,(hit_cons _ _ _ _).mpr ⟨fc,hf.2.1⟩,fo⟩,
      ⟨gw,(hit_cons _ _ _ _).mpr ⟨gc,hg.2.1⟩,go⟩,?_⟩
    intro h
    exact Bool.false_ne_true (fx.symm.trans ((h x (by simp)).trans gx))

/-- To force a matched item x defective, delete its edge and release
the other endpoint. The remaining matching is completely unrestricted. -/
theorem release (E : Matching) (R : Items) (x : Nat)
    (hx : x ∈ items E R) (hx' : x ∉ R) :
    ∃ (L : Matching) (T : Items),
      E.length = L.length + 1 ∧ (items E R).Perm (x::items L T) ∧
      ∀ f, f x = true → hit L f → hit E f := by
  induction E with
  | nil => exact (hx' hx).elim
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    simp only [items_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · refine ⟨E,b::R,rfl,(items_pull E b R).symm.cons _,?_⟩
      intro f hf he
      simp [answer,hf,he]
    · refine ⟨E,a::R,rfl, (List.Perm.swap _ _ _).trans ((items_pull E a R).symm.cons _),?_⟩
      intro f hf he
      simp [answer,hf,he]
    · obtain ⟨L,T,len,perm,go⟩ := ih hx
      refine ⟨(a,b)::L,T, by simp [len], ?_, ?_⟩
      · exact ((perm.cons b).cons a).trans
          (((List.Perm.swap x b _).cons a).trans (List.Perm.swap x a _))
      · intro f hf he
        simp only [hit_cons] at he ⊢
        exact ⟨he.1, go f hf he.2⟩

theorem pull_free {E : Matching} (hx : x ∈ R) :
    (items E R).Perm (x :: items E (R.erase x)) :=
  (items_perm E (List.perm_cons_erase hx)).trans (items_pull E x _)

theorem pull_two {E : Matching} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    ∃ T, (items E R).Perm (x::y::items E T) := by
  have hy' := (List.perm_cons_erase hx).mem_iff.mp hy
  have hyt := (List.mem_cons.mp hy').resolve_left (Ne.symm hxy)
  exact ⟨(R.erase x).erase y, (pull_free hx).trans ((pull_free hyt).cons x)⟩

end PairTesting.Lower
