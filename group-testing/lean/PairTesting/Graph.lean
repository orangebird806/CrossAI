import PairTesting.Model

/-!
Positive answers form a graph. Its independent sets are the possible clean
sets. We store edges with repetitions. The edge lower bounds count graph
edges with multiplicity, so repeated tests require no special convention.

The function B is the sum of max(m - i*r, 0) over i = 1,...,m. Removing
maximal independent sets proves the complement form of Turán's theorem.
-/
namespace PairTesting.Graph

variable {I J U A R Z : Items} {x y z g r : Nat}

theorem card (nd : I.Nodup) (sub : I ⊆ U) : I.length ≤ U.length := by
  induction I generalizing U with
  | nil => exact Nat.zero_le _
  | cons i I ih =>
    obtain ⟨ni,d⟩ := List.nodup_cons.mp nd
    obtain ⟨h,s⟩ := List.cons_subset.mp sub
    have sub' : I ⊆ U.erase i := by
      intro j hj
      exact (List.mem_erase_of_ne (fun (e : j = i) => ni (e ▸ hj))).mpr (s hj)
    have bound := ih d sub'
    rw [List.length_erase_of_mem h] at bound
    have := List.length_pos_of_mem h
    simp only [List.length_cons]; omega

theorem cover (nd : I.Nodup) (s : I ⊆ U) (h : U.length ≤ I.length) : U ⊆ I := by
  intro x hx
  apply Classical.byContradiction
  intro neg
  have c := card (List.nodup_cons.mpr ⟨neg,nd⟩) (List.cons_subset.mpr ⟨hx,s⟩)
  simp only [List.length_cons] at c
  omega

def diff (U I : Items) := U.filter fun x => decide (x ∉ I)
@[simp] theorem in_diff : x ∈ diff U I ↔ x ∈ U ∧ x ∉ I := by simp [diff]
theorem diff_subset : diff U I ⊆ U := fun _ h => (in_diff.mp h).1
theorem diff_nd (nd : U.Nodup) : (diff U I).Nodup :=
  nd.sublist List.filter_sublist

theorem diff_card (nd : U.Nodup) (di : I.Nodup) (s : I ⊆ U) :
    (diff U I).length + I.length = U.length := by
  let yes := U.filter fun x => !decide (x ∉ I)
  have perm : (diff U I ++ yes).Perm U := List.filter_append_perm _ _
  have a : yes ⊆ I := by
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  have b : I ⊆ yes := by
    intro x hx
    exact List.mem_filter.mpr ⟨s hx,by simp [hx]⟩
  have d : yes.Nodup := nd.sublist List.filter_sublist
  have h := perm.length_eq
  rw [List.length_append] at h
  have := card d a
  have := card di b
  omega

theorem split_one (di : I.Nodup) (dj : J.Nodup) (s : J ⊆ I)
    (h : I.length = J.length+1) :
    ∃ z ∈ diff I J, ∀ v ∈ diff I J, v = z := by
  have h' := diff_card di dj s
  have len : (diff I J).length = 1 := by omega
  generalize diff I J = D at len ⊢
  match D with
  | [] => simp at len
  | [z] => exact ⟨z,by simp,by simp⟩
  | _::_::_ => simp at len

theorem two (nd : I.Nodup) (h : 2 ≤ I.length) : ∃ x ∈ I, ∃ y ∈ I, x ≠ y := by
  match I with
  | [] | [_] => simp at h
  | x::y::I =>
    have nx := (List.nodup_cons.mp nd).1
    exact ⟨x,by simp,y,by simp,fun e => nx (by simp [e])⟩

abbrev Edges := List Edge
def Simple (E : Edges) := ∀ e ∈ E, e.1 ≠ e.2
def Indep (E : Edges) (A : Items) := ∀ e ∈ E, e.1 ∈ A → e.2 ∈ A → False

structure Candidate (U : Items) (E : Edges) (g : Nat) (A : Items) : Prop where
  nd : A.Nodup
  sub : A ⊆ U
  size : A.length = g
  ind : Indep E A

variable {E : Edges}

theorem Indep.mono (h : Indep E I) (s : J ⊆ I) : Indep E J :=
  fun _ he h₁ h₂ => h _ he (s h₁) (s h₂)

theorem Indep.add (h : Indep E I) (a : x ∈ I → y ∈ I → False) :
    Indep ((x,y)::E) I := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact a
  · exact h _ he

theorem Candidate.dropEdge (h : Candidate U ((x,y)::E) g I) :
    Candidate U E g I :=
  ⟨h.nd,h.sub,h.size,fun e he => h.ind e (List.mem_cons_of_mem _ he)⟩

/-- Peeling cost. Enough layers for the largest possible number of vertices. -/
def layers : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | j+1, m, r => (m-r) + layers j (m-r) r

def B (m r : Nat) := layers m m r

def inside (I : Items) (e : Edge) : Bool := decide (e.1 ∈ I ∧ e.2 ∈ I)
def cross (I J : Items) (e : Edge) : Bool :=
  decide ((e.1 ∈ I ∧ e.2 ∈ J) ∨ (e.2 ∈ I ∧ e.1 ∈ J))

def link (z : Nat) (I : Items) := cross [z] I

@[simp] theorem inside_iff {e : Edge} : inside I e = true ↔ e.1 ∈ I ∧ e.2 ∈ I :=
  decide_eq_true_iff
@[simp] theorem cross_iff {e : Edge} :
    cross I J e = true ↔ (e.1 ∈ I ∧ e.2 ∈ J) ∨ (e.2 ∈ I ∧ e.1 ∈ J) :=
  decide_eq_true_iff
@[simp] theorem link_iff {e : Edge} :
    link z I e = true ↔ (e.1 = z ∧ e.2 ∈ I) ∨ (e.2 = z ∧ e.1 ∈ I) := by
  simp [link]

private theorem sumCount {p q f : Edge → Bool}
    (hp : ∀ e, p e = true → f e = true) (hq : ∀ e, q e = true → f e = true)
    (dis : ∀ e, p e = true → q e = true → False) :
    E.countP p + E.countP q ≤ E.countP f := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.countP_cons]
    by_cases a : p e = true
    · rw [if_pos a,if_neg (dis e a),if_pos (hp e a)]; omega
    by_cases b : q e = true
    · rw [if_neg a,if_pos b,if_pos (hq e b)]; omega
    rw [if_neg a,if_neg b]; omega

private theorem cross_count (nd : Z.Nodup) (out : ∀ z ∈ Z, z ∉ I)
    (deg : ∀ z ∈ Z, r ≤ E.countP (link z I)) :
    r*Z.length ≤ E.countP (cross Z I) := by
  induction Z with
  | nil => simp
  | cons z Z ih =>
    obtain ⟨nz,d⟩ := List.nodup_cons.mp nd
    have nzi := out z (by simp)
    have lo := ih d (fun x hx => out x (by simp [hx])) (fun x hx => deg x (by simp [hx]))
    rw [List.length_cons,Nat.mul_succ]
    apply Nat.le_trans (Nat.add_le_add lo (deg z (by simp)))
    apply sumCount
    · intro e he
      rcases cross_iff.mp he with a|a
      · exact cross_iff.mpr (.inl ⟨List.mem_cons_of_mem _ a.1,a.2⟩)
      · exact cross_iff.mpr (.inr ⟨List.mem_cons_of_mem _ a.1,a.2⟩)
    · intro e he
      rcases link_iff.mp he with a|a
      · exact cross_iff.mpr (.inl ⟨List.mem_cons.mpr (.inl a.1),a.2⟩)
      · exact cross_iff.mpr (.inr ⟨List.mem_cons.mpr (.inl a.1),a.2⟩)
    · intro e he hz
      rcases link_iff.mp hz with a|a <;> rcases cross_iff.mp he with b|b
      · exact nz (a.1 ▸ b.1)
      · exact nzi (a.1 ▸ b.2)
      · exact nzi (a.1 ▸ b.2)
      · exact nz (a.1 ▸ b.1)

theorem peel (nd : U.Nodup) (s : I ⊆ U)
    (deg : ∀ z ∈ diff U I, r ≤ E.countP (link z I)) :
    E.countP (inside (diff U I)) + r*(diff U I).length ≤ E.countP (inside U) := by
  have h := cross_count (diff_nd nd) (fun _ h => (in_diff.mp h).2) deg
  apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) h)
  apply sumCount
  · intro e he
    obtain ⟨a,b⟩ := inside_iff.mp he
    exact inside_iff.mpr ⟨diff_subset a,diff_subset b⟩
  · intro e he
    rcases cross_iff.mp he with ⟨a,b⟩|⟨a,b⟩
    · exact inside_iff.mpr ⟨diff_subset a,s b⟩
    · exact inside_iff.mpr ⟨s b,diff_subset a⟩
  · intro e he hx
    obtain ⟨a,b⟩ := inside_iff.mp he
    rcases cross_iff.mp hx with p|p
    · exact (in_diff.mp b).2 p.2
    · exact (in_diff.mp a).2 p.2

theorem neighbor (simple : Simple E) (ind : Indep E I) (bad : ¬Indep E (z::I)) :
    ∃ e ∈ E, link z I e = true := by
  apply Classical.byContradiction
  intro h
  apply bad
  intro e he a b
  rcases List.mem_cons.mp a with a|a <;> rcases List.mem_cons.mp b with b|b
  · exact simple e he (a.trans b.symm)
  · exact h ⟨e,he,link_iff.mpr (.inl ⟨a,b⟩)⟩
  · exact h ⟨e,he,link_iff.mpr (.inr ⟨b,a⟩)⟩
  · exact ind e he a b

theorem maximal (U : Items) (E : Edges) :
    ∃ I : Items, I.Nodup ∧ I ⊆ U ∧ Indep E I ∧
      ∀ z ∈ diff U I, ¬Indep E (z::I) := by
  suffices ∀ k, ∀ A : Items, A.Nodup → A ⊆ U → Indep E A → U.length ≤ k+A.length →
      ∃ I : Items, I.Nodup ∧ I ⊆ U ∧ Indep E I ∧ ∀ z ∈ diff U I, ¬Indep E (z::I) from
    this U.length [] (by simp) (by simp) (by simp [Indep]) (by simp)
  intro k
  induction k with
  | zero =>
    intro A d s h le
    refine ⟨A,d,s,h,?_⟩
    intro z hz
    have ha := in_diff.mp hz
    exact (ha.2 (cover d s (by simpa using le) ha.1)).elim
  | succ k ih =>
    intro A d s h le
    by_cases e : ∃ z ∈ diff U A, Indep E (z::A)
    · obtain ⟨z,hz,h'⟩ := e
      obtain ⟨zu,na⟩ := in_diff.mp hz
      exact ih (z::A) (List.nodup_cons.mpr ⟨na,d⟩) (List.cons_subset.mpr ⟨zu,s⟩)
        h' (by rw [List.length_cons]; omega)
    exact ⟨A,d,s,h,fun z hz he => e ⟨z,hz,he⟩⟩

theorem turan_aux (simple : Simple E) (k m : Nat) (nd : U.Nodup)
    (lower : m ≤ U.length)
    (cap : ∀ I : Items, I.Nodup → I ⊆ U → Indep E I → I.length ≤ r) :
    layers k m r ≤ E.countP (inside U) := by
  induction k generalizing U m with
  | zero => simp [layers]
  | succ k ih =>
    obtain ⟨I,d,s,h,hi⟩ := maximal U E
    have ir := cap I d s h
    have sz := diff_card nd d s
    have st := peel (r := 1) nd s (E := E)
      (fun z hz => List.countP_pos_iff.mpr (neighbor simple h (hi z hz)))
    have rem := ih (m-r) (diff_nd (I := I) nd) (by omega)
      (fun J dj js hj => cap J dj (fun _ h => diff_subset (js h)) hj)
    rw [layers]; rw [Nat.one_mul] at st
    omega

theorem turan (simple : Simple E) (nd : U.Nodup)
    (cap : ∀ I : Items, I.Nodup → I ⊆ U → Indep E I → I.length ≤ r) :
    B U.length r ≤ E.countP (inside U) :=
  turan_aux simple _ _ nd (Nat.le_refl _) cap

/-- Two distinct edges with a property count at least twice. -/
private theorem twice {p : Edge → Bool} {e f : Edge} (he : e ∈ E) (hf : f ∈ E)
    (ep : p e = true) (fp : p f = true) (ne : e ≠ f) : 2 ≤ E.countP p := by
  have h₁ : 0 < E.countP (fun a => decide (a = e)) :=
    List.countP_pos_iff.mpr ⟨e,he,by simp⟩
  have h₂ : 0 < E.countP (fun a => decide (a = f)) :=
    List.countP_pos_iff.mpr ⟨f,hf,by simp⟩
  have sum := sumCount (E := E) (p := fun a => decide (a=e)) (q := fun a => decide (a=f))
    (f := p) (by intro a h; rwa [of_decide_eq_true h])
    (by intro a h; rwa [of_decide_eq_true h])
    (by intro a h k; exact ne ((of_decide_eq_true h).symm.trans (of_decide_eq_true k)))
  omega

/-- If the only independent set of size g is I, each outside vertex
must have two distinct incident edges into I. -/
theorem two_links (simple : Simple E) (ok : Candidate U E g I)
    (hg : 0 < g) (only : ∀ J, Candidate U E g J → J ⊆ I)
    (hz : z ∈ diff U I) : 2 ≤ E.countP (link z I) := by
  obtain ⟨zu,nz⟩ := in_diff.mp hz
  have fail : ∀ x ∈ I, ¬Indep E (z::I.erase x) := by
    intro x hx h
    have c : Candidate U E g (z::I.erase x) := by
      refine ⟨List.nodup_cons.mpr ⟨fun b => nz (List.mem_of_mem_erase b),ok.nd.erase _⟩,
        List.cons_subset.mpr ⟨zu,fun _ b => ok.sub (List.mem_of_mem_erase b)⟩,?_,h⟩
      rw [List.length_cons,List.length_erase_of_mem hx,ok.size]; omega
    exact nz (only _ c (by simp))
  have ex : ∃ x ∈ I, True := by
    match I with
    | [] => have := ok.size; simp at this; omega
    | i::I => exact ⟨i,by simp,trivial⟩
  obtain ⟨x,hx,_⟩ := ex
  obtain ⟨e,he,le⟩ := neighbor simple (ok.ind.mono List.erase_subset) (fail x hx)
  have lift : ∀ (i : Nat) (a : Edge), link z (I.erase i) a = true → link z I a = true := by
    intro i a h
    apply link_iff.mpr
    rcases link_iff.mp h with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨u,List.mem_of_mem_erase v⟩
    · exact .inr ⟨u,List.mem_of_mem_erase v⟩
  have ep := lift x e le
  have choose : ∃ y ∈ I, link z (I.erase y) e ≠ true := by
    rcases link_iff.mp ep with ⟨a,b⟩|⟨a,b⟩
    · refine ⟨_,b,?_⟩
      intro h
      rcases link_iff.mp h with h|h
      · exact ok.nd.not_mem_erase h.2
      · exact nz (h.1 ▸ b)
    · refine ⟨_,b,?_⟩
      intro h
      rcases link_iff.mp h with h|h
      · exact nz (h.1 ▸ b)
      · exact ok.nd.not_mem_erase h.2
  obtain ⟨y,hy,ny⟩ := choose
  obtain ⟨f,hf,lf⟩ := neighbor simple (ok.ind.mono List.erase_subset) (fail y hy)
  exact twice he hf ep (lift y f lf) (fun eq => ny (eq ▸ lf))

/-- Basic edge cost for uniquely identifying g clean items on a
transcript graph on |U| vertices. -/
theorem unique (nd : U.Nodup) (simple : Simple E) (ok : Candidate U E g I)
    (hg : 0 < g) (only : ∀ J, Candidate U E g J → J ⊆ I) :
    2*(U.length-g) + B (U.length-g) (g-1) ≤ E.length := by
  have cap : ∀ J : Items, J.Nodup → J ⊆ diff U I → Indep E J → J.length ≤ g-1 := by
    intro J d s h
    apply Classical.byContradiction
    intro neg
    have len : (J.take g).length = g := by rw [List.length_take]; omega
    have taken := List.take_subset g J
    have c : Candidate U E g (J.take g) :=
      ⟨d.sublist (List.take_sublist _ _),fun _ b => diff_subset (s (taken b)),len,h.mono taken⟩
    have z := only _ c
    have : (J.take g).length = 0 := by
      apply Nat.eq_zero_of_le_zero
      have : J.take g ⊆ ([] : Items) := by
        intro x hx
        exact ((in_diff.mp (s (taken hx))).2 (z hx)).elim
      exact card c.nd this
    omega
  have edges := turan simple (diff_nd nd) cap
  have deg := peel nd ok.sub (r := 2) (fun _ hz => two_links simple ok hg only hz)
  have sz := diff_card nd ok.nd ok.sub
  rw [ok.size] at sz
  rw [show U.length-g = (diff U I).length by omega]
  have maxe : E.countP (inside U) ≤ E.length := List.countP_le_length
  omega

end PairTesting.Graph
