import PairTesting.Reserve

/-!
Two adversaries for strict pair testing. Both proofs are by induction
on arbitrary adaptive trees. The second maintains independent sets of
size g+1 until the next forced negative would identify at least g items.
-/
namespace PairTesting.Graph
variable {U I P : Items} {x y g d k n a : Nat} {t : Tree} {E : Edges} {b : Bool}

theorem Simple.add (simple : Simple E) (ne : x ≠ y) : Simple ((x,y)::E) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|h
  · exact ne
  · exact simple _ h

theorem Candidate.positive (h : Candidate U ((x,y)::E) g I) : ¬(x ∈ I ∧ y ∈ I) :=
  fun p => h.ind (x,y) (by simp) p.1 p.2

private theorem forced (no : ¬∃ J, Candidate U ((x,y)::E) g J)
    (h : Candidate U E g I) : x ∈ I ∧ y ∈ I := by
  apply Classical.byContradiction
  intro miss
  exact no ⟨I,h.nd,h.sub,h.size,h.ind.add (fun u v => miss ⟨u,v⟩)⟩

theorem all_positive (nd : U.Nodup) (simple : Simple E)
    (ex : ∃ I, Candidate U E g I) (hg : 0 < g)
    (sep : Separates t (Candidate U E g)) (leg : t.valid U false) :
    price U.length g ≤ E.length + t.depth := by
  induction t generalizing E with
  | done =>
    obtain ⟨I,h⟩ := ex
    exact unique nd simple h hg (fun J hj => sep J I hj h rfl)
  | test x y l r il ir =>
    have ne : x ≠ y := leg.1.2.2.resolve_right (by decide)
    rw [Tree.depth]
    by_cases next : ∃ I, Candidate U ((x,y)::E) g I
    · have h := ir (simple.add ne) next (sep.yes
        (fun _ c => c.dropEdge) (fun _ c => c.positive)) leg.2.2
      rw [List.length_cons] at h
      omega
    · have h := il simple ex (sep.no (fun _ c => c) (fun _ c => forced next c)) leg.2.1
      omega

theorem auxiliary (nd : U.Nodup) (hg : 0 < g) (simple : Simple E)
    (ex : ∃ I, Candidate U E (g+1) I) (pd : P.Nodup) (small : P.length < g)
    (orig : ∀ I, Candidate U E (g+1) I → P ⊆ I)
    (sep : Separates t (current U E g P b)) (leg : t.valid U false) :
    price U.length (g+1) + (g+b.toNat)/2+1 ≤ E.length + (P.length+1)/2 + t.depth := by
  induction t generalizing E P with
  | done =>
    obtain ⟨I,h⟩ := ex
    exact (not_done h pd (orig _ h) small sep).elim
  | test x y l r il ir =>
    have ne : x ≠ y := leg.1.2.2.resolve_right (by decide)
    by_cases next : ∃ I, Candidate U ((x,y)::E) (g+1) I
    · have sub : Separates r (current U ((x,y)::E) g P b) := by
        apply sep.yes
        · rintro J ⟨s,h|⟨e,h⟩⟩
          · exact ⟨s,.inl h.dropEdge⟩
          · exact ⟨s,.inr ⟨e,h.dropEdge⟩⟩
        · rintro J ⟨_,h|⟨_,h⟩⟩ <;> exact h.positive
      have h := ir (simple.add ne) next pd small (fun _ c => orig _ c.dropEdge) sub leg.2.2
      rw [List.length_cons] at h
      rw [Tree.depth]; omega
    let Q := diff [x,y] P
    let C := Q ++ P
    have dq : Q.Nodup := diff_nd (by simp [ne])
    have dc : C.Nodup := List.pairwise_append.mpr ⟨dq,pd,
      fun _ hz _ hw e => (in_diff.mp hz).2 (e ▸ hw)⟩
    have fresh : Q ⊆ C := fun _ h => List.mem_append.mpr (.inl h)
    have old : P ⊆ C := fun _ h => List.mem_append.mpr (.inr h)
    have inside : [x,y] ⊆ C := by
      intro z hz
      by_cases h : z ∈ P
      · exact old h
      · exact fresh (in_diff.mpr ⟨hz,h⟩)
    have hx : x ∈ C := inside (by simp)
    have hy : y ∈ C := inside (by simp)
    have sz : C.length = P.length + Q.length := by simp [C,Nat.add_comm]
    have common : ∀ J, Candidate U E (g+1) J → C ⊆ J := by
      intro J h
      have xy := forced next h
      have sub : [x,y] ⊆ J := by simp [List.cons_subset,xy]
      exact List.append_subset.mpr ⟨fun _ a => sub (diff_subset a),orig J h⟩
    by_cases stop : g ≤ C.length
    · exact critical nd simple hg ex sep ne dc old hx hy fresh sz small stop common
    have sub : Separates l (current U E g C b) :=
      sep.no (fun _ h => ⟨fun _ a => h.1 (old a),h.2⟩)
        (fun _ h => ⟨h.1 hx,h.1 hy⟩)
    have h := il simple ex dc (by omega) common sub leg.2.1
    have lim : Q.length ≤ 2 := card dq diff_subset
    rw [Tree.depth]; omega

theorem empty_graph (nd : U.Nodup) (h : g ≤ U.length) :
    ∃ I, Candidate U [] g I :=
  ⟨U.take g,nd.sublist (List.take_sublist _ _),List.take_subset _ _,
    by rw [List.length_take,Nat.min_eq_left h],by simp [Indep]⟩

/-- Lower bound L in the paper, where g = n-d. -/
def bound (b : Bool) (d g : Nat) :=
  max (2*d+B d (g-1)) (2*d+(g+b.toNat)/2-1+B (d-1) g)

theorem lower {S : Family} (nd : U.Nodup) (hd : 0 < d) (hg : 2 ≤ g)
    (sz : U.length = d+g)
    (ok : ∀ f, U.countP f = d ∨ (b = true ∧ U.countP f = d-1) → S f)
    (sol : Solves U false U S k) : bound b d g ≤ k := by
  obtain ⟨t,leg,depth,id⟩ := sol
  have sep : Separates t (current U [] g [] b) := by
    have adm : ∀ I, current U [] g [] b I → I ⊆ U ∧ S (code I) := by
      rintro I ⟨_,h|⟨e,h⟩⟩
      · exact ⟨h.sub,ok _ (.inl (by rw [count_code nd h.nd h.sub,sz,h.size]; omega))⟩
      · exact ⟨h.sub,ok _ (.inr ⟨e,by rw [count_code nd h.nd h.sub,sz,h.size]; omega⟩)⟩
    intro I J hi hj he x hx
    have eq := id _ _ (adm I hi).2 (adm J hj).2 he x ((adm I hi).1 hx)
    exact code_clean.mp (eq.symm.trans (code_clean.mpr hx))
  have simple : Simple [] := by simp [Simple]
  have a := all_positive nd simple (empty_graph (g := g) nd (by omega)) (by omega)
    (sep.restrict (fun _ h => ⟨by simp,.inl h⟩)) leg
  have c := auxiliary (g := g) nd (by omega) simple (empty_graph nd (by omega))
    (by simp) (by simp; omega) (by simp) sep leg
  simp only [price,List.length_nil,sz,Nat.add_sub_cancel,
    show d+g-(g+1) = d-1 by omega,Nat.add_sub_cancel] at a c
  unfold bound
  omega

theorem lower_exact (hd : 0 < d) (hg : d+2 ≤ n) (can : Can false n d k) :
    bound false d (n-d) ≤ k := by
  apply lower List.nodup_range hd (by omega) (by simp; omega) _ can
  intro f hf
  exact hf.resolve_right (by simp)

theorem lower_interval (ad : a < d) (hg : d+2 ≤ n) (can : CanInterval false n a d k) :
    bound true d (n-d) ≤ k := by
  apply lower List.nodup_range (by omega) (by omega) (by simp; omega) _ can
  intro f hf
  omega

end PairTesting.Graph
