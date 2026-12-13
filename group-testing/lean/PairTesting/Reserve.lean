import PairTesting.Search

/-!
At a critical query, all independent (g+1)-sets contain a common g-set C.
They are C plus one optional vertex. Adding q-1 edges leaves a unique
(g+1)-set. A decision tree has to pay for those alternatives in its
continuation, even if the auxiliary (g+1)-sets are outside the promise.
-/
namespace PairTesting.Graph

def price (n g : Nat) := 2*(n-g) + B (n-g) (g-1)

def current (U : Items) (E : Edges) (g : Nat) (P : Items) (b : Bool) : Pool :=
  fun I => P ⊆ I ∧ (Candidate U E g I ∨ (b = true ∧ Candidate U E (g+1) I))

variable {U P Q C I X : Items} {E : Edges} {g x y z : Nat} {l r : Tree} {b : Bool}

theorem Candidate.erase (h : Candidate U E (g+1) I) (hz : z ∈ I) :
    Candidate U E g (I.erase z) :=
  ⟨h.nd.erase z,fun _ h' => h.sub (List.mem_of_mem_erase h'),
    by rw [List.length_erase_of_mem hz,h.size]; omega,h.ind.mono List.erase_subset⟩

theorem Candidate.base (h : Candidate U E (g+1) (z::C)) : Candidate U E g C :=
  ⟨(List.nodup_cons.mp h.nd).2,(List.cons_subset.mp h.sub).2,
    Nat.succ.inj h.size,h.ind.mono (fun _ a => List.mem_cons_of_mem _ a)⟩

theorem reserve (nd : U.Nodup) (simple : Simple E) (hg : 0 < g)
    (ex : ∃ I, Candidate U E (g+1) I)
    (dc : C.Nodup) (sz : C.length = g)
    (common : ∀ I, Candidate U E (g+1) I → C ⊆ I) :
    ∃ X : Items, X.Nodup ∧ 0 < X.length ∧
      (∀ v ∈ X, v ∉ C ∧ Candidate U E (g+1) (v::C)) ∧
      price U.length (g+1) + 1 ≤ E.length + X.length := by
  classical
  let opts := (diff U C).filter (fun v => decide (Candidate U E (g+1) (v::C)))
  have mem : ∀ v, v ∈ opts ↔ v ∉ C ∧ Candidate U E (g+1) (v::C) := by
    intro v
    constructor
    · intro hv
      obtain ⟨h,e⟩ := List.mem_filter.mp hv
      exact ⟨(in_diff.mp h).2,of_decide_eq_true e⟩
    · intro h
      exact List.mem_filter.mpr ⟨in_diff.mpr ⟨(List.cons_subset.mp h.2.sub).1,h.1⟩,
        decide_eq_true h.2⟩
  have occurs : ∀ I, Candidate U E (g+1) I → ∀ v ∈ diff I C, v ∈ opts := by
    intro I h v hv
    obtain ⟨vi,nc⟩ := in_diff.mp hv
    have sub : v::C ⊆ I := List.cons_subset.mpr ⟨vi,common I h⟩
    exact (mem v).mpr ⟨nc,List.nodup_cons.mpr ⟨nc,dc⟩,fun _ a => h.sub (sub a),
      by rw [List.length_cons,sz],h.ind.mono sub⟩
  obtain ⟨I,ok⟩ := ex
  obtain ⟨v,vi,_⟩ := split_one ok.nd dc (common I ok) (by rw [sz,ok.size])
  have ne := occurs _ ok _ vi
  have d : opts.Nodup := (diff_nd (I := C) nd).sublist List.filter_sublist
  have hi := List.length_pos_of_mem ne
  refine ⟨opts,d,hi,fun v => (mem v).mp,?_⟩
  have c : ∃ c ∈ C, True := by
    match C with
    | [] => simp at sz; omega
    | c::_ => exact ⟨c,by simp,trivial⟩
  obtain ⟨c,hc,_⟩ := c
  let extra := (opts.erase v).map (fun w => (w,c))
  have ll : Simple (extra ++ E) := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      have nw := ((mem w).mp (List.mem_of_mem_erase hw)).1
      exact fun e => nw ((show w = c from e) ▸ hc)
    · exact simple e h
  have orig := ((mem v).mp ne).2
  have single : Candidate U (extra ++ E) (g+1) (v::C) := by
    refine ⟨orig.nd,orig.sub,orig.size,?_⟩
    intro e he h1 h2
    rcases List.mem_append.mp he with a|a
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp a
      obtain ⟨nv,hw⟩ := d.mem_erase_iff.mp hw
      exact ((mem w).mp hw).1 ((List.mem_cons.mp h1).resolve_left nv)
    exact orig.ind e a h1 h2
  have only : ∀ J, Candidate U (extra ++ E) (g+1) J → J ⊆ v::C := by
    intro J h
    have j : Candidate U E (g+1) J :=
      ⟨h.nd,h.sub,h.size,fun _ a => h.ind _ (List.mem_append.mpr (.inr a))⟩
    intro w hw
    by_cases wc : w ∈ C
    · exact List.mem_cons_of_mem _ wc
    by_cases wv : w = v
    · exact List.mem_cons.mpr (.inl wv)
    have ow := occurs _ j w (in_diff.mpr ⟨hw,wc⟩)
    have e : (w,c) ∈ extra := List.mem_map.mpr ⟨w,d.mem_erase_iff.mpr ⟨wv,ow⟩,rfl⟩
    exact (h.ind _ (List.mem_append.mpr (.inl e)) hw (common _ j hc)).elim
  have bound := unique nd ll single (by omega) only
  rw [List.length_append,show extra.length = opts.length-1 by
    simp only [extra,List.length_map,List.length_erase_of_mem ne]] at bound
  unfold price
  omega

/-- With |P| <= g-1, two deletions from any auxiliary candidate
give distinct admissible inputs. -/
theorem not_done (ok : Candidate U E (g+1) I) (pd : P.Nodup) (sub : P ⊆ I)
    (small : P.length < g) (sep : Separates .done (current U E g P b)) : False := by
  have c := diff_card ok.nd pd sub
  rw [ok.size] at c
  obtain ⟨x,hx,y,hy,ne⟩ := two (diff_nd (I := P) ok.nd) (by omega)
  have witness : ∀ z ∈ diff I P, current U E g P b (I.erase z) := by
    intro z hz
    obtain ⟨zi,np⟩ := in_diff.mp hz
    exact ⟨fun w h => ok.nd.mem_erase_iff.mpr ⟨fun e => np (e ▸ h),sub h⟩,.inl (ok.erase zi)⟩
  have yx : y ∈ I.erase x := ok.nd.mem_erase_iff.mpr ⟨Ne.symm ne,(in_diff.mp hy).1⟩
  exact ok.nd.not_mem_erase (sep _ _ (witness _ hx) (witness _ hy) rfl yx)

theorem erase_hit (sub : P ⊆ I) (ok : Candidate U E (g+1) I)
    (hz : z ∈ diff [x,y] P) (zi : z ∈ I) :
    subpool (current U E g P b) x y true (I.erase z) := by
  obtain ⟨xy,off⟩ := in_diff.mp hz
  refine ⟨⟨fun w hw => ok.nd.mem_erase_iff.mpr ⟨fun e => off (e ▸ hw),sub hw⟩,
    .inl (ok.erase zi)⟩,probe_bad.mpr ?_⟩
  intro both
  exact ok.nd.not_mem_erase (show z ∈ I.erase z from by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at xy
    rcases xy with h|h
    · exact h ▸ both.1
    · exact h ▸ both.2)

theorem option_hit (sub : P ⊆ C) (ok : Candidate U E (g+1) (x::C))
    {u v : Nat} (hz : z ∈ diff [u,v] P) (zc : z ∈ C) :
    subpool (current U E g P b) u v true (x::C.erase z) := by
  have hit := erase_hit (b := b) (fun _ h => List.mem_cons_of_mem x (sub h))
    ok hz (List.mem_cons_of_mem _ zc)
  have ne : x ≠ z := fun e => (List.nodup_cons.mp ok.nd).1 (e ▸ zc)
  rwa [List.erase_cons_tail (by simpa using ne)] at hit

private theorem two_bases (sep : Separates (.test x y l r) (current U E g P b))
    (nd : X.Nodup) (dc : C.Nodup) (sub : P ⊆ C)
    (choices : ∀ v ∈ X, v ∉ C ∧ Candidate U E (g+1) (v::C))
    (fresh : diff [x,y] P ⊆ C)
    (h : 2 ≤ (diff [x,y] P).length) (ne : x ≠ y) : X.length ≤ r.depth := by
  have dl : [x,y].Nodup := by simp [ne]
  obtain ⟨a,ha,c,hc,ac⟩ := two (diff_nd (I := P) dl) h
  apply grid (A := C.erase a) (B := C.erase c) (w := c) (sep.branch true) nd
  · exact fun v hv =>
      ⟨fun h => (choices v hv).1 (List.mem_of_mem_erase h),
       fun h => (choices v hv).1 (List.mem_of_mem_erase h)⟩
  · exact fun v hv =>
      ⟨option_hit sub (choices v hv).2 ha (fresh ha),option_hit sub (choices v hv).2 hc (fresh hc)⟩
  · exact dc.mem_erase_iff.mpr ⟨ac.symm,fresh hc⟩
  · exact dc.not_mem_erase

private theorem one_base (sep : Separates (.test x y l r) (current U E g P b))
    (nd : X.Nodup) (sub : P ⊆ C)
    (choices : ∀ v ∈ X, v ∉ C ∧ Candidate U E (g+1) (v::C))
    (fresh : diff [x,y] P ⊆ C) (h : 0 < (diff [x,y] P).length) :
    X.length ≤ r.depth+1 := by
  have e : ∃ z, z ∈ diff [x,y] P := by
    generalize diff [x,y] P = D at h ⊢
    match D with
    | [] => simp at h
    | z::_ => exact ⟨z,by simp⟩
  obtain ⟨z,hz⟩ := e
  exact line (A := C.erase z) (sep.branch true) nd
    (fun v hv h => (choices v hv).1 (List.mem_of_mem_erase h))
    (fun v hv => option_hit sub (choices v hv).2 hz (fresh hz))
    (extra := false) (by simp)

private theorem plus_base (sep : Separates (.test x y l r) (current U E g P true))
    (nd : X.Nodup) (nonempty : 0 < X.length) (sub : P ⊆ C)
    (choices : ∀ v ∈ X, v ∉ C ∧ Candidate U E (g+1) (v::C))
    (hx : x ∈ C) (hy : y ∈ C) : X.length ≤ l.depth := by
  have base : Candidate U E g C := by
    match X with
    | [] => simp at nonempty
    | v::_ => exact (choices v (by simp)).2.base
  have h := line (A := C) (sep.branch false) nd (fun v hv => (choices v hv).1)
    (fun v hv => ⟨⟨fun _ h => List.mem_cons_of_mem _ (sub h),
      .inr ⟨rfl,(choices v hv).2⟩⟩,probe_clean.mpr ⟨by simp [hx],by simp [hy]⟩⟩)
    (extra := true) (fun _ => ⟨⟨sub,.inl base⟩,probe_clean.mpr ⟨hx,hy⟩⟩)
  simpa [path] using h

private theorem full_base (sep : Separates (.test x y l r) (current U E g P b))
    (ok : Candidate U E (g+1) C) (sub : P ⊆ C) (fresh : diff [x,y] P ⊆ C)
    (h : 2 ≤ (diff [x,y] P).length) (ne : x ≠ y) : 1 ≤ r.depth := by
  have dl : [x,y].Nodup := by simp [ne]
  obtain ⟨a,ha,c,hc,ac⟩ := two (diff_nd (I := P) dl) h
  have h1 := erase_hit (b := b) sub ok ha (fresh ha)
  have h2 := erase_hit (b := b) sub ok hc (fresh hc)
  have id : Separates r (subpool (current U E g P b) x y true) := sep.branch true
  cases r with
  | done =>
    have w := ok.nd.mem_erase_iff.mpr ⟨ac.symm,fresh hc⟩
    exact (ok.nd.not_mem_erase (id _ _ h1 h2 rfl w)).elim
  | test => simp [Tree.depth]

theorem critical (nd : U.Nodup) (simple : Simple E) (hg : 0 < g)
    (ex : ∃ I, Candidate U E (g+1) I)
    (sep : Separates (.test x y l r) (current U E g P b)) (ne : x ≠ y)
    (dc : C.Nodup) (sub : P ⊆ C) (hx : x ∈ C) (hy : y ∈ C)
    (fresh : diff [x,y] P ⊆ C) (sz : C.length = P.length + (diff [x,y] P).length)
    (before : P.length < g) (after : g ≤ C.length)
    (common : ∀ I, Candidate U E (g+1) I → C ⊆ I) :
    price U.length (g+1) + (g+b.toNat)/2+1 ≤
      E.length + (P.length+1)/2 + (Tree.test x y l r).depth := by
  have lim : (diff [x,y] P).length ≤ 2 :=
    card (diff_nd (by simp [ne])) diff_subset
  have e := b.toNat_le
  by_cases h : C.length = g
  · obtain ⟨X,dx,nonempty,choices,paid⟩ := reserve nd simple hg ex dc h common
    rw [Tree.depth]
    by_cases s : 2 ≤ (diff [x,y] P).length
    · have := two_bases sep dx dc sub choices fresh s ne
      omega
    · cases b
      · have := one_base sep dx sub choices fresh (by omega)
        simp only [show false.toNat = 0 by rfl]
        omega
      · have := plus_base sep dx nonempty sub choices hx hy
        omega
  obtain ⟨I,ok⟩ := ex
  have len := card dc (common _ ok)
  rw [ok.size] at len
  have c : Candidate U E (g+1) C :=
    ⟨dc,fun _ a => ok.sub (common _ ok a),by omega,ok.ind.mono (common _ ok)⟩
  have single : ∀ J, Candidate U E (g+1) J → J ⊆ C :=
    fun J j => cover dc (common J j) (by rw [j.size]; omega)
  have bound : price U.length (g+1) ≤ E.length := unique nd simple c (by omega) single
  have := full_base sep c sub fresh (by omega) ne
  rw [Tree.depth]; omega

end PairTesting.Graph
