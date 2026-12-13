import PairTesting.Families

/-!
An adversary for every adaptive decision tree, including overlapping and
uninformative probes. The adversary may discard inputs. It keeps a whole
hard subfamily compatible with the transcript at every step.
-/
namespace PairTesting.Lower

/-- With p known positive pairs, the hard part has cost reduced by p.
When all d pairs are known positive, d orientation bits remain.
'locked' means singletons are unavailable and there is no known clean
item outside the active population. -/
def score (locked : Bool) (n d p : Nat) : Nat :=
  if p = d then d
  else if locked then cost n d - p
  else min (n-1) (cost n d - p)

structure State where
  E : Matching
  R : Items
  d : Nat
  w : Labels
  locked : Bool

namespace State

def live (s : State) := items s.E s.R
def fits (s : State) := family s.E s.R s.d s.w
def value (s : State) := score s.locked s.live.length s.d s.E.length

structure Sound (s : State) (U : Items) (b : Bool) : Prop where
  sub : s.live ⊆ U
  nd : s.live.Nodup
  pd : s.E.length ≤ s.d
  dn : s.d < s.live.length
  lock : s.locked = true → b = false ∧ ∀ x ∈ U, x ∉ s.live → s.w x = true

/-- Restrict to one branch, keeping a sound subfamily with a loss of at
most one unit. The subfamily need not be observable by the algorithm. -/
def Respond (s : State) (U : Items) (b : Bool) (q : Labels → Bool) : Prop :=
  ∃ (t : State) (a : Bool), t.Sound U b ∧ t.live ⊆ s.live ∧ s.value ≤ t.value+1 ∧
    ∀ f, t.fits f → s.fits f ∧ q f = a

variable {s : State} {U : Items} {b : Bool} {x y : Nat} {q : Labels → Bool}

theorem constant (hs : s.Sound U b) {a : Bool} (hq : ∀ f, s.fits f → q f = a) :
    s.Respond U b q :=
  ⟨s, a, hs, fun _ h => h, Nat.le_succ _, fun f hf => ⟨hf,hq f hf⟩⟩

theorem Respond.change {r : Labels → Bool} (h : s.Respond U b q)
    (he : ∀ f, s.fits f → r f = q f) : s.Respond U b r := by
  obtain ⟨t,a,ht,hsub,pay,go⟩ := h
  refine ⟨t,a,ht,hsub,pay,?_⟩
  intro f hf
  obtain ⟨h1,h2⟩ := go f hf
  exact ⟨h1,(he f h1).trans h2⟩

theorem isClean (s : State) (eq : s.E.length = s.d) (hx : x ∈ s.R)
    {f : Labels} (hf : s.fits f) : f x = false := by
  have hw : (items s.E s.R).countP f = s.d := hf.1
  have h := count_ge (R := s.R) hf.2.1
  rw [hw] at h
  exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp (by omega : s.R.countP f = 0) x hx)

theorem tail_subset {T : Items} (p : s.live.Perm (x::T)) : T ⊆ s.live :=
  fun _ h => p.mem_iff.mpr (List.mem_cons_of_mem x h)

theorem extend_subset {T : Items} (h : T ⊆ s.live) (hs : s.Sound U b) : T ⊆ U :=
  fun _ hi => hs.sub (h hi)

/-- A probe touching a matched item can be answered by making that
item defective. This loses one item, one defective and one constraint. -/
theorem matched (hs : s.Sound U b) (hx : x ∈ s.live) (nx : x ∉ s.R)
    (hq : ∀ f : Labels, f x = true → q f = true) : s.Respond U b q := by
  obtain ⟨E,R,p,perm,lift⟩ := release s.E s.R x hx nx
  change s.live.Perm _ at perm
  have n := perm.length_eq
  simp only [List.length_cons] at n
  have sub := tail_subset perm
  obtain ⟨notx,nd⟩ := List.nodup_cons.mp (perm.nodup_iff.mp hs.nd)
  have pd := hs.pd
  have dn := hs.dn
  refine ⟨⟨E,R,s.d-1,fix s.w x true,s.locked⟩, true, ?_, sub, ?_, ?_⟩
  · refine ⟨extend_subset sub hs, nd, by dsimp; omega, ?_, ?_⟩
    · change s.d-1 < (items E R).length; omega
    intro lock
    refine ⟨(hs.lock lock).1, ?_⟩
    intro i hi ni
    change fix s.w x true i = true
    by_cases h : i = x
    · simp [fix,h]
    simp only [fix, if_neg h]
    apply (hs.lock lock).2 i hi
    intro mem
    exact ni ((List.mem_cons.mp (perm.mem_iff.mp mem)).resolve_left h)
  · change score _ _ _ _ ≤ score s.locked (items E R).length (s.d-1) E.length + 1
    simp only [score, cost]
    repeat' split <;> try omega
  · intro f hf
    have hw : (items E R).countP f = s.d-1 := hf.1
    have ho : off (items E R) (fix s.w x true) f := hf.2.2
    have fx := read_fixed ho notx
    refine ⟨⟨?_,lift f fx hf.2.1, (undo ho).perm perm.symm⟩, hq f fx⟩
    change s.live.countP f = s.d
    rw [perm.countP_eq f, List.countP_cons_of_pos fx, hw]
    omega


/-- Two distinct free items. When one extra defective is left and at
least three items are clean, say both are clean. Otherwise keep the
new positive pair in the matching. -/
theorem freshPair (hs : s.Sound U b) (hx : x ∈ s.R) (hy : y ∈ s.R)
    (ne : x ≠ y) : s.Respond U b (answer x y) := by
  by_cases eq : s.E.length = s.d
  · apply constant hs (a := false)
    intro f hf
    simp [answer, s.isClean eq hx hf, s.isClean eq hy hf]
  obtain ⟨R,perm⟩ := pull_two (E := s.E) hx hy ne
  change s.live.Perm _ at perm
  have pd := hs.pd
  have dn := hs.dn
  have n := perm.length_eq
  simp only [List.length_cons] at n
  have nd := perm.nodup_iff.mp hs.nd
  by_cases last : s.E.length + 1 = s.d ∧ s.d + 3 ≤ s.live.length
  · have sub : items s.E R ⊆ s.live :=
      fun _ h => perm.mem_iff.mpr (by simp [h])
    refine ⟨⟨s.E,R,s.d,fix (fix s.w x false) y false,false⟩, false, ?_, sub, ?_, ?_⟩
    · exact ⟨extend_subset sub hs, (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2,
        pd, by change s.d < (items s.E R).length; omega, by simp⟩
    · change score _ _ _ _ ≤ score false (items s.E R).length s.d s.E.length + 1
      simp only [score, cost, if_neg eq, Bool.false_eq_true, if_false]
      split <;> omega
    · intro f hf
      have ho : off (items s.E R) (fix (fix s.w x false) y false) f := hf.2.2
      obtain ⟨fx,fy,off'⟩ := undo_two ho nd
      have hw : (items s.E R).countP f = s.d := hf.1
      refine ⟨⟨?_, hf.2.1, off'.perm perm.symm⟩, by simp [answer,fx,fy]⟩
      change s.live.countP f = s.d
      rw [perm.countP_eq f]
      simp [List.countP_cons,fx,fy,hw]
  · have sub : x::y::items s.E R ⊆ s.live := fun _ h => perm.mem_iff.mpr h
    refine ⟨⟨(x,y)::s.E,R,s.d,s.w,s.locked⟩, true, ?_, sub, ?_, ?_⟩
    · refine ⟨extend_subset sub hs, nd, ?_, ?_, ?_⟩
      · change s.E.length+1 ≤ s.d; omega
      · exact perm.length_eq ▸ dn
      · intro lock
        refine ⟨(hs.lock lock).1, ?_⟩
        intro i hi ni
        exact (hs.lock lock).2 i hi (fun h => ni (perm.mem_iff.mp h))
    · change score _ _ _ _ ≤ score s.locked (x::y::items s.E R).length s.d
        (s.E.length+1) + 1
      rw [← perm.length_eq]
      simp only [score,cost,if_neg eq]
      repeat' split <;> try omega
    · intro f hf
      obtain ⟨hw,hh,ho⟩ := hf
      obtain ⟨hxy,hE⟩ := (hit_cons _ _ _ _).mp hh
      exact ⟨⟨(perm.countP_eq f).trans hw,hE,off.perm ho perm.symm⟩,hxy⟩

/-- A free singleton can only occur in the unlocked model. Say clean,
except when only one clean item is left and there is a spare defective. -/
theorem singleton (hs : s.Sound U b) (hx : x ∈ s.R) (unlock : s.locked ≠ true) :
    s.Respond U b (fun f => f x) := by
  by_cases eq : s.E.length = s.d
  · exact constant hs (fun _ hf => s.isClean eq hx hf)
  have perm := pull_free (E := s.E) hx
  change s.live.Perm _ at perm
  have sub := tail_subset perm
  have pd := hs.pd
  have dn := hs.dn
  have n := perm.length_eq
  simp only [List.length_cons] at n
  obtain ⟨nx,nd⟩ := List.nodup_cons.mp (perm.nodup_iff.mp hs.nd)
  by_cases only : s.live.length = s.d + 1
  · refine ⟨⟨s.E,s.R.erase x,s.d-1,fix s.w x true,false⟩, true, ?_, sub, ?_, ?_⟩
    · exact ⟨extend_subset sub hs, nd, by change s.E.length ≤ s.d-1; omega,
        by change s.d-1 < (items s.E (s.R.erase x)).length; omega, by simp⟩
    · change score _ _ _ _ ≤ score false (items s.E (s.R.erase x)).length
        (s.d-1) s.E.length + 1
      simp only [score, cost, if_neg eq, if_neg unlock, Bool.false_eq_true, if_false]
      split <;> omega
    · intro f hf
      have ho : off (items s.E (s.R.erase x)) (fix s.w x true) f := hf.2.2
      have fx := read_fixed ho nx
      have hw : (items s.E (s.R.erase x)).countP f = s.d-1 := hf.1
      refine ⟨⟨?_, hf.2.1, (undo ho).perm perm.symm⟩, fx⟩
      change s.live.countP f = s.d
      rw [perm.countP_eq f, List.countP_cons_of_pos fx, hw]; omega
  · refine ⟨⟨s.E,s.R.erase x,s.d,fix s.w x false,false⟩, false, ?_, sub, ?_, ?_⟩
    · exact ⟨extend_subset sub hs, nd, pd,
        by change s.d < (items s.E (s.R.erase x)).length; omega, by simp⟩
    · change score _ _ _ _ ≤ score false (items s.E (s.R.erase x)).length
        s.d s.E.length + 1
      simp only [score, cost, if_neg eq, if_neg unlock, Bool.false_eq_true, if_false]
      omega
    · intro f hf
      have ho : off (items s.E (s.R.erase x)) (fix s.w x false) f := hf.2.2
      have fx := read_fixed ho nx
      have hw : (items s.E (s.R.erase x)).countP f = s.d := hf.1
      refine ⟨⟨?_, hf.2.1, (undo ho).perm perm.symm⟩, fx⟩
      change s.live.countP f = s.d
      rw [perm.countP_eq f]; simp [List.countP_cons,fx,hw]


theorem swap (h : s.Respond U b (answer x y)) : s.Respond U b (answer y x) :=
  h.change fun _ _ => Bool.or_comm _ _

theorem active (hs : s.Sound U b) (leg : legal U b x y) (hx : x ∈ s.live) :
    s.Respond U b (answer x y) := by
  by_cases rx : x ∈ s.R
  · by_cases hy : y ∈ s.live
    · by_cases ry : y ∈ s.R
      · by_cases ne : x = y
        · subst y
          have unlock : s.locked ≠ true := by
            intro h
            exact Bool.false_ne_true ((hs.lock h).1.symm.trans
              (leg.2.2.resolve_left (by simp)))
          exact (singleton hs rx unlock).change (by simp [answer])
        · exact freshPair hs rx ry ne
      · exact matched hs hy ry (fun f h => by simp [answer, h])
    · by_cases bad : s.w y = true
      · exact constant (a := true) hs (fun f hf => by simp [answer,hf.2.2 y hy,bad])
      · have unlock : s.locked ≠ true := fun h => bad ((hs.lock h).2 y leg.2.1 hy)
        exact (singleton hs rx unlock).change
          (fun f hf => by simp [answer,hf.2.2 y hy,Bool.eq_false_iff.mpr bad])
  · exact matched hs hx rx (fun f h => by simp [answer, h])

theorem step (hs : s.Sound U b) (leg : legal U b x y) : s.Respond U b (answer x y) := by
  by_cases hx : x ∈ s.live
  · exact active hs leg hx
  by_cases hy : y ∈ s.live
  · have leg' : legal U b y x :=
      ⟨leg.2.1,leg.1,leg.2.2.imp_left Ne.symm⟩
    exact swap (active hs leg' hy)
  exact constant (a := answer x y s.w) hs
    (fun f hf => by simp [answer,hf.2.2 x hx,hf.2.2 y hy])

/-- Induction on the actual tree. No bound is assumed on the number of
times an item is used or on the choice of labels after either answer. -/
theorem lower (hs : s.Sound U b) {t : Tree} (leg : t.valid U b)
    (correct : t.identifies s.live s.fits) : s.value ≤ t.depth := by
  induction t generalizing s with
  | done =>
    by_cases hd : 0 < s.d
    · obtain ⟨f,g,hf,hg,ne⟩ := ambiguous s.E s.R s.d s.w hs.nd hs.pd hd hs.dn
      exact (ne (correct f g hf hg rfl)).elim
    · have hp := hs.pd
      have eq : s.E.length = s.d := by omega
      simp only [Tree.depth,value,score,if_pos eq]
      omega
  | test x y l r il ir =>
    obtain ⟨hxy,hl,hr⟩ := leg
    obtain ⟨t,a,ht,sub,pay,keep⟩ := step hs hxy
    simp only [Tree.depth]
    cases a
    · have h : l.identifies t.live t.fits := by
        intro f g hf hg he i hi
        obtain ⟨hf',fx⟩ := keep f hf
        obtain ⟨hg',gx⟩ := keep g hg
        exact correct f g hf' hg' (by simp [Tree.trace,fx,gx,he]) i (sub hi)
      have := il ht hl h
      omega
    · have h : r.identifies t.live t.fits := by
        intro f g hf hg he i hi
        obtain ⟨hf',fx⟩ := keep f hf
        obtain ⟨hg',gx⟩ := keep g hg
        exact correct f g hf' hg' (by simp [Tree.trace,fx,gx,he]) i (sub hi)
      have := ir ht hr h
      omega

end State

theorem initial {n d k : Nat} {b : Bool} (dn : d < n)
    (alg : Can b n d k) : score (!b) n d 0 ≤ k := by
  obtain ⟨t,leg,dep,id⟩ := alg
  let start : State := ⟨[],List.range n,d,fun _ => true,!b⟩
  have hs : start.Sound (List.range n) b := by
    refine ⟨fun _ h => h, List.nodup_range, Nat.zero_le _, ?_, ?_⟩
    · simpa [start,State.live] using dn
    · intro lock
      exact ⟨by simpa [start] using lock,fun _ _ _ => rfl⟩
  have h := State.lower hs leg (t := t) (fun f g hf hg => id f g hf.1 hg.1)
  simpa [start,State.value,State.live] using Nat.le_trans h dep

end PairTesting.Lower

namespace PairTesting

theorem pairs_lower {n d k : Nat} (hd : 0 < d) (dn : d < n)
    (alg : Can false n d k) : cost n d ≤ k := by
  simpa [Lower.score, Nat.ne_of_lt hd] using Lower.initial dn alg

theorem singles_lower {n d k : Nat} (hd : 0 < d) (dn : d < n)
    (alg : Can true n d k) : min (n-1) (cost n d) ≤ k := by
  simpa [Lower.score, Nat.ne_of_lt hd] using Lower.initial dn alg

end PairTesting
