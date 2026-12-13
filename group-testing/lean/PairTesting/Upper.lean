import PairTesting.Model

/-!
Constructing adaptive trees. The upper-bound lemmas are uniform in the input
family. This allows a known clean item to be used for singleton simulation
without changing the set of legal physical tests.
-/
namespace PairTesting
namespace Upper

variable {U I J R : Items} {b : Bool} {S : Family} {k d x y : Nat}

/-- For each active item a legal probe reads its label, on the current family. -/
def Readable (U : Items) (b : Bool) (I : Items) (S : Family) : Prop :=
  ∀ i ∈ I, ∃ j, legal U b i j ∧ ∀ f, S f → answer i j f = f i

theorem readable_clean {z : Nat} (sub : I ⊆ U) (hz : z ∈ U) (out : z ∉ I)
    (good : ∀ f, S f → f z = false) : Readable U b I S := by
  intro i hi
  exact ⟨z, ⟨sub hi, hz, .inl (fun h => out (h ▸ hi))⟩,
    fun f hf => by simp [answer, good f hf]⟩

theorem Readable.restrict {T : Family} (h : Readable U b I S) (hj : J ⊆ I)
    (ht : ∀ f, T f → S f) : Readable U b J T := by
  intro i hi
  obtain ⟨j, leg, hread⟩ := h i (hj hi)
  exact ⟨j, leg, fun f hf => hread f (ht f hf)⟩

theorem terminal (h : ∀ f g, S f → S g → Agree I f g) : Solves U b I S k :=
  ⟨.done, trivial, Nat.zero_le _, fun f g hf hg _ => h f g hf hg⟩

theorem extendGoal (sub : Solves U b J S k)
    (extend : ∀ f g, S f → S g → Agree J f g → Agree I f g) :
    Solves U b I S k := by
  obtain ⟨t, hl, hd, hs⟩ := sub
  exact ⟨t, hl, hd, fun f g hf hg he => extend f g hf hg (hs f g hf hg he)⟩

theorem query {q : Labels → Bool} (pos : 0 < k) (leg : legal U b x y)
    (read : ∀ f, S f → answer x y f = q f)
    (go : ∀ a, Solves U b I (fun f => S f ∧ q f = a) (k-1)) :
    Solves U b I S k := by
  obtain ⟨l, ll, ld, ls⟩ := go false
  obtain ⟨r, rl, rd, rs⟩ := go true
  refine ⟨.test x y l r, ⟨leg, ll, rl⟩, ?_, ?_⟩
  · simp only [Tree.depth]; omega
  intro f g hf hg ht
  simp only [Tree.trace, read f hf, read g hg, List.cons.injEq] at ht
  obtain ⟨ha, ht⟩ := ht
  cases h : q g
  · exact ls f g ⟨hf, ha.trans h⟩ ⟨hg, h⟩ (by simpa only [ha, h, Bool.false_eq_true, if_false] using ht)
  · exact rs f g ⟨hf, ha.trans h⟩ ⟨hg, h⟩ (by simpa only [ha, h, if_true] using ht)

theorem askOne (pos : 0 < k) (can : Readable U b I S) (hx : x ∈ I)
    (go : ∀ a, Solves U b I (fun f => S f ∧ f x = a) (k-1)) : Solves U b I S k := by
  obtain ⟨y, leg, read⟩ := can x hx
  exact query (q := fun f => f x) pos leg read go

theorem agree_cons {f g : Labels} (ha : f x = g x) (hs : Agree I f g) :
    Agree (x::I) f g := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact ha
  · exact hs i hi

theorem agree_perm {f g : Labels} (perm : I.Perm J) (hs : Agree I f g) :
    Agree J f g := fun i hi => hs i (perm.mem_iff.mpr hi)

theorem agree_known (known : ∀ f, S f → weight I d f)
    (triv : d = 0 ∨ I.length ≤ d) : Solves U b I S k := by
  apply terminal
  intro f g hf hg i hi
  have hf' := known f hf
  have hg' := known g hg
  unfold weight at hf' hg'
  rcases triv with h|h
  · rw [h] at hf' hg'
    rw [Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hf' i hi),
        Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hg' i hi)]
  · have hle : I.countP f ≤ I.length := List.countP_le_length
    have he : d = I.length := by omega
    rw [List.countP_eq_length.mp (hf'.trans he) i hi,
        List.countP_eq_length.mp (hg'.trans he) i hi]

/-- With the count known, read all but the last item. -/
theorem individual (can : Readable U b I S) (known : ∀ f, S f → weight I d f)
    (budget : I.length ≤ k + 1) : Solves U b I S k := by
  induction I generalizing S d k with
  | nil => apply terminal; simp [Agree]
  | cons i I ih =>
    simp only [List.length_cons] at budget
    by_cases h : I.length = 0
    · exact agree_known known (by simp; omega)
    apply askOne (by omega) can (List.mem_cons_self (a := i) ..)
    intro a
    refine extendGoal (J := I) ?_ (fun _ _ hf hg hfg => agree_cons (hf.2.trans hg.2.symm) hfg)
    apply ih (d := d - if a then 1 else 0)
    · exact can.restrict (fun _ hmem => List.mem_cons_of_mem _ hmem) (fun _ hf => hf.1)
    · intro f hf
      have hw := known f hf.1
      simp only [weight, List.countP_cons, hf.2] at hw ⊢
      omega
    · omega


/-- A positive pair and the label of its first endpoint determine at least
one defective. If that endpoint is clean, the second label is also fixed. -/
theorem other {f : Labels} (pos : answer x y f = true) (zero : f x = false) :
    f y = true := by simpa [answer, zero] using pos

theorem tailSub (sub : (x::I) ⊆ U) : I ⊆ U :=
  fun _ h => sub (List.mem_cons_of_mem x h)

/-- The same construction solves both promises. With only an upper bound
we cannot infer the last unread label from the count. -/
def Count (loose : Bool) (I : Items) (d : Nat) (f : Labels) : Prop :=
  I.countP f ≤ d ∧ (loose = false → d ≤ I.countP f)

variable {loose : Bool} {f : Labels}

theorem Count.exact (h : weight I d f) : Count false I d f :=
  ⟨Nat.le_of_eq h, fun _ => Nat.le_of_eq (Eq.symm h)⟩

theorem Count.zero (h : Count loose I 0 f) : weight I 0 f := Nat.eq_zero_of_le_zero h.1

theorem Count.perm (h : Count loose I d f) (perm : J.Perm I) : Count loose J d f := by
  unfold Count
  rw [perm.countP_eq]
  exact h

/-- Read every label when the exact number is not given. -/
theorem readAll (can : Readable U b I S) (budget : I.length ≤ k) : Solves U b I S k := by
  induction I generalizing S k with
  | nil => apply terminal; simp [Agree]
  | cons i I ih =>
    simp only [List.length_cons] at budget
    apply askOne (by omega) can (List.mem_cons_self (a := i) ..)
    intro a
    refine extendGoal (J := I) ?_ (fun _ _ hf hg hfg => agree_cons (hf.2.trans hg.2.symm) hfg)
    exact ih (can.restrict (fun _ h => List.mem_cons_of_mem _ h) (fun _ hf => hf.1)) (by omega)

theorem drop_one {f : Labels} (h : Count loose (x::I) d f) (hx : f x = true) :
    Count loose I (d-1) f := by
  simp only [Count, List.countP_cons_of_pos hx] at h ⊢
  exact ⟨by omega, fun hl => by have := h.2 hl; omega⟩

theorem drop_two {f : Labels} (h : Count loose (x::y::I) d f)
    (hx : f x = false) (hy : f y = true) : Count loose I (d-1) f := by
  simp only [Count, List.countP_cons, hx, hy, Bool.false_eq_true, if_false,
    if_true, Nat.add_zero] at h ⊢
  exact ⟨by omega, fun hl => by have := h.2 hl; omega⟩

/-- With a singleton simulator, the cutoff is n = 3d. In the sparse
region a negative test removes two items. A positive test followed by one
singleton query removes at least one item and one defective. -/
theorem finish (sub : I ⊆ U) (nd : I.Nodup) (can : Readable U b I S)
    (known : ∀ f, S f → Count loose I d f)
    (budget : min (I.length+loose.toNat-1) (cost (I.length+loose.toNat) d) ≤ k) : Solves U b I S k := by
  induction k using Nat.strongRecOn generalizing d I S with
  | ind k ih =>
    have extra := Bool.toNat_le loose
    by_cases hi : I.length + loose.toNat ≤ k + 1
    · cases loose
      · apply individual (d := d) can _ (by omega)
        exact fun f hf => Nat.le_antisymm (known f hf).1 ((known f hf).2 rfl)
      · apply readAll can
        simp at hi; omega
    by_cases hd : d = 0
    · subst d
      exact agree_known (d := 0) (fun f hf => (known f hf).zero) (.inl rfl)
    unfold cost at budget
    match I with
    | [] => simp at hi; omega
    | [_] => simp at hi budget; omega
    | x::y::R =>
      simp only [List.length_cons] at hi budget
      have st : (y::R) ⊆ U := tailSub sub
      have sr : R ⊆ U := tailSub st
      obtain ⟨nx, dy⟩ := List.nodup_cons.mp nd
      have dr := (List.nodup_cons.mp dy).2
      have leg : legal U b x y :=
        ⟨sub (by simp), st (by simp), .inl (fun h => nx (by simp [h]))⟩
      apply query (q := answer x y) (by omega) leg (fun _ _ => rfl)
      intro a
      cases a
      · refine extendGoal (J := R) ?_ ?_
        · apply ih (k-1) (by omega) (d := d) sr dr
          · exact can.restrict (fun _ h => by simp [h]) (fun _ h => h.1)
          · intro f hf
            obtain ⟨hx, hy⟩ := Bool.or_eq_false_iff.mp hf.2
            simpa [Count, List.countP_cons, hx, hy] using known f hf.1
          · unfold cost; omega
        · intro f g hf hg he
          obtain ⟨hx, hy⟩ := Bool.or_eq_false_iff.mp hf.2
          obtain ⟨gx, gy⟩ := Bool.or_eq_false_iff.mp hg.2
          exact agree_cons (hx.trans gx.symm) (agree_cons (hy.trans gy.symm) he)
      · apply askOne (x := x) (by omega)
          (can.restrict (fun _ h => h) (fun _ hf => hf.1)) (by simp)
        intro c
        cases c
        · refine extendGoal (J := R) ?_ ?_
          · apply ih (k-1-1) (by omega) (d := d-1) sr dr
            · exact can.restrict (fun _ h => by simp [h]) (fun _ h => h.1.1)
            · exact fun f hf => drop_two (known f hf.1.1) hf.2 (other hf.1.2 hf.2)
            · unfold cost; omega
          · intro f g hf hg he
            exact agree_cons (hf.2.trans hg.2.symm)
              (agree_cons ((other hf.1.2 hf.2).trans (other hg.1.2 hg.2).symm) he)
        · refine extendGoal (J := y::R) ?_ ?_
          · apply ih (k-1-1) (by omega) (d := d-1) st dy
            · exact can.restrict (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h.1.1)
            · exact fun f hf => drop_one (known f hf.1.1) hf.2
            · simp only [cost, List.length_cons]; omega
          · exact fun _ _ hf hg he => agree_cons (hf.2.trans hg.2.symm) he


/-- Given a matching of known positive pairs, read one endpoint of each.
A partner that is not determined re-enters the free pool. -/
theorem resolve {E : Matching} (sub : items E R ⊆ U) (nd : (items E R).Nodup)
    (can : Readable U b (items E R) S)
    (known : ∀ f, S f → Count loose (items E R) d f ∧ hit E f)
    (pd : E.length ≤ d) (pk : E.length ≤ k)
    (budget : E.length = d ∨ cost ((items E R).length + loose.toNat) d ≤ k + E.length) :
    Solves U b (items E R) S k := by
  induction E generalizing k d S R with
  | nil =>
    by_cases hd : d = 0
    · subst d
      exact agree_known (d := 0) (fun f hf => (known f hf).1.zero) (.inl rfl)
    apply finish sub nd can (fun f hf => (known f hf).1)
    simp only [List.length_nil, Nat.add_zero] at budget
    omega
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    simp only [List.length_cons, items_length, cost] at pd pk budget
    have st : y::items E R ⊆ U := tailSub sub
    have sr := tailSub st
    have dy := (List.nodup_cons.mp nd).2
    have dr := (List.nodup_cons.mp dy).2
    have hxy : ∀ f, S f → answer x y f = true ∧ hit E f :=
      fun f hf => (hit_cons _ _ _ _).mp (known f hf).2
    apply askOne (x := x) (by omega) can (by simp)
    intro a
    cases a
    · refine extendGoal (J := items E R) ?_ ?_
      · apply ih (d := d-1) sr dr
        · exact can.restrict (fun _ h => by simp [h]) (fun _ h => h.1)
        · intro f hf
          exact ⟨drop_two (known f hf.1).1 hf.2 (other (hxy f hf.1).1 hf.2), (hxy f hf.1).2⟩
        · omega
        · omega
        · simp only [items_length, cost]; omega
      · intro f g hf hg he
        exact agree_cons (hf.2.trans hg.2.symm) (agree_cons
          ((other (hxy f hf.1).1 hf.2).trans (other (hxy g hg.1).1 hg.2).symm) he)
    · have perm := items_pull E y R
      refine extendGoal (J := items E (y::R)) ?_ ?_
      · apply ih (d := d-1) (fun _ h => st (perm.mem_iff.mp h)) (perm.nodup_iff.mpr dy)
        · exact can.restrict
            (fun _ h => List.mem_cons_of_mem x (perm.mem_iff.mp h)) (fun _ h => h.1)
        · intro f hf
          have hw := drop_one (known f hf.1).1 hf.2
          exact ⟨hw.perm perm, (hxy f hf.1).2⟩
        · omega
        · omega
        · simp only [items_length, List.length_cons, cost]; omega
      · intro f g hf hg he
        exact agree_cons (hf.2.trans hg.2.symm) (agree_perm perm he)

theorem free_perm (E : Matching) (x y : Nat) (R : Items) :
    (items E (x::y::R)).Perm (x::y::items E R) :=
  (items_pull E x _).trans ((items_pull E y _).cons x)

/-- Exactly one defective per pair. Read orientations using an untouched
item that the promise forces clean. -/
theorem orient {E : Matching} {z : Nat}
    (sub : items E (z::R) ⊆ U) (nd : (items E (z::R)).Nodup)
    (known : ∀ f, S f → Count loose (items E (z::R)) d f ∧ hit E f)
    (hd' : E.length = d) (pk : E.length ≤ k) :
    Solves U b (items E (z::R)) S k := by
  have pd := Nat.le_of_eq hd'
  have hz : z ∈ items E (z::R) := items_free E _ (by simp)
  have clean : ∀ f, S f → f z = false := by
    intro f hf
    obtain ⟨hw, he⟩ := known f hf
    have hw := hw.1
    have hle := count_ge (R := z::R) he
    rw [List.countP_cons] at hle
    cases h : f z <;> simp [h] at * <;> omega
  have perm := items_pull E z R
  obtain ⟨nz, dr⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  have subr : items E R ⊆ U :=
    fun _ h => sub (perm.mem_iff.mpr (List.mem_cons_of_mem z h))
  refine extendGoal (J := items E R) ?_ ?_
  · apply resolve (loose := loose) subr dr (readable_clean subr (sub hz) nz clean) _ pd pk (.inl hd')
    intro f hf
    have hw := (known f hf).1.perm perm.symm
    exact ⟨by simpa [Count, List.countP_cons, clean f hf] using hw, (known f hf).2⟩
  · intro f g hf hg he
    exact agree_perm perm.symm (agree_cons ((clean f hf).trans (clean g hg).symm) he)

/-- Open with disjoint pairs. The first negative test yields a clean
helper. If all d pairs are positive, the extra free item is clean. -/
theorem opening {E : Matching} (sub : items E R ⊆ U) (nd : (items E R).Nodup)
    (known : ∀ f, S f → Count loose (items E R) d f ∧ hit E f)
    (hd : 0 < d) (pd : E.length ≤ d)
    (spare : 2*d < (items E R).length)
    (budget : cost ((items E R).length + loose.toNat) d ≤ k + E.length) :
    Solves U b (items E R) S k := by
  induction k using Nat.strongRecOn generalizing E R S with
  | ind k ih =>
    simp only [cost, items_length] at spare budget
    have pk : E.length ≤ k := by omega
    by_cases hd' : E.length = d
    · match R with
      | [] => simp at spare; omega
      | z::R => exact orient sub nd known hd' pk
    match R with
    | [] => simp at spare; omega
    | [_] => simp at spare; omega
    | x::y::R =>
      simp only [List.length_cons] at spare budget
      have perm := free_perm E x y R
      have s' : x :: y :: items E R ⊆ U := fun _ h => sub (perm.mem_iff.mpr h)
      have nd' := perm.nodup_iff.mp nd
      obtain ⟨nx, dy⟩ := List.nodup_cons.mp nd'
      have dr := (List.nodup_cons.mp dy).2
      have leg : legal U b x y :=
        ⟨s' (by simp), s' (by simp), .inl (fun h => nx (by simp [h]))⟩
      apply query (q := answer x y) (by omega) leg (fun _ _ => rfl)
      intro a
      cases a
      · refine extendGoal (J := items E R) ?_ ?_
        · have subr := tailSub (tailSub s')
          apply resolve (loose := loose) (d := d) subr dr
          · apply readable_clean subr leg.1 (fun h => nx (by simp [h]))
            exact fun _ hf => (Bool.or_eq_false_iff.mp hf.2).1
          · intro f hf
            obtain ⟨hx, hy⟩ := Bool.or_eq_false_iff.mp hf.2
            have hw := (known f hf.1).1.perm perm.symm
            exact ⟨by simpa [Count, List.countP_cons, hx, hy] using hw, (known f hf.1).2⟩
          · omega
          · omega
          · simp only [cost, items_length]; omega
        · intro f g hf hg he
          obtain ⟨hx, hy⟩ := Bool.or_eq_false_iff.mp hf.2
          obtain ⟨gx, gy⟩ := Bool.or_eq_false_iff.mp hg.2
          exact agree_perm perm.symm
            (agree_cons (hx.trans gx.symm) (agree_cons (hy.trans gy.symm) he))
      · refine extendGoal (J := items ((x,y)::E) R) ?_
          (fun _ _ _ _ he => agree_perm perm.symm he)
        apply ih (k-1) (by omega) (E := (x,y)::E) (R := R) s' nd'
        · intro f hf
          exact ⟨(known f hf.1).1.perm perm.symm,
            (hit_cons _ _ _ _).mpr ⟨hf.2, (known f hf.1).2⟩⟩
        · simp only [List.length_cons]; omega
        · simp only [items_length, List.length_cons]; omega
        · simp only [cost, items_length, List.length_cons]; omega

end Upper

theorem pairs_upper {n d : Nat} (hd : 0 < d) (h : 2*d < n) :
    Can false n d (cost n d) := by
  apply Upper.opening (loose := false) (E := []) (R := List.range n) (d := d)
    (fun _ h => h) List.nodup_range _ hd (Nat.zero_le d)
  · simpa using h
  · simp
  · exact fun _ hf => ⟨Upper.Count.exact hf, by simp [hit]⟩

theorem singles_upper {n d : Nat} :
    Can true n d (min (n-1) (cost n d)) := by
  apply Upper.finish (loose := false) (d := d) (fun _ h => h) List.nodup_range _
    (fun _ h => Upper.Count.exact h)
  · simp
  · intro i hi
    exact ⟨i, ⟨hi, hi, .inr rfl⟩, fun _ _ => by simp [answer]⟩

end PairTesting
