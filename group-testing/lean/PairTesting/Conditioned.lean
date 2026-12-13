import PairTesting.Upper
import PairTesting.Lower

/-!
Exact residual complexity for arbitrary disjoint known-positive pairs.
The count can be given exactly or as an interval. In the latter case the
two largest allowed counts already force the cost for the whole interval.
-/
namespace PairTesting

def Conditioned (b : Bool) (E : Matching) (R : Items) (d k : Nat) : Prop :=
  let U := items E R
  Solves U b U (fun f => weight U d f ∧ hit E f) k

def Interval (b : Bool) (E : Matching) (R : Items) (a d k : Nat) : Prop :=
  let U := items E R
  Solves U b U (fun f => a ≤ U.countP f ∧ U.countP f ≤ d ∧ hit E f) k

theorem Tree.valid.extend {t : Tree} {b : Bool} {I U : Items}
    (leg : t.valid I b) (sub : I ⊆ U) : t.valid U b := by
  induction t with
  | done => trivial
  | test x y l r il ir =>
    exact ⟨⟨sub leg.1.1, sub leg.1.2.1, leg.1.2.2⟩, il leg.2.1, ir leg.2.2⟩

private theorem fresh (I : Items) : ∃ z, z ∉ I := by
  suffices ∃ z, ∀ x ∈ I, x < z by
    obtain ⟨z,h⟩ := this
    exact ⟨z, fun hz => Nat.lt_irrefl _ (h z hz)⟩
  induction I with
  | nil => exact ⟨0, by simp⟩
  | cons x I ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨max (x+1) z, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := h y hy; omega

variable {b : Bool} {E : Matching} {R : Items} {a d k : Nat}

theorem conditioned_lower (nd : (items E R).Nodup) (pd : E.length ≤ d)
    (dn : d < (items E R).length) (alg : Conditioned b E R d k) :
    Lower.score (!b) (items E R).length d E.length ≤ k := by
  obtain ⟨t,leg,dep,id⟩ := alg
  let start : Lower.State := ⟨E,R,d,fun _ => true,!b⟩
  have hs : start.Sound (items E R) b :=
    ⟨fun _ h => h, nd, pd, dn,
      fun lock => ⟨by simpa [start] using lock, fun _ _ _ => rfl⟩⟩
  have h := Lower.State.lower hs leg (t := t)
    (fun f g hf hg => id f g ⟨hf.1,hf.2.1⟩ ⟨hg.1,hg.2.1⟩)
  exact Nat.le_trans h dep

/-- Ignore one additional item. On the remaining items the true count
is d or d-1. Their labels and the total determine the ignored label. -/
theorem interval_padding {z : Nat} (ad : a < d) (alg : Interval b E R a d k) :
    Conditioned b E (z::R) d k := by
  obtain ⟨t,leg,dep,id⟩ := alg
  have perm := items_pull E z R
  have sub : items E R ⊆ items E (z::R) :=
    fun _ h => perm.mem_iff.mpr (List.mem_cons_of_mem z h)
  refine ⟨t,leg.extend sub,dep,?_⟩
  intro f g hf hg he
  have get : ∀ w : Labels, weight (items E (z::R)) d w →
      (items E R).countP w + (if w z then 1 else 0) = d := by
    intro w hw
    rw [← List.countP_cons]
    exact (perm.countP_eq w).symm.trans hw
  have h := get f hf.1
  have h' := get g hg.1
  have agree := id f g ⟨by split at h <;> omega, by omega, hf.2⟩ ⟨by split at h' <;> omega, by omega, hg.2⟩ he
  have eq : (items E R).countP f = (items E R).countP g :=
    List.countP_congr fun i hi => by rw [agree i hi]
  have hz : f z = g z := by
    cases a : f z <;> cases b : g z <;> simp [a,b] at h h' ⊢ <;> omega
  exact Upper.agree_perm perm.symm (Upper.agree_cons hz agree)

theorem interval_lower (nd : (items E R).Nodup) (pd : E.length ≤ d)
    (dn : d ≤ (items E R).length) (ad : a < d) (alg : Interval b E R a d k) :
    Lower.score (!b) ((items E R).length + 1) d E.length ≤ k := by
  obtain ⟨z,hz⟩ := fresh (items E R)
  have p := items_pull E z R
  have h := conditioned_lower (p.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz,nd⟩))
    pd (by rw [p.length_eq,List.length_cons]; omega) (interval_padding ad alg)
  rwa [p.length_eq, List.length_cons] at h

theorem Upper.conditioned {loose : Bool} {S : Family}
    (nd : (items E R).Nodup) (pd : E.length ≤ d)
    (known : ∀ f, S f → Count loose (items E R) d f ∧ hit E f)
    (spare : b = false → 2*d < (items E R).length)
    (hk : Lower.score (!b) ((items E R).length + loose.toNat) d E.length ≤ k) :
    Solves (items E R) b (items E R) S k := by
  by_cases hd : d = 0
  · subst d
    exact agree_known (d := 0) (fun f hf => (known f hf).1.zero) (.inl rfl)
  have s : items E R ⊆ items E R := fun _ h => h
  cases b
  · have sz := spare rfl
    by_cases e : E.length = d
    · simp [Lower.score,e] at hk
      match R with
      | [] => simp [e] at sz
      | z::R => exact orient s nd known e (by omega)
    · apply opening (E := E) s nd known (by omega) pd sz
      simp only [Lower.score,e,if_false,Bool.not_false,if_true] at hk
      omega
  · have can : Readable (items E R) true (items E R) S :=
      fun i hi => ⟨i,⟨hi,hi,.inr rfl⟩, by simp [answer]⟩
    by_cases cheap : (items E R).length + loose.toNat ≤ k+1
    · cases loose
      · apply individual (d := d) can _ (by omega)
        exact fun f hf => Nat.le_antisymm (known f hf).1.1 ((known f hf).1.2 rfl)
      · apply readAll can
        rw [show true.toNat = 1 by rfl] at cheap; omega
    apply resolve s nd can known pd
    · by_cases e : E.length = d
      · simp [Lower.score,e] at hk; omega
      · simp only [Lower.score,e,if_false,Bool.not_true,Bool.false_eq_true,cost] at hk
        omega
    · by_cases e : E.length = d
      · exact .inl e
      · simp only [Lower.score,e,if_false,Bool.not_true,Bool.false_eq_true] at hk
        exact .inr (by omega)

/-- With an exact count, the matching score is attained in either model
in the stated range. -/
theorem conditioned_exact (nd : (items E R).Nodup) (pd : E.length ≤ d)
    (dn : d < (items E R).length) (spare : b = false → 2*d < (items E R).length) :
    Conditioned b E R d k ↔ Lower.score (!b) (items E R).length d E.length ≤ k :=
  ⟨conditioned_lower nd pd dn, fun hk =>
    Upper.conditioned (loose := false) nd pd
      (fun _ h => ⟨Upper.Count.exact h.1,h.2⟩) spare hk⟩

/-- With a nontrivial interval of possible counts, the size in the
score increases by exactly one. This also handles the promise "at most d". -/
theorem interval_exact (nd : (items E R).Nodup) (pd : E.length ≤ d)
    (dn : d ≤ (items E R).length) (ad : a < d)
    (spare : b = false → 2*d < (items E R).length) :
    Interval b E R a d k ↔ Lower.score (!b) ((items E R).length+1) d E.length ≤ k :=
  ⟨interval_lower nd pd dn ad, fun hk =>
    Upper.conditioned (loose := true) nd pd
      (fun _ h => ⟨⟨h.2.1,by simp⟩,h.2.2⟩) spare hk⟩

end PairTesting
