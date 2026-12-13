import PairTesting.Graph

/-!
Separation of clean sets by a decision tree. A line of possibilities
adds one unknown clean item from X to A. The grid allows a second possible
base B. A probe involving a vertex of X can be neutralized by discarding
that vertex. Otherwise it can distinguish only the two bases.
-/
namespace PairTesting.Graph

abbrev Pool := Items → Prop

def code (A : Items) : Labels := fun i => decide (i ∉ A)
def probe (x y : Nat) (A : Items) := answer x y (code A)

@[simp] theorem code_clean {A : Items} {x : Nat} : code A x = false ↔ x ∈ A := by
  simp [code]

@[simp] theorem probe_clean {x y : Nat} {A : Items} :
    probe x y A = false ↔ x ∈ A ∧ y ∈ A := by
  simp [probe,answer,Bool.or_eq_false_iff]

@[simp] theorem probe_bad {x y : Nat} {A : Items} :
    probe x y A = true ↔ ¬(x ∈ A ∧ y ∈ A) := by
  cases h : probe x y A <;> simp [← probe_clean,h]

theorem count_code {U I : Items} (nd : U.Nodup) (di : I.Nodup) (s : I ⊆ U) :
    U.countP (code I) = U.length-I.length := by
  have h := diff_card nd di s
  rw [List.countP_eq_length_filter]
  change (diff U I).length = U.length - I.length
  omega

def Separates (t : Tree) (S : Pool) : Prop :=
  ∀ A B, S A → S B → t.trace (code A) = t.trace (code B) → A ⊆ B

variable {x y g : Nat} {U A I X : Items} {S : Pool} {l r t : Tree} {a : Bool}

def path (l r : Tree) (a : Bool) := if a then r else l
def subpool (S : Pool) (x y : Nat) (a : Bool) : Pool := fun A => S A ∧ probe x y A = a

theorem shorter (l r : Tree) (x y : Nat) (a : Bool) :
    (path l r a).depth+1 ≤ (Tree.test x y l r).depth := by
  cases a <;> simp [path,Tree.depth] <;> omega

theorem valid_path (leg : (Tree.test x y l r).valid U false) (a : Bool) :
    (path l r a).valid U false := by
  cases a
  · exact leg.2.1
  · exact leg.2.2

theorem Separates.branch (sep : Separates (.test x y l r) S) (a : Bool) :
    Separates (path l r a) (subpool S x y a) := by
  intro I J hI hJ same
  apply sep _ _ hI.1 hJ.1
  have hi := hI.2
  have hj := hJ.2
  unfold probe at hi hj
  cases a <;> simpa [Tree.trace,hi,hj,path] using same

theorem Separates.restrict {T : Pool} (sep : Separates t S) (sub : ∀ I, T I → S I) :
    Separates t T :=
  fun I J hi hj => sep I J (sub I hi) (sub J hj)

theorem Separates.yes {T : Pool} (sep : Separates (.test x y l r) S)
    (sub : ∀ I, T I → S I) (bad : ∀ I, T I → ¬(x ∈ I ∧ y ∈ I)) :
    Separates r T :=
  (sep.branch true).restrict (fun I h => ⟨sub I h,probe_bad.mpr (bad I h)⟩)

theorem Separates.no {T : Pool} (sep : Separates (.test x y l r) S)
    (sub : ∀ I, T I → S I) (good : ∀ I, T I → x ∈ I ∧ y ∈ I) :
    Separates l T :=
  (sep.branch false).restrict (fun I h => ⟨sub I h,probe_clean.mpr (good I h)⟩)

private theorem out_select (hx : x ∉ X) (hy : y ∉ X) {v : Nat} (hv : v ∈ X) :
    probe x y (v::A) = probe x y A := by
  have nx : x ≠ v := fun e => hx (e ▸ hv)
  have ny : y ≠ v := fun e => hy (e ▸ hv)
  simp [probe,answer,code,nx,ny]

private theorem eliminate {z : Nat} (touch : z = x ∨ z = y) (miss : z ∉ A) :
    probe x y A = true := by
  apply probe_bad.mpr
  intro both
  exact miss (touch.elim (fun e => e ▸ both.1) (fun e => e ▸ both.2))

private theorem touched (x y : Nat) (X : Items) :
    (∃ z ∈ X, z = x ∨ z = y) ∨ (x ∉ X ∧ y ∉ X) := by
  by_cases hx : x ∈ X
  · exact .inl ⟨x,hx,.inl rfl⟩
  by_cases hy : y ∈ X
  · exact .inl ⟨y,hy,.inr rfl⟩
  exact .inr ⟨hx,hy⟩

theorem line (sep : Separates t S) (nd : X.Nodup)
    (out : ∀ v ∈ X, v ∉ A) (row : ∀ v ∈ X, S (v::A))
    {extra : Bool} (base : extra = true → S A) :
    X.length+extra.toNat ≤ t.depth+1 := by
  induction t generalizing S X with
  | done =>
    by_cases e : extra = true
    · have h : X ⊆ ([] : Items) := by
        intro v hv
        exact (out _ hv (sep _ _ (row v hv) (base e) rfl (by simp))).elim
      have := card nd h
      simp at this
      simp [this,Tree.depth,e]
    · have h : X.length ≤ 1 := by
        apply Classical.byContradiction
        intro neg
        obtain ⟨v,hv,w,hw,ne⟩ := two nd (by omega)
        have mem : v ∈ w::A := sep _ _ (row v hv) (row w hw) rfl (by simp)
        exact out _ hv ((List.mem_cons.mp mem).resolve_left ne)
      simp [Bool.eq_false_iff.mpr e,Tree.depth,h]
  | test x y l r il ir =>
    have go : ∀ a, ∀ Z : Items, Z.Nodup → (∀ v ∈ Z, v ∉ A) →
        (∀ v ∈ Z, subpool S x y a (v::A)) → (extra = true → subpool S x y a A) →
        Z.length+extra.toNat ≤ (path l r a).depth+1 := by
      intro a Z dz out' row' base'
      cases a
      · exact il (sep.branch false) dz out' row' base'
      · exact ir (sep.branch true) dz out' row' base'
    rcases touched x y X with ⟨z,hz,touch⟩ | ⟨hx,hy⟩
    · have bound := go true (X.erase z) (nd.erase z)
        (fun _ h => out _ (List.mem_of_mem_erase h))
        (by
          intro v hv
          obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hv
          exact ⟨row v mem, eliminate touch (by simp [Ne.symm ne,out z hz])⟩)
        (fun h => ⟨base h,eliminate touch (out z hz)⟩)
      rw [List.length_erase_of_mem hz] at bound
      have := shorter l r x y true
      omega
    · have bound := go (probe x y A) X nd out
        (fun _ h => ⟨row _ h,out_select hx hy h⟩) (fun h => ⟨base h,rfl⟩)
      have := shorter l r x y (probe x y A)
      omega

theorem grid {B : Items} {w : Nat} (sep : Separates t S) (nd : X.Nodup)
    (out : ∀ v ∈ X, v ∉ A ∧ v ∉ B)
    (row : ∀ v ∈ X, S (v::A) ∧ S (v::B)) (wa : w ∈ A) (wb : w ∉ B) :
    X.length ≤ t.depth := by
  induction t generalizing S X with
  | done =>
    by_cases e : X.length = 0
    · omega
    match X with
    | [] => simp at e
    | v::X =>
      have h := row v (by simp)
      have a : w ∈ v::B := sep _ _ h.1 h.2 rfl (by simp [wa])
      have eq := (List.mem_cons.mp a).resolve_right wb
      exact ((out v (by simp)).1 (eq ▸ wa)).elim
  | test x y l r il ir =>
    have go : ∀ a, ∀ Z : Items, Z.Nodup → (∀ v ∈ Z, v ∉ A ∧ v ∉ B) →
        (∀ v ∈ Z, subpool S x y a (v::A) ∧ subpool S x y a (v::B)) →
        Z.length ≤ (path l r a).depth := by
      intro a Z dz out' row'
      cases a
      · exact il (sep.branch false) dz out' row'
      · exact ir (sep.branch true) dz out' row'
    rcases touched x y X with ⟨z,hz,touch⟩ | ⟨hx,hy⟩
    · have bound := go true (X.erase z) (nd.erase z)
        (fun _ h => out _ (List.mem_of_mem_erase h))
        (by
          intro v hv
          obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hv
          have off := out z hz
          exact ⟨⟨(row v mem).1, eliminate touch (by simp [Ne.symm ne,off.1])⟩,
            ⟨(row v mem).2,eliminate touch (by simp [Ne.symm ne,off.2])⟩⟩)
      rw [List.length_erase_of_mem hz] at bound
      have := shorter l r x y true
      omega
    · have := shorter l r x y (probe x y A)
      by_cases h : probe x y A = probe x y B
      · have bound := go (probe x y A) X nd out
          (fun _ hv => ⟨⟨(row _ hv).1,out_select hx hy hv⟩,
            ⟨(row _ hv).2,(out_select hx hy hv).trans h.symm⟩⟩)
        omega
      · have bound := line (sep.branch (probe x y A)) nd (A := A)
          (fun _ hv => (out _ hv).1) (fun _ hv => ⟨(row _ hv).1,out_select hx hy hv⟩)
          (extra := false) (by simp)
        omega

end PairTesting.Graph
