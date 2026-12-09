"""Generate a comparison tree for the nine-slot instance, and check every input."""
from functools import cache
from itertools import combinations
from pathlib import Path

inputs=[]
ranks=[]
for g in range(9):
    old=list(range(20));old.insert(6+g,20)
    for u in range(22):
        middle=old.copy();middle.insert(u,21)
        for v in range(23):
            seq=middle.copy();seq.insert(v,22)
            inputs.append((g,u,v))
            ranks.append({x:i for i,x in enumerate(seq)})
full=(1<<len(inputs))-1
questions=[]
for x,y in combinations(range(23),2):
    mask=sum(1<<i for i,r in enumerate(ranks) if r[x]<r[y])
    if mask not in (0,full):questions.append((x,y,mask))

@cache
def tree(candidates,h):
    n=candidates.bit_count()
    if n==1:return candidates.bit_length()-1
    if n>1<<h:return None
    choices=[]
    for x,y,mask in questions:
        left=candidates&mask;right=candidates^left
        bigger=max(left.bit_count(),right.bit_count())
        if left and right and bigger<=1<<(h-1):choices.append((bigger,x,y,left,right))
    for _,x,y,left,right in sorted(choices):
        if left.bit_count()>=right.bit_count():
            a=tree(left,h-1)
            if a is None:continue
            b=tree(right,h-1)
        else:
            b=tree(right,h-1)
            if b is None:continue
            a=tree(left,h-1)
        if a is not None and b is not None:return (x,y,a,b)

root=tree(full,13)
assert root is not None and len(inputs)==4554
from collections import Counter
depths=Counter()
for i,r in enumerate(ranks):
    node=root;count=0
    while not isinstance(node,int):
        x,y,a,b=node;node=a if r[x]<r[y] else b;count+=1
    assert node==i and count<=13
    depths[count]+=1
print("leaves by depth",sorted(depths.items()),"root",root[:2])

project=Path(__file__).resolve().parents[1] / 'lean'
out=['''import Std

namespace LocalSorting23
set_option maxHeartbeats 0
set_option maxRecDepth 16000

/-- The 20 chain labels are 0 through 19. Insert labels 20, 21, then 22. -/
def word (g : Fin 9) (u : Fin 22) (v : Fin 23) : List Nat :=
  (((List.range 20).insertIdx (6 + g.val) 20).insertIdx u.val 21).insertIdx v.val 22

inductive Plan where
  | leaf (answer : Nat)
  | ask (x y : Fin 23) (yes no : Plan)

def run (less : Fin 23 → Fin 23 → Bool) : Plan → Nat
  | .leaf id => id
  | .ask x y a b => if less x y then run less a else run less b

def height : Plan → Nat
  | .leaf _ => 0
  | .ask _ _ a b => 1 + max (height a) (height b)

def code (g : Fin 9) (u : Fin 22) (v : Fin 23) := (g.val * 22 + u.val) * 23 + v.val

/-- The outcome is a pair comparison in the actual 23-label input word. -/
def observes (w : List Nat) (x y : Fin 23) : Bool := decide (w.idxOf x.val < w.idxOf y.val)
''']
serial=0
def emit(node,depth):
    global serial
    if isinstance(node,int):return f'(.leaf {node})'
    x,y,a,b=node
    a=emit(a,depth+1);b=emit(b,depth+1)
    expr=f'(.ask {x} {y} {a} {b})'
    if depth in (0,3,6,9):
        name='strategy' if depth==0 else f'part{serial}'
        serial+=1;out.append(f'def {name} : Plan := {expr}\n');return name
    return expr
emit(root,0)
out.append('''
theorem depth_verified : height strategy = 13 := by decide

def rightAnswer (g : Fin 9) (u : Fin 22) (v : Fin 23) : Prop :=
  run (observes (word g u v)) strategy = code g u v

instance (g : Fin 9) (u : Fin 22) (v : Fin 23) : Decidable (rightAnswer g u v) :=
  inferInstanceAs (Decidable (run (observes (word g u v)) strategy = code g u v))
''')
# Split the finite universally quantified check into small independently kernel-checked lemmas.
for g in range(9):
    for u in range(22):
        out.append(f'theorem row_{g}_{u} : ∀ v : Fin 23, rightAnswer {g} {u} v := by decide\n')
    # Match Nat literals as Fin patterns; exhaustiveness follows from the bound.
    out.append(f'theorem group_{g} (u : Fin 22) : ∀ v : Fin 23, rightAnswer {g} u v :=\n  match u with\n'+''.join(f'  | {u} => row_{g}_{u}\n' for u in range(22)) + '  | ⟨n+22,h⟩ => by omega\n')
out.append('theorem recovers_every_input (g : Fin 9) (u : Fin 22) (v : Fin 23) : rightAnswer g u v :=\n  match g with\n'+''.join(f'  | {g} => group_{g} u v\n' for g in range(9)) + '  | ⟨n+9,h⟩ => by omega\n')
out.append('theorem thirteen_needed_by_counting : 2^12 < 9*22*23 := by decide\n#print axioms depth_verified\n#print axioms recovers_every_input\nend LocalSorting23\n')
(project/'Sorting23'/'LocalTree.lean').write_text('\n'.join(out))
