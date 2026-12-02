import OddPass

open OddPass
namespace Review

/-- Under the legal-removal convention and a > 1, the proposed start a*M+1
is still a heap of value 2. The mex of its larger neighbors is zero. -/
theorem legalConventionAtProposedStart (R : Rule) {a M : Nat}
    (ha : 1 < a) (hM : IsLargest R M) :
    rawValue R a false (a*M+1) = 2 ∧
    IsMex (RawUp R a (rawValue R a false) (a*M+1)) 0 := by
  have hf := formula_fiber R (r := 1) ha false
  have hv := congrFun hf M
  change rawValue R a false (a*M+1) = marked R M at hv
  constructor
  · exact hv.trans ((recover_rule R M).2 hM.1)
  · rw [up_fiber R a 1 (rawValue R a false) M, hf]
    change IsMex (Up R (marked R) M) 0
    constructor
    · rintro ⟨s, hs, hv0⟩
      have hoM := R.odd_mem hM.1
      have hos := R.odd_mem hs
      have hp : M+s ≠ 0 := by omega
      have he : (M+s)%2=0 := by omega
      simp [marked, hp, he] at hv0
    · omega

/-- Experimental cross-check computed directly from the legal moves.
The independent tabulator below never calls a value formula from OddPass. -/
def firstMissing (values : List Nat) : Nat :=
  ((List.range (values.length+1)).find? (fun j => !(values.contains j))).getD (values.length+1)

structure Observed where
  ordinary : Nat
  withPass : Nat
  removals : List Nat
  downMex : Nat
  larger : List Nat
  upMex : Nat
deriving DecidableEq, Repr

def tabulate (moves : List Nat) (positive : Bool) (last : Nat) : List (Nat × Nat) :=
  let advance (history : List (Nat × Nat)) (x : Nat) :=
    let options := moves.filterMap fun s => if s=0 then none else history[s-1]?
    let g := firstMissing (options.map Prod.fst)
    let hs := options.map Prod.snd
    let legal := if positive then x != 0 else !options.isEmpty
    let h := firstMissing (if legal then g :: hs else hs)
    (g,h) :: history
  ((List.range (last+1)).foldl advance []).reverse

def observe (moves : List Nat) (positive : Bool) (x : Nat) : Option Observed := do
  let table := tabulate moves positive (x + moves.foldl max 0)
  let val ← table[x]?
  let legal := moves.filter (fun s => decide (0<s ∧ s≤x))
  let down ← legal.mapM (fun s => (table[x-s]?).map Prod.snd)
  let up ← moves.mapM (fun s => (table[x+s]?).map Prod.snd)
  return ⟨val.1, val.2, down, firstMissing down, up, firstMissing up⟩

theorem witness6 : observe [1,3,5] true 6 = some ⟨0,1,[2,2,2],0,[0,0,0],1⟩ := by decide
theorem witness10 : observe [1,5,9] true 10 = some ⟨0,1,[2,2,2],0,[0,0,0],1⟩ := by decide
theorem positive19 : observe [2,14,18] true 19 = some ⟨1,0,[1,1,1],0,[1,1,1],0⟩ := by decide
theorem legal19 : observe [2,14,18] false 19 = some ⟨1,2,[1,1,0],2,[1,1,1],0⟩ := by decide

#print axioms legalConventionAtProposedStart
#print axioms witness6
#print axioms witness10
#print axioms positive19
#print axioms legal19
end Review
