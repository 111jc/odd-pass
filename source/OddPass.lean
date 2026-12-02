import Std

/-!
One-pass odd subtraction games. Manuscript author: 梁家聪 (Jiacong Liang).
The move predicate need not have finite support. Each heap has finitely many
smaller heaps. All game values below are specified by the actual option sets.
-/
namespace OddPass

structure Rule where
  has : Nat → Bool
  unit_mem : has 1 = true
  odd_mem : ∀ {s}, has s = true → s % 2 = 1

def IsMex (A : Nat → Prop) (v : Nat) : Prop :=
  ¬ A v ∧ ∀ i, i < v → A i

private theorem mex_zero {A : Nat → Prop} (h : ¬ A 0) : IsMex A 0 :=
  ⟨h, by omega⟩

private theorem mex_one {A : Nat → Prop} (h0 : A 0) (h1 : ¬ A 1) : IsMex A 1 :=
  ⟨h1, by
    intro i hi
    have he : i = 0 := by omega
    exact he ▸ h0⟩

private theorem mex_two {A : Nat → Prop} (h0 : A 0) (h1 : A 1) (h2 : ¬ A 2) :
    IsMex A 2 := by
  refine ⟨h2, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> assumption

private theorem mex_unique {A : Nat → Prop} {u v : Nat} (h : IsMex A u)
    (h' : IsMex A v) : u = v := by
  by_cases hu : u < v
  · exact False.elim (h.1 (h'.2 _ hu))
  by_cases hv : v < u
  · exact False.elim (h'.1 (h.2 _ hv))
  omega

def Down (R : Rule) (f : Nat → Nat) (x j : Nat) : Prop :=
  ∃ t s, R.has s = true ∧ t + s = x ∧ f t = j

def Up (R : Rule) (f : Nat → Nat) (x j : Nat) : Prop :=
  ∃ s, R.has s = true ∧ f (x + s) = j

def WithPass (R : Rule) (live : Bool) (g h : Nat → Nat) (x j : Nat) : Prop :=
  Down R h x j ∨ ((x ≠ 0 ∨ live = true) ∧ g x = j)

def Solves (R : Rule) (live : Bool) (g h : Nat → Nat) : Prop :=
  (∀ x, IsMex (Down R g x) (g x)) ∧
  (∀ x, IsMex (WithPass R live g h x) (h x))

def plain (x : Nat) : Nat := x % 2
def flip (x : Nat) : Nat := 1 - x % 2

/-- The residue whose physical origin is terminal. -/
def marked (R : Rule) (x : Nat) : Nat :=
  if x = 0 then 0 else if x % 2 = 0 then 1 else if R.has x then 2 else 0

/-- The flag says whether a pass is legal at this residue's origin. -/
def passValue (R : Rule) (live : Bool) (x : Nat) : Nat :=
  if live then flip x else marked R x

private theorem odd_value (R : Rule) {x : Nat} (hx : x % 2 = 1) :
    marked R x = if R.has x then 2 else 0 := by
  have h : x ≠ 0 := by omega
  simp [marked, h, hx]

private theorem even_value (R : Rule) {x : Nat} (hp : 0 < x) (hx : x % 2 = 0) :
    marked R x = 1 := by simp [marked, Nat.ne_of_gt hp, hx]

private theorem plain_mex (R : Rule) (x : Nat) : IsMex (Down R plain x) (plain x) := by
  by_cases h : x % 2 = 0
  · rw [show plain x = 0 from h]
    apply mex_zero
    rintro ⟨t, s, hs, he, hv⟩
    have := R.odd_mem hs
    unfold plain at hv
    omega
  · have hx : plain x = 1 := by unfold plain; omega
    rw [hx]
    apply mex_one
    · exact ⟨x-1, 1, R.unit_mem, by omega, by unfold plain; omega⟩
    · rintro ⟨t, s, hs, he, hv⟩
      have := R.odd_mem hs
      unfold plain at hv
      omega

theorem plain_reverse (R : Rule) (x : Nat) : IsMex (Up R plain x) (plain x) := by
  by_cases h : x % 2 = 0
  · rw [show plain x = 0 from h]
    apply mex_zero
    rintro ⟨s, hs, hv⟩
    have := R.odd_mem hs
    unfold plain at hv
    omega
  · rw [show plain x = 1 by unfold plain; omega]
    apply mex_one
    · exact ⟨1, R.unit_mem, by unfold plain; omega⟩
    · rintro ⟨s, hs, hv⟩
      have := R.odd_mem hs
      unfold plain at hv
      omega

private theorem marked_mex (R : Rule) (x : Nat) :
    IsMex (WithPass R false plain (marked R) x) (marked R x) := by
  by_cases hz : x = 0
  · subst x
    rw [show marked R 0 = 0 by simp [marked]]
    apply mex_zero
    rintro (⟨t, s, hs, he, hv⟩ | ⟨hp, _⟩)
    · have := R.odd_mem hs
      omega
    · simp at hp
  by_cases hx : x % 2 = 0
  · rw [even_value R (by omega) hx]
    apply mex_one
    · exact Or.inr ⟨Or.inl hz, hx⟩
    · rintro (⟨t, s, hs, he, hv⟩ | ⟨_, hv⟩)
      · have := R.odd_mem hs
        rw [odd_value R (by omega)] at hv
        split at hv <;> omega
      · exact (by unfold plain at hv; omega)
  have hx' : x % 2 = 1 := by omega
  rw [odd_value R hx']
  cases hm : R.has x with
  | true =>
    simp only [if_true, Bool.true_eq]
    apply mex_two
    · exact Or.inl ⟨0, x, hm, by omega, by simp [marked]⟩
    · exact Or.inr ⟨Or.inl hz, hx'⟩
    · rintro (⟨t, s, hs, he, hv⟩ | ⟨_, hv⟩)
      · have := R.odd_mem hs
        by_cases ht : t = 0
        · simp [marked, ht] at hv
        · rw [even_value R (by omega) (by omega)] at hv
          omega
      · unfold plain at hv
        omega
  | false =>
    apply mex_zero
    rintro (⟨t, s, hs, he, hv⟩ | ⟨_, hv⟩)
    · have := R.odd_mem hs
      have ht : 0 < t := by
        by_cases h : t = 0
        · have heq : s = x := by omega
          simp_all
        · omega
      rw [even_value R ht (by omega)] at hv
      omega
    · unfold plain at hv
      omega

private theorem flip_mex (R : Rule) (x : Nat) :
    IsMex (WithPass R true plain flip x) (flip x) := by
  by_cases hx : x % 2 = 0
  · rw [show flip x = 1 by simp [flip, hx]]
    apply mex_one
    · exact Or.inr ⟨Or.inr rfl, hx⟩
    · rintro (⟨t, s, hs, he, hv⟩ | ⟨_, hv⟩)
      · have := R.odd_mem hs
        unfold flip at hv
        omega
      · unfold plain at hv
        omega
  · rw [show flip x = 0 by unfold flip; omega]
    apply mex_zero
    rintro (⟨t, s, hs, he, hv⟩ | ⟨_, hv⟩)
    · have := R.odd_mem hs
      unfold flip at hv
      omega
    · unfold plain at hv
      omega

theorem formula_solves (R : Rule) (live : Bool) :
    Solves R live plain (passValue R live) := by
  refine ⟨plain_mex R, ?_⟩
  cases live
  · exact marked_mex R
  · exact flip_mex R

private theorem down_congr (R : Rule) {f g : Nat → Nat} {x : Nat}
    (ih : ∀ t, t < x → f t = g t) :
    Down R f x = Down R g x := by
  funext j
  apply propext
  constructor <;> rintro ⟨t, s, hs, he, hv⟩
  · have := R.odd_mem hs
    exact ⟨t, s, hs, he, (ih t (by omega)).symm.trans hv⟩
  · have := R.odd_mem hs
    exact ⟨t, s, hs, he, (ih t (by omega)).trans hv⟩

theorem solution_unique (R : Rule) (live : Bool) {g h : Nat → Nat}
    (rec : Solves R live g h) (x : Nat) :
    g x = plain x ∧ h x = passValue R live x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have ref := formula_solves R live
    have dg := down_congr R (fun t ht => (ih t ht).1)
    have dh := down_congr R (fun t ht => (ih t ht).2)
    have gx := rec.1 x
    rw [dg] at gx
    have eg := mex_unique gx (ref.1 x)
    have hx := rec.2 x
    unfold WithPass at hx
    rw [dh, eg] at hx
    exact ⟨eg, mex_unique hx (ref.2 x)⟩

/-- Closure of the legal prefix under reflection in x/2. -/
def Reflected (R : Rule) (x : Nat) : Prop :=
  ∀ s, R.has s = true → s < x → R.has (x-s) = true

/-- A literal palindrome test on the first k odd move indicators. -/
def PalPrefix (R : Rule) (k : Nat) : Prop :=
  ∀ i, i < k → R.has (2*i+1) = R.has (2*(k-1-i)+1)

theorem reflection_iff_palindrome (R : Rule) (k : Nat) :
    Reflected R (2*k) ↔ PalPrefix R k := by
  constructor
  · intro h i hi
    have he : 2*k - (2*i+1) = 2*(k-1-i)+1 := by omega
    have he' : 2*k - (2*(k-1-i)+1) = 2*i+1 := by omega
    cases h1 : R.has (2*i+1) <;> cases h2 : R.has (2*(k-1-i)+1) <;> try rfl
    · have ht := h _ h2 (by omega)
      simp_all
    · have ht := h _ h1 (by omega)
      simp_all
  · intro h s hs hlt
    have ho := R.odd_mem hs
    have hi : s/2 < k := by omega
    have hj : 2*(s/2)+1 = s := by omega
    have hr : 2*(k-1-s/2)+1 = 2*k-s := by omega
    simpa [hj, hr, hs] using (h (s/2) hi).symm

theorem even_omit_iff (R : Rule) {x : Nat} (hp : 0 < x) (he : x % 2 = 0) :
    ¬ IsMex (Down R (marked R) x) (marked R x) ↔ Reflected R x := by
  rw [even_value R hp he]
  have no_one : ¬ Down R (marked R) x 1 := by
    rintro ⟨t, s, hs, eqn, hv⟩
    have := R.odd_mem hs
    rw [odd_value R (by omega)] at hv
    split at hv <;> omega
  constructor
  · intro bad s hs hlt
    cases hm : R.has (x-s) with
    | true => rfl
    | false =>
      apply False.elim
      apply bad
      apply mex_one _ no_one
      have ho := R.odd_mem hs
      refine ⟨x-s, s, hs, by omega, ?_⟩
      simp [odd_value R (show (x-s)%2=1 by omega), hm]
  · intro h mex
    obtain ⟨t, s, hs, eqn, hv⟩ := mex.2 0 (by decide)
    have ho := R.odd_mem hs
    have hm := h s hs (by omega)
    have ht : x-s=t := by omega
    rw [ht] at hm
    simp [odd_value R (show t%2=1 by omega), hm] at hv

theorem odd_omit_iff (R : Rule) {x : Nat} (hx : x % 2 = 1) :
    ¬ IsMex (Down R (marked R) x) (marked R x) ↔ x = 1 := by
  constructor
  · intro bad
    by_cases h1 : x = 1
    · exact h1
    apply False.elim
    apply bad
    rw [odd_value R hx]
    cases hs : R.has x with
    | false =>
      apply mex_zero
      rintro ⟨t, s, hm, eqn, hv⟩
      have := R.odd_mem hm
      by_cases ht : t = 0
      · have : s = x := by omega
        simp_all
      · rw [even_value R (by omega) (by omega)] at hv
        omega
    | true =>
      apply mex_two
      · exact ⟨0, x, hs, by omega, by simp [marked]⟩
      · exact ⟨x-1, 1, R.unit_mem, by omega, even_value R (by omega) (by omega)⟩
      · rintro ⟨t, s, hm, eqn, hv⟩
        have := R.odd_mem hm
        by_cases ht : t = 0
        · simp [ht, marked] at hv
        · rw [even_value R (by omega) (by omega)] at hv
          omega
  · rintro rfl mex
    have h2 : marked R 1 = 2 := by simp [marked, R.unit_mem]
    rw [h2] at mex
    obtain ⟨t,s,hm,eqn,hv⟩ := mex.2 1 (by decide)
    have := R.odd_mem hm
    have ht : t = 0 := by omega
    simp [ht, marked] at hv

theorem omit_exact (R : Rule) (x : Nat) :
    ¬ IsMex (Down R (marked R) x) (marked R x) ↔
      x = 1 ∨ ∃ k, 0 < k ∧ x = 2*k ∧ PalPrefix R k := by
  by_cases hz : x = 0
  · subst x
    have h : IsMex (Down R (marked R) 0) (marked R 0) := by
      apply mex_zero
      rintro ⟨t,s,hs,eqn,_⟩
      have := R.odd_mem hs
      omega
    constructor
    · exact fun bad => False.elim (bad h)
    · rintro (hf | ⟨k, hk, eqn, _⟩) <;> omega
  by_cases he : x % 2 = 0
  · rw [even_omit_iff R (by omega) he]
    constructor
    · intro h
      have eqn : x = 2*(x/2) := by omega
      exact Or.inr ⟨x/2, by omega, eqn, (reflection_iff_palindrome R _).1 (eqn ▸ h)⟩
    · rintro (h | ⟨k, _, rfl, pal⟩)
      · omega
      · exact (reflection_iff_palindrome R _).2 pal
  · rw [odd_omit_iff R (by omega)]
    constructor
    · exact Or.inl
    · rintro (h | ⟨k, _, eqn, _⟩)
      · exact h
      · omega

def IsLargest (R : Rule) (M : Nat) : Prop :=
  R.has M = true ∧ ∀ s, R.has s = true → s ≤ M

theorem reverse_exact (R : Rule) {M : Nat} (hM : IsLargest R M) (x : Nat) :
    ¬ IsMex (Up R (marked R) x) (marked R x) ↔ R.has x = true := by
  by_cases hx : x % 2 = 1
  · rw [odd_value R hx]
    have all_one : ∀ s, R.has s = true → marked R (x+s) = 1 := by
      intro s hs
      have := R.odd_mem hs
      exact even_value R (by omega) (by omega)
    cases hs : R.has x with
    | true =>
      constructor
      · intro; rfl
      · intro _ mex
        obtain ⟨s, hm, hv⟩ := mex.2 0 (by decide)
        rw [all_one s hm] at hv
        omega
    | false =>
      have ok : IsMex (Up R (marked R) x) 0 := by
        apply mex_zero
        rintro ⟨s, hm, hv⟩
        rw [all_one s hm] at hv
        omega
      simp [ok]
  · have hmem : R.has x = false := by
      cases hm : R.has x with
      | false => rfl
      | true => exact False.elim (hx (R.odd_mem hm))
    have ok : IsMex (Up R (marked R) x) (marked R x) := by
      by_cases hz : x = 0
      · subst x
        apply mex_zero
        rintro ⟨s, hs, hv⟩
        simp [odd_value R (R.odd_mem hs), hs] at hv
      · rw [even_value R (by omega) (by omega)]
        apply mex_one
        · have hm : R.has (x+M) = false := by
            cases hm : R.has (x+M) with
            | false => rfl
            | true =>
              have := hM.2 _ hm
              omega
          have ho := R.odd_mem hM.1
          exact ⟨M, hM.1, by simp [odd_value R (show (x+M)%2=1 by omega), hm]⟩
        · rintro ⟨s, hs, hv⟩
          have := R.odd_mem hs
          rw [odd_value R (by omega)] at hv
          split at hv <;> omega
    simp [ok, hmem]

theorem flip_omit_iff (R : Rule) (x : Nat) :
    ¬ IsMex (Down R flip x) (flip x) ↔ x = 0 := by
  by_cases hz : x = 0
  · subst x
    refine ⟨fun _ => rfl, ?_⟩
    intro _ h
    obtain ⟨t,s,hs,he,_⟩ := h.2 0 (by decide)
    have := R.odd_mem hs
    omega
  have ok : IsMex (Down R flip x) (flip x) := by
    by_cases hx : x%2 = 0
    · rw [show flip x = 1 by simp [flip, hx]]
      apply mex_one
      · exact ⟨x-1,1,R.unit_mem,by omega,by unfold flip; omega⟩
      · rintro ⟨t,s,hs,he,hv⟩
        have := R.odd_mem hs
        unfold flip at hv
        omega
    · rw [show flip x = 0 by unfold flip; omega]
      apply mex_zero
      rintro ⟨t,s,hs,he,hv⟩
      have := R.odd_mem hs
      unfold flip at hv
      omega
  simp [hz, ok]

theorem flip_reverse (R : Rule) (x : Nat) : IsMex (Up R flip x) (flip x) := by
  by_cases hx : x%2 = 0
  · rw [show flip x = 1 by simp [flip, hx]]
    apply mex_one
    · exact ⟨1,R.unit_mem,by unfold flip; omega⟩
    · rintro ⟨s,hs,hv⟩
      have := R.odd_mem hs
      unfold flip at hv
      omega
  · rw [show flip x = 0 by unfold flip; omega]
    apply mex_zero
    rintro ⟨s,hs,hv⟩
    have := R.odd_mem hs
    unfold flip at hv
    omega

theorem recover_rule (R : Rule) (s : Nat) : marked R s = 2 ↔ R.has s = true := by
  by_cases h : s%2 = 1
  · rw [odd_value R h]
    cases R.has s <;> decide
  · have hb : R.has s = false := by
      cases he : R.has s with
      | false => rfl
      | true => exact False.elim (h (R.odd_mem he))
    rw [hb]
    by_cases hz : s = 0 <;> simp [marked, hz, show s%2=0 by omega]

/-- Encode any binary word on the odd heap sizes, including infinite words. -/
def encodedRule (bits : Nat → Bool) (hb : bits 0 = true) : Rule where
  has s := decide (s%2=1) && bits (s/2)
  unit_mem := by simpa using hb
  odd_mem := by
    intro s h
    by_cases he : s%2=1
    · exact he
    · simp [he] at h

theorem binary_trace (bits : Nat → Bool) (hb : bits 0 = true) (j : Nat) :
    marked (encodedRule bits hb) (2*j+1) = (if bits j then 2 else 0) := by
  have ho : (2*j+1)%2 = 1 := by omega
  simp [odd_value _ ho, encodedRule, ho, show (2*j+1)/2=j by omega]

theorem value_bound (R : Rule) (live : Bool) (x : Nat) : passValue R live x ≤ 2 := by
  cases live
  · simp only [passValue, Bool.false_eq_true, if_false, marked]
    split <;> try omega
    split <;> try omega
    split <;> omega
  · simp [passValue, flip]
    omega

def Good (R : Rule) (f : Nat → Nat) (x : Nat) : Prop :=
  IsMex (Down R f x) (f x) ∧ IsMex (Up R f x) (f x)

/-- At the first even heap after the largest move, the whole word is tested. -/
theorem boundary_iff (R : Rule) {M : Nat} (hM : IsLargest R M) :
    ¬ Good R (marked R) (M+1) ↔ Reflected R (M+1) := by
  have ho := R.odd_mem hM.1
  have hr : IsMex (Up R (marked R) (M+1)) (marked R (M+1)) := by
    apply Classical.byContradiction
    intro h
    have := hM.2 _ ((reverse_exact R hM _).1 h)
    omega
  simp only [Good, hr, and_true]
  exact even_omit_iff R (by omega) (by omega)

theorem beyond_boundary (R : Rule) {M : Nat} (hM : IsLargest R M) {x : Nat}
    (hx : M+1 < x) : Good R (marked R) x := by
  have ho := R.odd_mem hM.1
  constructor <;> apply Classical.byContradiction <;> intro h
  · by_cases he : x%2 = 0
    · have h' := (even_omit_iff R (by omega) he).1 h 1 R.unit_mem (by omega)
      have := hM.2 _ h'
      omega
    · have := (odd_omit_iff R (by omega)).1 h
      omega
  · have := hM.2 _ ((reverse_exact R hM x).1 h)
    omega

theorem at_largest (R : Rule) {M : Nat} (hM : IsLargest R M) :
    ¬ Good R (marked R) M :=
  fun h => (reverse_exact R hM M).2 hM.1 h.2

theorem flip_good (R : Rule) {x : Nat} (hx : x ≠ 0) : Good R flip x := by
  refine ⟨?_, flip_reverse R x⟩
  exact Classical.byContradiction (fun h => hx ((flip_omit_iff R x).1 h))

theorem marked_tail (R : Rule) {M : Nat} (hM : IsLargest R M) {x : Nat}
    (hx : M < x) : marked R x = flip x := by
  have hm : R.has x = false := by
    cases ht : R.has x with
    | false => rfl
    | true => have := hM.2 x ht; omega
  by_cases he : x%2 = 0
  · simp [marked, flip, he, show x≠0 by omega]
  · simp [marked, flip, he, hm, show x≠0 by omega, show x%2=1 by omega]

/-- Options and rules for the actual heap with move sizes a*s. -/
def RawDown (R : Rule) (a : Nat) (f : Nat → Nat) (x j : Nat) : Prop :=
  ∃ t s, R.has s = true ∧ t+a*s=x ∧ f t=j

def RawUp (R : Rule) (a : Nat) (f : Nat → Nat) (x j : Nat) : Prop :=
  ∃ s, R.has s = true ∧ f (x+a*s)=j

def CanPass (positiveHeap : Bool) (a x : Nat) : Prop :=
  if positiveHeap then 0 < x else a ≤ x

def RawSolves (R : Rule) (a : Nat) (positiveHeap : Bool) (g h : Nat → Nat) : Prop :=
  (∀ x, IsMex (RawDown R a g x) (g x)) ∧
  (∀ x, IsMex (fun j => RawDown R a h x j ∨ (CanPass positiveHeap a x ∧ g x=j)) (h x))

def fiber (a r : Nat) (f : Nat → Nat) (q : Nat) := f (a*q+r)
def liveAt (positiveHeap : Bool) (r : Nat) := positiveHeap && decide (0<r)

theorem down_fiber (R : Rule) {a r : Nat} (hr : r<a) (f : Nat → Nat) (q : Nat) :
    RawDown R a f (a*q+r) = Down R (fiber a r f) q := by
  funext j
  apply propext
  constructor
  · rintro ⟨t,s,hs,he,hv⟩
    have hle : s ≤ q := by
      by_cases h : s ≤ q
      · exact h
      · have hm := Nat.mul_le_mul_left a (show q+1 ≤ s by omega)
        rw [Nat.mul_succ] at hm
        omega
    have hm : a*(q-s) + a*s = a*q := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    exact ⟨q-s,s,hs,by omega,by unfold fiber; rwa [show a*(q-s)+r=t by omega]⟩
  · rintro ⟨t,s,hs,he,hv⟩
    refine ⟨a*t+r,s,hs,?_,hv⟩
    rw [← he, Nat.mul_add]
    omega

theorem up_fiber (R : Rule) (a r : Nat) (f : Nat → Nat) (q : Nat) :
    RawUp R a f (a*q+r) = Up R (fiber a r f) q := by
  funext j
  apply propext
  simp only [RawUp, Up, fiber, Nat.mul_add, Nat.add_right_comm]

private theorem pass_fiber (b : Bool) {a r : Nat} (hr : r<a) (q : Nat) :
    CanPass b a (a*q+r) ↔ q ≠ 0 ∨ liveAt b r = true := by
  cases q with
  | zero => cases b <;> simp [CanPass, liveAt] <;> omega
  | succ q => cases b <;> simp [CanPass, liveAt, Nat.mul_succ] <;> omega

theorem rules_by_residue (R : Rule) {a : Nat} (ha : 0<a) (b : Bool) (g h : Nat → Nat) :
    RawSolves R a b g h ↔ ∀ r, r<a → Solves R (liveAt b r) (fiber a r g) (fiber a r h) := by
  constructor
  · rintro ⟨hg, hh⟩ r hr
    constructor <;> intro q
    · simpa only [down_fiber R hr, fiber] using hg (a*q+r)
    · simpa only [down_fiber R hr, pass_fiber b hr, WithPass, fiber] using hh (a*q+r)
  · intro hy
    have allq (q r : Nat) (hr : r<a) := hy r hr
    constructor <;> intro x
    · have hq := (allq (x/a) (x%a) (Nat.mod_lt x ha)).1 (x/a)
      rw [← Nat.div_add_mod x a, down_fiber R (Nat.mod_lt x ha)]
      exact hq
    · have hq := (allq (x/a) (x%a) (Nat.mod_lt x ha)).2 (x/a)
      rw [← Nat.div_add_mod x a]
      simpa only [down_fiber R (Nat.mod_lt x ha), pass_fiber b (Nat.mod_lt x ha), WithPass,
        fiber] using hq

def rawPlain (a x : Nat) := plain (x/a)
def rawValue (R : Rule) (a : Nat) (b : Bool) (x : Nat) :=
  passValue R (liveAt b (x%a)) (x/a)

private theorem quot_coord {a r : Nat} (hr : r<a) (q : Nat) : (a*q+r)/a=q := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0<a), Nat.div_eq_of_lt hr]
  simp

private theorem rem_coord {a r : Nat} (hr : r<a) (q : Nat) : (a*q+r)%a=r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem formula_fiber (R : Rule) {a r : Nat} (hr : r<a) (b : Bool) :
    fiber a r (rawValue R a b) = passValue R (liveAt b r) := by
  funext q
  simp only [fiber, rawValue, quot_coord hr, rem_coord hr]

theorem physical_plain_reverse (R : Rule) {a : Nat} (ha : 0<a) (x : Nat) :
    IsMex (RawUp R a (rawPlain a) x) (rawPlain a x) := by
  have hr := Nat.mod_lt x ha
  have hf : fiber a (x%a) (rawPlain a) = plain := by
    funext q
    simp only [fiber, rawPlain, quot_coord hr]
  have hup := up_fiber R a (x%a) (rawPlain a) (x/a)
  rw [Nat.div_add_mod, hf] at hup
  rw [hup]
  exact plain_reverse R _

theorem physical_formula (R : Rule) {a : Nat} (ha : 0<a) (b : Bool) :
    RawSolves R a b (rawPlain a) (rawValue R a b) := by
  apply (rules_by_residue R ha b _ _).2
  intro r hr
  have hg : fiber a r (rawPlain a) = plain := by
    funext q
    simp only [fiber, rawPlain, quot_coord hr]
  rw [hg, formula_fiber R hr]
  exact formula_solves R _

theorem physical_unique (R : Rule) {a : Nat} (ha : 0<a) (b : Bool) {g h : Nat → Nat}
    (hrules : RawSolves R a b g h) (x : Nat) :
    g x = rawPlain a x ∧ h x = rawValue R a b x := by
  have hres := (rules_by_residue R ha b g h).1 hrules (x%a) (Nat.mod_lt x ha)
  simpa only [fiber, Nat.div_add_mod, rawPlain, rawValue] using
    solution_unique R _ hres (x/a)

def RawGood (R : Rule) (a : Nat) (f : Nat → Nat) (x : Nat) : Prop :=
  IsMex (RawDown R a f x) (f x) ∧ IsMex (RawUp R a f x) (f x)

theorem good_fiber (R : Rule) {a r : Nat} (hr : r<a) (b : Bool) (q : Nat) :
    RawGood R a (rawValue R a b) (a*q+r) ↔
      Good R (passValue R (liveAt b r)) q := by
  have hf := formula_fiber R hr b
  have hv := congrFun hf q
  change rawValue R a b (a*q+r) = _ at hv
  simp only [RawGood, Good, down_fiber R hr, up_fiber, hf, hv]

/-- Last physical index of a distinguished normalized heap size. -/
def lastIndex (a : Nat) (b : Bool) (L : Nat) := a*L + (if b then 0 else a-1)

private theorem last_live (a : Nat) (b : Bool) :
    liveAt b (if b then 0 else a-1) = false := by cases b <;> simp [liveAt]

private theorem last_res_lt {a : Nat} (ha : 0<a) (b : Bool) :
    (if b then 0 else a-1) < a := by cases b <;> simp <;> omega

private theorem past_last {a L x : Nat} (ha : 0<a) (b : Bool) (hx : lastIndex a b L < x) :
    L < x/a ∨ (liveAt b (x%a) = true ∧ L ≤ x/a) := by
  have hd := Nat.div_add_mod x a
  have hr := Nat.mod_lt x ha
  have hq : L ≤ x/a := by
    by_cases h : L ≤ x/a
    · exact h
    · have hm := Nat.mul_le_mul_left a (show x/a+1 ≤ L by omega)
      rw [Nat.mul_succ] at hm
      unfold lastIndex at hx
      omega
  by_cases hh : L < x/a
  · exact Or.inl hh
  · have he : x/a = L := by omega
    rw [he] at hd
    cases b <;> simp [lastIndex] at hx
    · omega
    · exact Or.inr ⟨by simp [liveAt]; omega, hq⟩

def LastFailure (R : Rule) (a : Nat) (b : Bool) (z : Nat) : Prop :=
  ¬ RawGood R a (rawValue R a b) z ∧ ∀ x, z < x → RawGood R a (rawValue R a b) x

private theorem lift_last_failure (R : Rule) {a L : Nat} (ha : 0<a) (b : Bool)
    (hL : 0<L) (bad : ¬ Good R (marked R) L)
    (later : ∀ q, L<q → Good R (marked R) q) : LastFailure R a b (lastIndex a b L) := by
  constructor
  · intro h
    have hz := (good_fiber R (last_res_lt ha b) b L).1 h
    simp only [last_live] at hz
    exact bad hz
  · intro x hx
    have hc := good_fiber R (Nat.mod_lt x ha) b (x/a)
    rw [Nat.div_add_mod] at hc
    apply hc.2
    rcases past_last ha b hx with hq | ⟨hl,hq⟩
    · cases hl : liveAt b (x%a) with
      | false => exact later _ hq
      | true => exact flip_good R (by omega)
    · rw [hl]
      exact flip_good R (by omega)

theorem sharp_cutoff (R : Rule) {M a : Nat} (hM : IsLargest R M) (ha : 0<a) (b : Bool) :
    (Reflected R (M+1) → LastFailure R a b (lastIndex a b (M+1))) ∧
    (¬ Reflected R (M+1) → LastFailure R a b (lastIndex a b M)) := by
  have ho := R.odd_mem hM.1
  constructor
  · intro hs
    exact lift_last_failure R ha b (by omega) ((boundary_iff R hM).2 hs)
      (fun _ hx => beyond_boundary R hM hx)
  · intro hs
    apply lift_last_failure R ha b (by omega) (at_largest R hM)
    intro q hq
    by_cases he : q = M+1
    · subst q
      exact Classical.byContradiction (fun hn => hs ((boundary_iff R hM).1 hn))
    · exact beyond_boundary R hM (by omega)

theorem physical_tail (R : Rule) {a M : Nat} (ha : 0<a) (hM : IsLargest R M)
    (b : Bool) {x : Nat} (hx : lastIndex a b M < x) : rawValue R a b x = flip (x/a) := by
  unfold rawValue
  rcases past_last ha b hx with hq | ⟨hl,_⟩
  · cases hl : liveAt b (x%a) with
    | false => exact marked_tail R hM hq
    | true => rfl
  · rw [hl]
    rfl

theorem last_two (R : Rule) {a M : Nat} (ha : 0<a) (hM : IsLargest R M)
    (b : Bool) : rawValue R a b (lastIndex a b M) = 2 := by
  simp only [rawValue, lastIndex, quot_coord (last_res_lt ha b),
    rem_coord (last_res_lt ha b), last_live]
  exact (recover_rule R M).2 hM.1

def PeriodFrom (f : Nat → Nat) (N p : Nat) : Prop :=
  ∀ x, N ≤ x → f (x+p) = f x

theorem physical_period (R : Rule) {a M : Nat} (ha : 0<a) (hM : IsLargest R M)
    (b : Bool) : PeriodFrom (rawValue R a b) (lastIndex a b M + 1) (2*a) := by
  intro x hx
  rw [physical_tail R ha hM b (by omega), physical_tail R ha hM b (by omega)]
  rw [Nat.add_mul_div_right _ _ ha]
  unfold flip
  omega

theorem least_start (R : Rule) {a M : Nat} (ha : 0<a) (hM : IsLargest R M)
    (b : Bool) {N p : Nat} (hp : 0<p) (per : PeriodFrom (rawValue R a b) N p) :
    lastIndex a b M < N := by
  by_cases h : lastIndex a b M < N
  · exact h
  · have edge := per (lastIndex a b M) (by omega)
    rw [last_two R ha hM b, physical_tail R ha hM b (by omega)] at edge
    unfold flip at edge
    omega

private theorem flip_period_min {a N p : Nat} (ha : 0<a) (hp : 0<p)
    (per : PeriodFrom (fun x => flip (x/a)) N p) : 2*a ≤ p := by
  by_cases hbig : 2*a ≤ p
  · exact hbig
  let q := 2*N
  have hq : q%2=0 := by dsimp [q]; omega
  have hN : N ≤ a*q := by
    have h := Nat.mul_le_mul_right q (show 1 ≤ a by omega)
    simp [q] at h ⊢
    omega
  have differ : flip (q+1) ≠ flip q := by unfold flip; omega
  by_cases hs : p < a
  · have h := per (a*q+(a-1)) (by omega)
    have e : a*q+(a-1)+p=a*(q+1)+(p-1) := by rw [Nat.mul_succ]; omega
    change flip ((a*q+(a-1)+p)/a)=flip ((a*q+(a-1))/a) at h
    rw [e, quot_coord (show p-1<a by omega), quot_coord (show a-1<a by omega)] at h
    exact False.elim (differ h)
  · have h := per (a*q+0) (by omega)
    have e : a*q+0+p=a*(q+1)+(p-a) := by rw [Nat.mul_succ]; omega
    change flip ((a*q+0+p)/a)=flip ((a*q+0)/a) at h
    rw [e, quot_coord (show p-a<a by omega), quot_coord (show 0<a from ha)] at h
    exact False.elim (differ h)

theorem least_period (R : Rule) {a M : Nat} (ha : 0<a) (hM : IsLargest R M)
    (b : Bool) {N p : Nat} (hp : 0<p) (per : PeriodFrom (rawValue R a b) N p) : 2*a ≤ p := by
  apply flip_period_min (N := max N (lastIndex a b M+1)) ha hp
  intro x hx
  have edge := per x (by omega)
  rw [physical_tail R ha hM b (by omega), physical_tail R ha hM b (by omega)] at edge
  exact edge

/-- Odd triples have gaps 2*n and 2*d. -/
def triple (n d : Nat) : Rule where
  has s := decide (s=1 ∨ s=2*n+1 ∨ s=2*(n+d)+1)
  unit_mem := by simp
  odd_mem := by intro s hs; simp only [decide_eq_true_eq] at hs; omega

theorem triple_largest (n d : Nat) : IsLargest (triple n d) (2*(n+d)+1) := by
  constructor
  · simp [triple]
  · intro s hs
    simp only [triple, decide_eq_true_eq] at hs
    omega

theorem triple_reflect {n d : Nat} (hn : 0<n) (hd : 0<d) :
    Reflected (triple n d) (2*(n+d)+1+1) ↔ n=d := by
  constructor
  · intro h
    have hm : (triple n d).has (2*n+1) = true := by simp [triple]
    have he := h _ hm (by omega)
    simp only [triple, decide_eq_true_eq] at he
    omega
  · intro eqn s hs _
    simp only [triple, decide_eq_true_eq] at *
    omega

theorem triple_cutoff {a n d : Nat} (ha : 0<a) (hn : 0<n) (hd : 0<d) (b : Bool) :
    LastFailure (triple n d) a b
      (lastIndex a b (if n=d then 2*(n+d)+2 else 2*(n+d)+1)) := by
  have h := sharp_cutoff _ (triple_largest n d) ha b
  by_cases eqn : n=d
  · rw [if_pos eqn]
    exact h.1 ((triple_reflect hn hd).2 eqn)
  · rw [if_neg eqn]
    exact h.2 (fun hs => eqn ((triple_reflect hn hd).1 hs))

theorem positive_tail_failure (R : Rule) {a M x : Nat} (ha : 0<a)
    (hM : IsLargest R M) (hx : a*M < x) :
    ¬ RawGood R a (rawValue R a true) x ↔ Reflected R (M+1) ∧ x=a*(M+1) := by
  have sharp := sharp_cutoff R hM ha true
  simp only [lastIndex, if_true, Bool.true_eq, Nat.add_zero] at sharp
  constructor
  · intro bad
    have ref : Reflected R (M+1) :=
      Classical.byContradiction (fun h => bad ((sharp.2 h).2 x hx))
    have upper : x ≤ a*(M+1) := by
      by_cases h : x ≤ a*(M+1)
      · exact h
      · exact False.elim (bad ((sharp.1 ref).2 x (by omega)))
    refine ⟨ref, ?_⟩
    have decomp := Nat.div_add_mod x a
    have rem_lt := Nat.mod_lt x ha
    by_cases hz : x%a=0
    · rw [hz, Nat.add_zero] at decomp
      have hq : M < x/a := by
        by_cases h : M < x/a
        · exact h
        · have := Nat.mul_le_mul_left a (show x/a ≤ M by omega)
          omega
      have := Nat.mul_le_mul_left a (show M+1 ≤ x/a by omega)
      omega
    · have hf := good_fiber R rem_lt true (x/a)
      rw [Nat.div_add_mod] at hf
      have live : liveAt true (x%a) = true := by simp [liveAt]; omega
      have hq : x/a ≠ 0 := by
        intro eqn
        rw [eqn, Nat.mul_zero, Nat.zero_add] at decomp
        have ho := R.odd_mem hM.1
        have hm := Nat.mul_le_mul_left a (show 1≤M by omega)
        simp only [Nat.mul_one] at hm
        omega
      rw [live] at hf
      exact False.elim (bad (hf.2 (flip_good R hq)))
  · rintro ⟨ref,rfl⟩
    exact (sharp.1 ref).1

theorem triple_on_proposed_tail {a n d x : Nat} (ha : 0<a) (hn : 0<n) (hd : 0<d)
    (hx : a*(2*(n+d)+1) < x) :
    ¬ RawGood (triple n d) a (rawValue (triple n d) a true) x ↔
      n=d ∧ x=a*(2*(n+d)+2) := by
  rw [positive_tail_failure _ ha (triple_largest n d) hx, triple_reflect hn hd]

theorem endpoint_values (R : Rule) {M : Nat} (hM : IsLargest R M) (hs : Reflected R (M+1)) :
    IsMex (Down R (marked R) (M+1)) 0 ∧ marked R (M+1) = 1 := by
  have ho := R.odd_mem hM.1
  refine ⟨mex_zero ?_, even_value R (by omega) (by omega)⟩
  rintro ⟨t,s,hm,he,hv⟩
  have hso := R.odd_mem hm
  have ref := hs s hm (by omega)
  have ht : M+1-s=t := by omega
  rw [ht] at ref
  simp [odd_value R (show t%2=1 by omega), ref] at hv

theorem scaled_counterexamples {a n : Nat} (ha : 0<a) (hn : 0<n) (b : Bool) :
    let R := triple n n
    let x := a*(2*(n+n)+2)
    IsMex (RawDown R a (rawValue R a b) x) 0 ∧ rawValue R a b x = 1 := by
  dsimp only
  have hv := endpoint_values _ (triple_largest n n) ((triple_reflect hn hn).2 rfl)
  have hd := down_fiber (triple n n) (r := 0) ha (rawValue (triple n n) a b) (2*(n+n)+2)
  have hf := formula_fiber (triple n n) (r := 0) ha b
  have he := congrFun hf (2*(n+n)+2)
  have h0 : liveAt b 0 = false := by cases b <;> rfl
  simp only [Nat.add_zero, hf, h0] at hd
  simp only [fiber, Nat.add_zero, h0] at he
  rw [hd, he]
  exact hv

theorem witnesses :
    (IsMex (RawDown (triple 1 1) 1 (rawValue (triple 1 1) 1 true) 6) 0 ∧
      rawValue (triple 1 1) 1 true 6 = 1) ∧
    (IsMex (RawDown (triple 2 2) 1 (rawValue (triple 2 2) 1 true) 10) 0 ∧
      rawValue (triple 2 2) 1 true 10 = 1) :=
  ⟨scaled_counterexamples (by decide) (by decide) true,
   scaled_counterexamples (by decide) (by decide) true⟩

end OddPass

-- Inspect the kernel dependencies of the principal statements.
#print axioms OddPass.physical_formula
#print axioms OddPass.physical_unique
#print axioms OddPass.plain_reverse
#print axioms OddPass.physical_plain_reverse
#print axioms OddPass.value_bound
#print axioms OddPass.recover_rule
#print axioms OddPass.binary_trace
#print axioms OddPass.omit_exact
#print axioms OddPass.reverse_exact
#print axioms OddPass.flip_omit_iff
#print axioms OddPass.flip_reverse
#print axioms OddPass.sharp_cutoff
#print axioms OddPass.physical_period
#print axioms OddPass.least_start
#print axioms OddPass.least_period
#print axioms OddPass.triple_cutoff
#print axioms OddPass.triple_on_proposed_tail
#print axioms OddPass.scaled_counterexamples
#print axioms OddPass.witnesses
