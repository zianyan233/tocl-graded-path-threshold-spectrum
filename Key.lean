import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Counting-CTL* versus graded paths. We work directly on the separating
   trees; a global equivalence must in particular hold on all of them. -/
namespace Separation
open Finset
open scoped Classical
inductive V where
  | root | a | b | left (i t : ℕ) | right (i t : ℕ)
  deriving DecidableEq
open V

-- l positive, r arbitrary. Only reachable vertices matter.
def kids (l r : ℕ) : V → Finset V
  | root => {a,b}
  | a => (range l).image (fun i => left i 0)
  | b => (range (r+1)).image (fun i => right i 0)
  | left i t => {left i (t+1)}
  | right i t => {right i (t+1)}

def label (r : ℕ) : V → ℕ → Prop
  | left _ 0, j => j = 0
  | right i 0, j => j = 0 ∧ i < r
  | _, _ => False

@[simp] theorem atA {l r : ℕ} {x : V} :
    x ∈ kids l r a ↔ ∃ i < l, left i 0 = x := by simp [kids]
@[simp] theorem atB {l r : ℕ} {x : V} :
    x ∈ kids l r b ↔ ∃ i < r+1, right i 0 = x := by simp [kids]

inductive Rel : V → V → Prop where
  | same (x : V) : Rel x x
  | rays (i j t : ℕ) : Rel (left i t) (left j t)

theorem Rel.sym {x y : V} (h : Rel x y) : Rel y x := by
  cases h with
  | same => exact .same _
  | rays => exact .rays _ _ _

theorem step {l m r : ℕ} (hm : 0 < m) {x y u : V} (h : Rel x y)
    (hu : u ∈ kids l r x) : ∃ v ∈ kids m r y, Rel u v := by
  cases h with
  | same x =>
    cases x with
    | a =>
      obtain ⟨i, _, rfl⟩ := atA.mp hu
      exact ⟨left 0 0, atA.mpr ⟨0, hm, rfl⟩, .rays _ _ _⟩
    | _ => exact ⟨u, hu, .same _⟩
  | rays i j t =>
    simp [kids] at hu
    subst u
    exact ⟨left j (t+1), by simp [kids], .rays _ _ _⟩

abbrev Stream := ℕ → V
def Walk (l r : ℕ) (x : V) (w : Stream) : Prop :=
  w 0 = x ∧ ∀ t, w (t+1) ∈ kids l r (w t)

theorem liftWalk {l m r : ℕ} (hm : 0 < m) {x y : V} (h : Rel x y)
    {w : Stream} (hw : Walk l r x w) :
    ∃ z, Walk m r y z ∧ ∀ t, Rel (w t) (z t) := by
  let A (t : ℕ) := {v // Rel (w t) v}
  have one (t : ℕ) (v : A t) : ∃ u : A (t+1), u.val ∈ kids m r v.val := by
    obtain ⟨u, hu, e⟩ := step hm v.property (hw.2 t)
    exact ⟨⟨u,e⟩, hu⟩
  let z : (t : ℕ) → A t := Nat.rec (motive := A)
    ⟨y, hw.1.symm ▸ h⟩ (fun t v => Classical.choose (one t v))
  exact ⟨fun t => (z t).val, ⟨rfl, fun t => Classical.choose_spec (one t (z t))⟩,
    fun t => (z t).property⟩

noncomputable def test (l r d : ℕ) (x : V) (P : V → Prop) : Prop :=
  d ≤ ((kids l r x).filter P).card

theorem testA {l r : ℕ} (P : V → Prop)
    (hp : ∀ i, P (left i 0) ↔ P (left 0 0)) :
    ((kids l r a).filter P).card = if P (left 0 0) then l else 0 := by
  split
  next h =>
    have he : (kids l r a).filter P = kids l r a := by
      apply filter_true_of_mem
      intro x hx
      obtain ⟨i, _, rfl⟩ := atA.mp hx
      exact (hp i).mpr h
    rw [he, kids, card_image_of_injective _ (by intro i j e; simpa using e), card_range]
  next h =>
    have he : (kids l r a).filter P = ∅ := by
      ext x
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨hx, hx'⟩
      obtain ⟨i, _, rfl⟩ := atA.mp hx
      exact h ((hp i).mp hx')
    rw [he, card_empty]

theorem testIff {m r d : ℕ} {x y : V} {P Q : V → Prop}
    (h : Rel x y) (hd : d ≠ m+1) (H : ∀ u v, Rel u v → (P u ↔ Q v)) :
    test (m+1) r d x P ↔ test m r d y Q := by
  unfold test
  cases h with
  | same x =>
    have he (s : Finset V) : s.filter P = s.filter Q := by
      ext u; simp only [mem_filter, H u u (.same _)]
    cases x with
    | a =>
      have hp (i) := (H _ _ (.rays i 0 0)).trans (H _ _ (.rays 0 0 0)).symm
      have hq (i) := (H _ _ (.rays 0 i 0)).symm.trans (H _ _ (.rays 0 0 0))
      rw [testA P hp, testA Q hq, H _ _ (.rays 0 0 0)]
      split <;> omega
    | _ => rw [he]; rfl
  | rays i j t =>
    simp [kids, filter_singleton, H _ _ (.rays i j (t+1))]
    split <;> simp

-- An indexed grammar: false = state, true = path.
inductive F : Bool → Type where
  | atom (j : ℕ) : F false
  | neg {s} : F s → F s
  | both {s} : F s → F s → F s
  | somePath : F true → F false
  | count (d : ℕ) : F false → F false
  | now : F false → F true
  | nextP : F true → F true
  | untilP : F true → F true → F true

def Ctx : Bool → Type
  | false => V
  | true => Stream

def shift (w : Stream) (i : ℕ) : Stream := fun t => w (i+t)
def Matches : (s : Bool) → Ctx s → Ctx s → Prop
  | false => Rel
  | true => fun w z => ∀ t, Rel (w t) (z t)

def sat (l r : ℕ) : {s : Bool} → F s → Ctx s → Prop
  | _, .atom j, x => label r x j
  | _, .neg f, x => ¬sat l r f x
  | _, .both f g, x => sat l r f x ∧ sat l r g x
  | _, .somePath f, x => ∃ w, Walk l r x w ∧ sat l r f w
  | _, .count d f, x => test l r d x (sat l r f)
  | _, .now f, w => sat l r f (w 0)
  | _, .nextP f, w => sat l r f (shift w 1)
  | _, .untilP f g, w =>
    ∃ i, sat l r g (shift w i) ∧ ∀ j < i, sat l r f (shift w j)

def spectrum : {s : Bool} → F s → Finset ℕ
  | _, .atom _ => ∅
  | _, .neg f => spectrum f
  | _, .both f g => spectrum f ∪ spectrum g
  | _, .somePath f => spectrum f
  | _, .count d f => insert d (spectrum f)
  | _, .now f => spectrum f
  | _, .nextP f => spectrum f
  | _, .untilP f g => spectrum f ∪ spectrum g

theorem invariant {m r : ℕ} (hm : 0 < m) {s} (f : F s)
    (hf : m+1 ∉ spectrum f) (x y : Ctx s) (h : Matches s x y) :
    sat (m+1) r f x ↔ sat m r f y := by
  induction f with
  | atom j =>
    change Rel x y at h
    cases h with
    | same => rfl
    | rays i k t => cases t <;> rfl
  | neg f ih => exact not_congr (ih hf _ _ h)
  | both f g ih ik =>
    simp only [spectrum, mem_union, not_or] at hf
    exact and_congr (ih hf.1 _ _ h) (ik hf.2 _ _ h)
  | count d f ih =>
    simp only [spectrum, mem_insert, not_or] at hf
    exact testIff h (Ne.symm hf.1) (ih hf.2)
  | somePath f ih =>
    change Rel x y at h
    simp only [sat]
    constructor
    · rintro ⟨w, hw, e⟩
      obtain ⟨z, hz, a⟩ := liftWalk hm h hw
      exact ⟨z,hz,(ih hf w z a).mp e⟩
    · rintro ⟨z, hz, e⟩
      obtain ⟨w, hw, a⟩ := liftWalk (Nat.succ_pos m) h.sym hz
      exact ⟨w,hw,(ih hf w z (fun t => (a t).sym)).mpr e⟩
  | now f ih => exact ih hf _ _ (h 0)
  | nextP f ih => exact ih hf (shift x 1) (shift y 1) (fun t => h (1+t))
  | untilP f g ih ik =>
    simp only [spectrum, mem_union, not_or] at hf
    simp only [sat]
    apply exists_congr
    intro i
    refine and_congr (ik hf.2 _ _ (fun t => h (i+t))) ?_
    exact forall_congr' fun j => forall_congr' fun _ => ih hf.1 _ _ (fun t => h (j+t))

-- Finite paths padded by none, as well as infinite paths.
abbrev Trace := ℕ → Option V
def Path (l r : ℕ) (w : Trace) : Prop :=
  w 0 = some root ∧ ∀ n x, w (n+1) = some x → ∃ y, w n = some y ∧ x ∈ kids l r y
def Ext (w z : Trace) : Prop := ∀ n x, w n = some x → z n = some x
def Con (l r : ℕ) (P : Trace → Prop) (w : Trace) : Prop :=
  Path l r w ∧ ∀ z, Path l r z → Ext w z → P z
def MinCon (l r : ℕ) (P : Trace → Prop) (w : Trace) : Prop :=
  Con l r P w ∧ ∀ z, Con l r P z → Ext z w → z = w
def graded (l r d : ℕ) (P : Trace → Prop) : Prop :=
  ∃ f : Fin d → Trace, Function.Injective f ∧ ∀ i, MinCon l r P (f i)

def strongAt (n : ℕ) (A : V → Prop) (w : Trace) : Prop :=
  ∃ x, w n = some x ∧ A x
def cut (w : Trace) (n : ℕ) : Trace := fun j => if j ≤ n then w j else none

theorem minCut {l r n : ℕ} {A : V → Prop} {w : Trace} :
    MinCon l r (strongAt n A) w ↔
    Path l r w ∧ strongAt n A w ∧ (∀ j > n, w j = none) := by
  have con (u : Trace) (hu : Path l r u) (e : strongAt n A u) :
      Con l r (strongAt n A) u := by
    obtain ⟨x, hx, a⟩ := e
    exact ⟨hu, fun _ _ hz => ⟨x, hz n x hx, a⟩⟩
  constructor
  · rintro ⟨⟨hw,hp⟩,hmin⟩
    have e := hp w hw (fun _ _ h => h)
    refine ⟨hw,e,?_⟩
    have hc : Path l r (cut w n) := by
      refine ⟨by simp [cut,hw.1], ?_⟩
      intro j x hj
      simp only [cut] at hj
      split at hj
      next h =>
        obtain ⟨y,hy,he⟩ := hw.2 _ _ hj
        exact ⟨y, by simp [cut, show j ≤ n by omega, hy], he⟩
      next => contradiction
    have he : strongAt n A (cut w n) := by simpa [strongAt,cut] using e
    have hcut := hmin _ (con _ hc he) (by
      intro j x hj; unfold cut at hj; split at hj; exact hj; contradiction)
    intro j hj
    rw [← hcut]; simp [cut, Nat.not_le.mpr hj]
  · rintro ⟨hw,e,tail⟩
    refine ⟨con _ hw e, ?_⟩
    rintro z ⟨hz,hp⟩ h
    obtain ⟨x,hx,_⟩ := hp z hz (fun _ _ t => t)
    have prev (j : ℕ) (hj : j ≤ n) : ∃ y, z j = some y := by
      induction hj using Nat.decreasingInduction with
      | self => exact ⟨_,hx⟩
      | of_succ j _ ih =>
        obtain ⟨u,hu⟩ := ih
        obtain ⟨v,hv,_⟩ := hz.2 j u hu
        exact ⟨_,hv⟩
    funext j
    by_cases hj : j ≤ n
    · obtain ⟨y,hy⟩ := prev j hj
      exact hy.trans (h _ _ hy).symm
    · rw [tail _ (by omega)]
      cases hh : z j with
      | none => rfl
      | some y => have := h j y hh; rw [tail _ (by omega)] at this; contradiction

-- Transfer cardinality along a duplicate-free enumeration of the minimal paths.
theorem tally {α : Type} [Fintype α] {l r d : ℕ} {P : Trace → Prop}
    (e : α → Trace) (hi : Function.Injective e)
    (he : ∀ w, MinCon l r P w ↔ ∃ i, e i = w) :
    graded l r d P ↔ d ≤ Fintype.card α := by
  constructor
  · rintro ⟨f,hf,hw⟩
    choose a ha using fun i => (he _).mp (hw i)
    have inj : Function.Injective a := by
      intro i j h
      apply hf
      rw [← ha, ← ha j, h]
    simpa using Fintype.card_le_of_injective a inj
  · intro hd
    let a := (Fintype.equivFin α).symm ∘ Fin.castLE hd
    have ha : Function.Injective a := (Fintype.equivFin α).symm.injective.comp
      (by intro i j h; exact Fin.ext (congrArg (@Fin.val (Fintype.card α)) h))
    exact ⟨e ∘ a, hi.comp ha, fun i => (he _).mpr ⟨a i, rfl⟩⟩

def single (u : V) : Trace
  | 0 => some root
  | 1 => some u
  | _ => none

def pair (u v : V) : Trace
  | 0 => some root
  | 1 => some u
  | 2 => some v
  | _ => none

def first : Bool → Trace
  | false => single a
  | true => single b

def second {l r : ℕ} : Fin l ⊕ Fin r → Trace
  | .inl i => pair a (left i 0)
  | .inr i => pair b (right i 0)

theorem oneGrade (l r d : ℕ) :
    graded l r d (strongAt 1 (fun _ => True)) ↔ d ≤ 2 := by
  rw [← Fintype.card_bool]
  apply tally first
  · intro i j h
    have := congrFun h 1
    cases i <;> cases j <;> simp [first,single] at this ⊢
  intro w
  rw [minCut]
  constructor
  · rintro ⟨hw, ⟨u,hu,_⟩, ht⟩
    obtain ⟨v,hv,h⟩ := hw.2 0 u hu
    rw [hw.1] at hv
    cases hv
    have he : single u = w := by
      funext n
      match n with
      | 0 => exact hw.1.symm
      | 1 => exact hu.symm
      | n+2 => exact (ht _ (by omega)).symm
    simp [kids] at h
    rcases h with rfl | rfl
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  · rintro ⟨i,rfl⟩
    cases i <;> refine ⟨⟨rfl,?_⟩, by simp [strongAt,first,single], ?_⟩
    all_goals
      intro n
      match n with
      | 0 | 1 | n+2 => simp [first,single,kids]

theorem goodPair {l r : ℕ} {u v : V} (hu : u ∈ kids l r root)
    (hv : v ∈ kids l r u) (h : label r v 0) :
    MinCon l r (strongAt 2 (fun x => label r x 0)) (pair u v) := by
  rw [minCut]
  refine ⟨⟨rfl,?_⟩, ⟨v,rfl,h⟩, ?_⟩
  · intro n
    match n with
    | 0 | 1 | n+2 => simp [pair,hu,hv]
  · intro n hn
    match n with
    | 0 | 1 | 2 => omega
    | n+3 => rfl

theorem twoGrade (l r d : ℕ) :
    graded l r d (strongAt 2 (fun x => label r x 0)) ↔ d ≤ l+r := by
  have hc : Fintype.card (Fin l ⊕ Fin r) = l+r := by simp [Fintype.card_sum]
  rw [← hc]
  apply tally (@second l r)
  · intro i j h
    have hh := congrFun h 2
    cases i <;> cases j <;> simp [second,pair,Fin.ext_iff] at hh ⊢ <;> assumption
  intro w
  constructor
  · rw [minCut]
    rintro ⟨hw, ⟨v,hv,hp⟩, ht⟩
    obtain ⟨u,hu,h⟩ := hw.2 1 v hv
    obtain ⟨x,hx,hx'⟩ := hw.2 0 u hu
    rw [hw.1] at hx
    cases hx
    have he : pair u v = w := by
      funext n
      match n with
      | 0 => exact hw.1.symm
      | 1 => exact hu.symm
      | 2 => exact hv.symm
      | n+3 => exact (ht _ (by omega)).symm
    simp [kids] at hx'
    rcases hx' with rfl | rfl
    · obtain ⟨i,hi,rfl⟩ := atA.mp h
      exact ⟨.inl ⟨i,hi⟩,he⟩
    · obtain ⟨i,_,rfl⟩ := atB.mp h
      exact ⟨.inr ⟨i,hp.2⟩,he⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact goodPair (by simp [kids]) (atA.mpr ⟨i,i.isLt,rfl⟩) rfl
    | inr i => exact goodPair (by simp [kids]) (atB.mpr ⟨i,by omega,rfl⟩) ⟨rfl,i.isLt⟩

-- The witness is E^{>=g} XXp, optionally conjoined with
-- E^{>=2} X true and not E^{>=3} X true.
def witness (guarded : Bool) (g l r : ℕ) : Prop :=
  (guarded = true → graded l r 2 (strongAt 1 (fun _ => True)) ∧
    ¬graded l r 3 (strongAt 1 (fun _ => True))) ∧
    graded l r g (strongAt 2 (fun x => label r x 0))

theorem evalWitness (b : Bool) (g l r : ℕ) :
    witness b g l r ↔ g ≤ l+r := by
  simp [witness,oneGrade,twoGrade]

-- Necessary consequence of equivalence, not a definition of global equivalence.
def Agrees (b : Bool) (g : ℕ) (f : F false) : Prop :=
  ∀ l r, 0 < l → (sat l r f root ↔ witness b g l r)

theorem mandatory {b : Bool} {g : ℕ} {f : F false} (h : Agrees b g f) :
    Icc 2 g ⊆ spectrum f := by
  intro k hk
  obtain ⟨h2,hg⟩ := mem_Icc.mp hk
  cases k with
  | zero => omega
  | succ m =>
    by_contra hmiss
    have hi := invariant (r := g-(m+1)) (by omega : 0 < m) f hmiss root root (.same _)
    rw [h _ _ (by omega), h _ _ (by omega), evalWitness, evalWitness] at hi
    omega

def bits (k : ℕ) := k.log2 + 1
def size : {s : Bool} → F s → ℕ
  | _, .atom _ => 1
  | _, .neg f => size f + 1
  | _, .both f g => size f + size g + 1
  | _, .somePath f => size f + 1
  | _, .count d f => size f + bits d + 1
  | _, .now f => size f + 1
  | _, .nextP f => size f + 1
  | _, .untilP f g => size f + size g + 1

def cost (S : Finset ℕ) := ∑ i ∈ S, bits i

theorem unionCost (u v : Finset ℕ) : cost (u ∪ v) ≤ cost u + cost v := by
  unfold cost
  have e := sum_union_inter (s₁ := u) (s₂ := v) (f := bits)
  omega

theorem covered {s} (f : F s) : cost (spectrum f) ≤ size f := by
  induction f with
  | atom j => simp [cost,spectrum,size]
  | neg f ih | somePath f ih | now f ih | nextP f ih =>
    simp only [spectrum,size]; omega
  | both f g ih ik | untilP f g ih ik =>
    simp only [spectrum,size]
    have := unionCost (spectrum f) (spectrum g)
    omega
  | count d f ih =>
    simp only [spectrum,size]
    have h := unionCost {d} (spectrum f)
    rw [singleton_union, show cost {d} = bits d by simp [cost]] at h
    omega

theorem binaryLower {b : Bool} {g : ℕ} {f : F false} (h : Agrees b g f) :
    cost (Icc 2 g) ≤ size f :=
  le_trans (sum_le_sum_of_subset (mandatory h)) (covered f)

theorem highBits (n : ℕ) (hn : 1 ≤ n) :
    2^n * (n+1) ≤ cost (Icc 2 (2^(n+1))) := by
  have h2 : 2 ≤ 2^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have sub : Ico (2^n) (2^(n+1)) ⊆ Icc 2 (2^(n+1)) := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    exact mem_Icc.mpr ⟨h2.trans lo,hi.le⟩
  calc
    _ = ∑ _i ∈ Ico (2^n) (2^(n+1)), (n+1) := by
      rw [sum_const,Nat.card_Ico,Nat.nsmul_eq_mul,pow_succ]
      congr 1; omega
    _ ≤ cost (Ico (2^n) (2^(n+1))) := by
      unfold cost; apply sum_le_sum
      intro i hi
      have h := (mem_Ico.mp hi).1
      exact Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr h)
    _ ≤ _ := sum_le_sum_of_subset sub

-- Cost convention: one token per syntax node incl. true, one per
-- binary digit. With conjunction and true primitive the guard costs 13
-- (two graded X true tests, two conjunctions and a negation).
def sourceSize (b : Bool) (g : ℕ) := bits g + 4 + (if b then 13 else 0)

theorem separation {b : Bool} {n : ℕ} (hn : 1 ≤ n) {f : F false}
    (h : Agrees b (2^(n+1)) f) :
    sourceSize b (2^(n+1)) ≤ n+19 ∧
    2^n * (n+1) ≤ size f ∧ 2^(n+1)-1 ≤ (spectrum f).card := by
  refine ⟨?_,(highBits n hn).trans (binaryLower h),?_⟩
  · simp only [sourceSize,bits,Nat.log2_two_pow]
    split <;> omega
  · have hh := card_le_card (mandatory h)
    rw [Nat.card_Icc] at hh
    omega

-- Arithmetic underlying the matching disjunction, sorted by the larger count.
theorem splitTest (x y g : ℕ) :
    g ≤ x+y ↔ ∃ i ≤ g, g-i ≤ i ∧ i ≤ max x y ∧ g-i ≤ min x y := by
  constructor
  · intro h
    exact ⟨min g (max x y), by omega, by omega, by omega, by omega⟩
  · rintro ⟨i,_,_,h₁,h₂⟩; omega

#print axioms liftWalk
#print axioms testIff
#print axioms invariant
#print axioms minCut
#print axioms tally
#print axioms oneGrade
#print axioms twoGrade
#print axioms evalWitness
#print axioms mandatory
#print axioms covered
#print axioms binaryLower
#print axioms highBits
#print axioms separation
#print axioms splitTest
end Separation

namespace Separation
open Finset V
open scoped Classical

-- On the total test trees, maximal paths are exactly infinite walks.
def full (w : Stream) : Trace := fun t => some (w t)

theorem fullPath {w : Stream} {l r : ℕ} (h : Walk l r root w) :
    Path l r (full w) := by
  refine ⟨congrArg some h.1, ?_⟩
  intro j x hj
  have := Option.some.inj hj
  subst x
  exact ⟨_,rfl,h.2 j⟩

theorem total {l r : ℕ} (hl : 0 < l) (x : V) : (kids l r x).Nonempty := by
  cases x with
  | root => exact ⟨a, by simp [kids]⟩
  | a => exact ⟨_, atA.mpr ⟨0,hl,rfl⟩⟩
  | b => exact ⟨_, atB.mpr ⟨0,Nat.succ_pos r,rfl⟩⟩
  | left i t => exact ⟨left i (t+1), by simp [kids]⟩
  | right i t => exact ⟨right i (t+1), by simp [kids]⟩

theorem extendPath {l r : ℕ} (hl : 0 < l) {u : Trace} (hu : Path l r u) :
    ∃ w, Walk l r root w ∧ Ext u (full w) := by
  choose nextV hn using total (r := r) hl
  let w : Stream := Nat.rec root (fun j x => (u (j+1)).getD (nextV x))
  have hw : Ext u (full w) := by
    intro j x hj
    cases j with
    | zero => exact hu.1.symm.trans hj
    | succ j =>
      change some ((u (j+1)).getD (nextV (w j))) = some x
      rw [hj]; rfl
  refine ⟨w, ⟨rfl,?_⟩,hw⟩
  intro j
  change (u (j+1)).getD (nextV (w j)) ∈ kids l r (w j)
  cases hj : u (j+1) with
  | none => exact hn _
  | some x =>
    obtain ⟨y,hy,hxy⟩ := hu.2 j x hj
    have eq : w j = y := Option.some.inj (hw _ _ hy)
    rw [eq]
    exact hxy

-- A shared conservative track may be used instead of the longest one:
-- conservativeness is inherited by extensions. Only successful paths occur.
def shared (l r : ℕ) (P : Trace → Prop) (w z : Stream) : Prop :=
  ∃ u, Con l r P u ∧ (∃ n, u n = none) ∧ Ext u (full w) ∧ Ext u (full z)
def classes (l r d : ℕ) (P : Trace → Prop) : Prop :=
  ∃ w : Fin d → Stream,
    (∀ i, Walk l r root (w i) ∧ P (full (w i))) ∧
    ∀ i j, i ≠ j → w i ≠ w j ∧ ¬shared l r P (w i) (w j)

theorem extCut {l r n : ℕ} {u : Trace} {w : Stream}
    (hu : Path l r u) (e : Ext u (full w)) (h : ∃ x, u n = some x) :
    Ext (cut (full w) n) u := by
  intro j x hj
  unfold cut at hj
  split at hj
  next hjn =>
    have prev : ∃ y, u j = some y := by
      clear hj
      induction hjn using Nat.decreasingInduction with
      | self => exact h
      | of_succ t _ ih =>
        obtain ⟨v,hv⟩ := ih
        obtain ⟨y,hy,_⟩ := hu.2 t v hv
        exact ⟨_,hy⟩
    obtain ⟨y,hy⟩ := prev
    exact hy.trans ((e _ _ hy).symm.trans hj)
  next => contradiction

theorem cutMin {l r n : ℕ} {A : V → Prop} {w : Stream}
    (hw : Walk l r root w) (hp : strongAt n A (full w)) :
    MinCon l r (strongAt n A) (cut (full w) n) := by
  rw [minCut]
  have h := fullPath hw
  refine ⟨⟨by simp [cut,h.1],?_⟩, by simpa [cut,strongAt] using hp, ?_⟩
  · intro j x hj
    unfold cut at hj
    split at hj
    next hjn =>
      obtain ⟨v,hv,hx⟩ := h.2 _ _ hj
      exact ⟨v,by simp [cut,show j ≤ n by omega,hv],hx⟩
    next => contradiction
  · intro j hj
    simp [cut,Nat.not_le.mpr hj]

theorem projEq {l r n : ℕ} {A : V → Prop} {u : Trace} {w : Stream}
    (hu : MinCon l r (strongAt n A) u) (e : Ext u (full w)) :
    cut (full w) n = u := by
  obtain ⟨h,⟨x,hx,_⟩,ht⟩ := minCut.mp hu
  have he := extCut h e ⟨x,hx⟩
  funext j
  by_cases hj : j ≤ n
  · have eq : cut (full w) n j = some (w j) := by simp [cut,hj,full]
    exact eq.trans (he _ _ eq).symm
  · simp [cut,hj,ht j (by omega)]

theorem sharedIff {l r n : ℕ} {A : V → Prop} {w z : Stream}
    (hw : Walk l r root w) (hp : strongAt n A (full w)) :
    shared l r (strongAt n A) w z ↔ cut (full w) n = cut (full z) n := by
  have hm := cutMin hw hp
  constructor
  · rintro ⟨u,h,_,ew,ez⟩
    obtain ⟨x,hx,_⟩ := h.2 u h.1 (fun _ _ t => t)
    have he := extCut h.1 ew ⟨x,hx⟩
    exact (projEq hm (w := z) (fun j y t => ez j y (he j y t))).symm
  · intro h
    have trunc (v : Stream) : Ext (cut (full v) n) (full v) := by
      intro j x hj; unfold cut at hj; split at hj; exact hj; contradiction
    exact ⟨_,hm.1,⟨n+1,by simp [cut]⟩,trunc w,h.symm ▸ trunc z⟩

theorem quotientBridge {l r n d : ℕ} (hl : 0 < l) (A : V → Prop) :
    classes l r d (strongAt n A) ↔ graded l r d (strongAt n A) := by
  constructor
  · rintro ⟨w,hp,hd⟩
    refine ⟨fun i => cut (full (w i)) n, ?_, fun i => cutMin (hp i).1 (hp i).2⟩
    intro i j he
    by_contra hij
    exact (hd i j hij).2 ((sharedIff (hp i).1 (hp i).2).mpr he)
  · rintro ⟨u,hi,hm⟩
    choose w hw he using fun i => extendPath hl (hm i).1.1
    have hp (i) := (hm i).1.2 _ (fullPath (hw i)) (he i)
    have eq (i) := projEq (hm i) (he i)
    refine ⟨w,fun i => ⟨hw i,hp i⟩,?_⟩
    intro i j hij
    have ne : cut (full (w i)) n ≠ cut (full (w j)) n := by
      rw [eq i, eq j]
      exact fun t => hij (hi t)
    exact ⟨fun t => ne (by rw [t]), fun t => ne ((sharedIff (hw i) (hp i)).mp t)⟩

def original (g l r : ℕ) : Prop :=
  classes l r g (strongAt 2 (fun x => label r x 0))

theorem journalLower {n : ℕ} (hn : 1 ≤ n) (f : F false)
    (h : ∀ l r, 0 < l → (sat l r f root ↔ original (2^(n+1)) l r)) :
    sourceSize false (2^(n+1)) = n+6 ∧ 2^n * (n+1) ≤ size f := by
  have e : Agrees false (2^(n+1)) f := by
    intro l r hl
    rw [h l r hl,original,quotientBridge hl,evalWitness,twoGrade]
  exact ⟨by simp [sourceSize,bits,Nat.log2_two_pow], (separation hn e).2.1⟩

#print axioms extendPath
#print axioms sharedIff
#print axioms quotientBridge
#print axioms journalLower
end Separation
