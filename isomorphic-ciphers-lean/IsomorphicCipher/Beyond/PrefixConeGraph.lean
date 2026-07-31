import IsomorphicCipher.Beyond.PrefixCyclesAndXGAK

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.TakeDrop

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe uP uC uS

namespace IsomorphicCipher
namespace Cipher

variable
  {P : Type uP}
  {C : Type uC}
  {S : Type uS}

/-!
# The finite prefix-fiber graph and coherent future cones

For a finite-state cipher, a plaintext prefix `u` sends the complete initial
state set to a finite subset

    { runState s u | s : S }.

These reachable subsets are the vertices of the deterministic prefix-fiber
graph.  A plaintext symbol sends a vertex `I` to the direct image of `I` under
the corresponding state transition.

Each vertex carries a complete future cone: the forward closure of its state
subset under all plaintext words.  The vertex is called good when every pair
of states in that closure is coherently related.  Goodness is exactly coherent
perfect isomorphism, and hence exactly XGAK representability, of the associated
prefix-cone cipher.

The main finite-state result is:

    all sufficiently long prefix cones are XGAK-representable
      iff
    the reachable prefix-fiber graph has no bad directed cycle.

The file also formalizes prefix equivalence, reset loops, recurrence modulo a
reset word, and the relationship between fiber equality and the coarser notion
of equality of complete future cones.
-/

section PrefixFiberGraph

variable [Fintype S] [DecidableEq S]

/-- Boolean characteristic function of a finite state subset. -/
def fiberCode
    (I : Finset S) :
    S → Bool :=
  fun s => decide (s ∈ I)

/-- A finite state subset is determined by its characteristic function. -/
theorem fiberCode_injective :
    Function.Injective
      (fiberCode : Finset S → S → Bool) := by
  intro I J h
  ext s

  have hs := congrFun h s
  simpa [fiberCode] using hs

/-- `Finset S` is finite because it injects into the finite Boolean function
space `S → Bool`. -/
local instance finsetStateFinite : Finite (Finset S) :=
  Finite.of_injective
    (fiberCode : Finset S → S → Bool)
    fiberCode_injective

/-! ## Reachable prefix fibers -/

/-- The complete set of states reached by processing `u` from every possible
initial state. -/
def prefixFiberStates
    (M : Cipher P C S)
    (u : List P) :
    Finset S :=
  Finset.univ.image
    (fun s => M.runState s u)

@[simp]
theorem mem_prefixFiberStates
    (M : Cipher P C S)
    (u : List P)
    (x : S) :
    x ∈ M.prefixFiberStates u ↔
      ∃ s : S,
        M.runState s u = x := by
  simp [prefixFiberStates]

/-- Advance every state in a finite fiber by the same plaintext word. -/
def advanceFiber
    (M : Cipher P C S)
    (I : Finset S)
    (w : List P) :
    Finset S :=
  I.image
    (fun s => M.runState s w)

@[simp]
theorem mem_advanceFiber
    (M : Cipher P C S)
    (I : Finset S)
    (w : List P)
    (x : S) :
    x ∈ M.advanceFiber I w ↔
      ∃ s : S,
        s ∈ I ∧
          M.runState s w = x := by
  simp [advanceFiber]

/-- Advancing by an appended word is successive advancement. -/
theorem advanceFiber_append
    (M : Cipher P C S)
    (I : Finset S)
    (u v : List P) :
    M.advanceFiber I (u ++ v) =
      M.advanceFiber
        (M.advanceFiber I u) v := by
  ext x
  simp [advanceFiber, M.runState_append]

/-- The fiber after `u ++ v` is obtained by advancing the fiber after `u`
by `v`. -/
theorem prefixFiberStates_append
    (M : Cipher P C S)
    (u v : List P) :
    M.prefixFiberStates (u ++ v) =
      M.advanceFiber
        (M.prefixFiberStates u) v := by
  ext x
  simp [prefixFiberStates, advanceFiber, M.runState_append]

/-- The edge operation of the prefix-fiber graph. -/
def prefixFiberStep
    (M : Cipher P C S)
    (I : Finset S)
    (a : P) :
    Finset S :=
  M.advanceFiber I [a]

/-- Appending one plaintext symbol follows the corresponding edge of the
prefix-fiber graph. -/
theorem prefixFiberStates_append_singleton
    (M : Cipher P C S)
    (u : List P)
    (a : P) :
    M.prefixFiberStates (u ++ [a]) =
      M.prefixFiberStep
        (M.prefixFiberStates u) a := by
  exact M.prefixFiberStates_append u [a]

/-- The reachable vertices of the prefix-fiber graph. -/
def ReachablePrefixFibers
    (M : Cipher P C S) :
    Set (Finset S) :=
  Set.range M.prefixFiberStates

/-- The reachable prefix-fiber graph has finitely many vertices. -/
theorem reachablePrefixFibers_finite
    (M : Cipher P C S) :
    M.ReachablePrefixFibers.Finite := by
  classical
  exact Set.toFinite _

/-! ## Prefix equivalence and graph classes -/

/-- Prefixes are fiber-equivalent when they reach the same vertex of the
prefix-fiber graph. -/
def PrefixFiberEquivalent
    (M : Cipher P C S)
    (u v : List P) : Prop :=
  M.prefixFiberStates u =
    M.prefixFiberStates v

/-- Fiber equivalence is an equivalence relation on plaintext prefixes. -/
def prefixFiberSetoid
    (M : Cipher P C S) :
    Setoid (List P) where
  r :=
    M.PrefixFiberEquivalent

  iseqv := by
    constructor

    · intro u
      rfl

    · intro u v huv
      exact huv.symm

    · intro u v w huv hvw
      exact huv.trans hvw

/-- Prefixes modulo equality of their reachable state fibers. -/
abbrev PrefixFiberQuotient
    (M : Cipher P C S) :=
  Quotient M.prefixFiberSetoid

/-- Fiber equivalence is a right congruence: a common continuation preserves
it. -/
theorem PrefixFiberEquivalent.append_right
    (M : Cipher P C S)
    {u v : List P}
    (h : M.PrefixFiberEquivalent u v)
    (w : List P) :
    M.PrefixFiberEquivalent
      (u ++ w) (v ++ w) := by
  unfold PrefixFiberEquivalent at h ⊢

  rw [
    M.prefixFiberStates_append,
    M.prefixFiberStates_append,
    h
  ]

/-- The concrete fiber represented by a quotient class. -/
def prefixFiberClassMap
    (M : Cipher P C S) :
    M.PrefixFiberQuotient → Finset S :=
  Quotient.lift
    M.prefixFiberStates
    (by
      intro u v huv
      exact huv)

/-- Different prefix-fiber classes represent different finite state subsets. -/
theorem prefixFiberClassMap_injective
    (M : Cipher P C S) :
    Function.Injective
      M.prefixFiberClassMap := by
  intro q r

  refine Quotient.inductionOn₂ q r ?_
  intro u v huv

  apply Quotient.sound

  change
    M.prefixFiberStates u =
      M.prefixFiberStates v
    at huv

  exact huv

/-- The image of the class map is exactly the set of reachable graph
vertices. -/
theorem range_prefixFiberClassMap
    (M : Cipher P C S) :
    Set.range M.prefixFiberClassMap =
      M.ReachablePrefixFibers := by
  ext I
  constructor

  · rintro ⟨q, rfl⟩

    refine Quotient.inductionOn q ?_
    intro u

    exact ⟨u, rfl⟩

  · rintro ⟨u, rfl⟩

    exact
      ⟨Quotient.mk M.prefixFiberSetoid u,
        rfl⟩

/-! ## Future closure and good cone vertices -/

/-- The complete forward closure of a finite fiber. -/
def fiberFutureClosure
    (M : Cipher P C S)
    (I : Finset S) :
    Set S :=
  {x |
    ∃ s : S,
      s ∈ I ∧
        ∃ w : List P,
          M.runState s w = x}

/-- Advancing a fiber can only shrink its complete future closure. -/
theorem fiberFutureClosure_advance_subset
    (M : Cipher P C S)
    (I : Finset S)
    (w : List P) :
    M.fiberFutureClosure
        (M.advanceFiber I w) ⊆
      M.fiberFutureClosure I := by
  intro x hx

  rcases hx with
    ⟨s, hs, v, hsv⟩

  rcases
      (M.mem_advanceFiber I w s).1 hs
    with ⟨t, ht, hts⟩

  refine
    ⟨t, ht, w ++ v, ?_⟩

  rw [M.runState_append, hts]

  exact hsv

/-- A fiber is good when every pair of states in its complete future closure
is coherently related. -/
def GoodConeFiber
    (M : Cipher P C S)
    (I : Finset S) : Prop :=
  ∀ p : S,
    p ∈ M.fiberFutureClosure I →
      ∀ q : S,
        q ∈ M.fiberFutureClosure I →
          M.CoherentPair p q

/-- Goodness is monotone under shrinking the future closure. -/
theorem GoodConeFiber.mono
    (M : Cipher P C S)
    {I J : Finset S}
    (hgood : M.GoodConeFiber I)
    (hsub :
      M.fiberFutureClosure J ⊆
        M.fiberFutureClosure I) :
    M.GoodConeFiber J := by
  intro p hp q hq

  exact
    hgood p (hsub hp) q (hsub hq)

/-- Good cone vertices are forward closed in the prefix-fiber graph. -/
theorem GoodConeFiber.advance
    (M : Cipher P C S)
    {I : Finset S}
    (hgood : M.GoodConeFiber I)
    (w : List P) :
    M.GoodConeFiber
      (M.advanceFiber I w) := by
  exact
    GoodConeFiber.mono
      M hgood
      (M.fiberFutureClosure_advance_subset I w)

/-- The graph-theoretic good-vertex condition is exactly coherence of the
complete prefix-cone cipher. -/
theorem prefixConeCoherent_iff_goodConeFiber
    (M : Cipher P C S)
    (u : List P) :
    M.PrefixConeCoherent u ↔
      M.GoodConeFiber
        (M.prefixFiberStates u) := by
  rw [prefixConeCoherent_iff M u]

  constructor

  · intro h p hp q hq

    rcases hp with
      ⟨p₀, hp₀, v, hpv⟩

    rcases
        (M.mem_prefixFiberStates u p₀).1 hp₀
      with ⟨s, hs⟩

    rcases hq with
      ⟨q₀, hq₀, w, hqw⟩

    rcases
        (M.mem_prefixFiberStates u q₀).1 hq₀
      with ⟨t, ht⟩

    have hpstate :
        M.prefixConeState u (s, v) = p := by
      unfold prefixConeState

      rw [M.runState_append, hs]

      exact hpv

    have hqstate :
        M.prefixConeState u (t, w) = q := by
      unfold prefixConeState

      rw [M.runState_append, ht]

      exact hqw

    rw [← hpstate, ← hqstate]

    exact h s t v w

  · intro h s t v w

    apply h

    · refine
        ⟨M.runState s u,
          ?_, v, ?_⟩

      · exact
          (M.mem_prefixFiberStates
            u (M.runState s u)).2
            ⟨s, rfl⟩

      · unfold prefixConeState

        exact
          (M.runState_append s u v).symm

    · refine
        ⟨M.runState t u,
          ?_, w, ?_⟩

      · exact
          (M.mem_prefixFiberStates
            u (M.runState t u)).2
            ⟨t, rfl⟩

      · unfold prefixConeState

        exact
          (M.runState_append t u w).symm

/-- XGAK representability of a prefix cone can be read directly from the good
mark on its prefix-fiber graph vertex. -/
theorem prefixCone_hasXGAKRepresentation_iff_goodConeFiber
    (M : Cipher P C S)
    [Nonempty S]
    (u : List P) :
    HasXGAKRepresentation.{uP, uC, max uP uS, uC}
      (M.prefixConeCipher u) ↔
      M.GoodConeFiber
        (M.prefixFiberStates u) := by
  rw [
    prefixCone_hasXGAKRepresentation_iff M u,
    prefixConeCoherent_iff_goodConeFiber M u
  ]

/-- A good cone remains good after every common prefix extension. -/
theorem prefixConeCoherent_append
    (M : Cipher P C S)
    {u : List P}
    (hgood : M.PrefixConeCoherent u)
    (v : List P) :
    M.PrefixConeCoherent (u ++ v) := by
  rw [prefixConeCoherent_iff_goodConeFiber M (u ++ v)]
  rw [M.prefixFiberStates_append]

  exact
    GoodConeFiber.advance
      M
      ((prefixConeCoherent_iff_goodConeFiber M u).1
        hgood)
      v

/-! ## The coarser future-cone equivalence -/

/-- Two prefixes have the same complete future cone when their reached fibers
have the same forward closure. -/
def PrefixConeEquivalent
    (M : Cipher P C S)
    (u v : List P) : Prop :=
  M.fiberFutureClosure
      (M.prefixFiberStates u) =
    M.fiberFutureClosure
      (M.prefixFiberStates v)

/-- Fiber-equivalent prefixes necessarily have the same complete future cone. -/
theorem PrefixFiberEquivalent.toPrefixConeEquivalent
    (M : Cipher P C S)
    {u v : List P}
    (h : M.PrefixFiberEquivalent u v) :
    M.PrefixConeEquivalent u v := by
  unfold PrefixFiberEquivalent at h
  unfold PrefixConeEquivalent
  rw [h]

/-- Prefix-cone coherence depends only on the complete future closure, even
though cone equivalence need not itself define a deterministic quotient graph. -/
theorem prefixConeCoherent_iff_of_prefixConeEquivalent
    (M : Cipher P C S)
    {u v : List P}
    (h : M.PrefixConeEquivalent u v) :
    M.PrefixConeCoherent u ↔
      M.PrefixConeCoherent v := by
  rw [
    M.prefixConeCoherent_iff_goodConeFiber,
    M.prefixConeCoherent_iff_goodConeFiber
  ]

  unfold PrefixConeEquivalent at h
  unfold GoodConeFiber
  rw [h]

/-! ## Reset loops and bad cone cycles -/

/-- A nonempty word forming a loop at a finite prefix-fiber graph vertex. -/
def FiberResetWord
    (M : Cipher P C S)
    (I : Finset S)
    (r : List P) : Prop :=
  r ≠ [] ∧
    M.advanceFiber I r = I

/-- A reset word based at the graph vertex reached by `u`. -/
def PrefixFiberResetWord
    (M : Cipher P C S)
    (u r : List P) : Prop :=
  M.FiberResetWord
    (M.prefixFiberStates u) r

/-- A bad directed cycle in the reachable prefix-fiber graph. -/
def BadConeCycle
    (M : Cipher P C S) : Prop :=
  ∃ (u r : List P),
    ¬ M.PrefixConeCoherent u ∧
      M.PrefixFiberResetWord u r

/-- Every directed loop based at a bad cone vertex is excluded. -/
def NoBadConeCycles
    (M : Cipher P C S) : Prop :=
  ∀ (u r : List P),
    r ≠ [] →
    M.advanceFiber
        (M.prefixFiberStates u) r =
      M.prefixFiberStates u →
    M.PrefixConeCoherent u

/-- The positive and negative formulations of the cone-cycle obstruction are
equivalent. -/
theorem noBadConeCycles_iff
    (M : Cipher P C S) :
    M.NoBadConeCycles ↔
      ¬ M.BadConeCycle := by
  constructor

  · intro hno hbad

    rcases hbad with
      ⟨u, r, hnot,
        hnonempty, hreset⟩

    exact
      hnot
        (hno u r hnonempty hreset)

  · intro hnot u r hnonempty hreset
    by_contra hbad

    exact
      hnot
        ⟨u, r, hbad,
          hnonempty, hreset⟩

/-- A finite-fiber reset remains a reset after every power of its word. -/
theorem advanceFiber_wordPower_of_reset
    (M : Cipher P C S)
    (I : Finset S)
    {r : List P}
    (hreset :
      M.advanceFiber I r = I) :
    ∀ n : Nat,
      M.advanceFiber I (wordPower r n) = I
  | 0 => by
      simp [advanceFiber]

  | n + 1 => by
      rw [
        wordPower_succ,
        M.advanceFiber_append,
        hreset
      ]

      exact
        M.advanceFiber_wordPower_of_reset
          I hreset n

/-- Prefixes obtained by appending powers of a reset word represent the same
prefix-fiber class. -/
theorem prefixFiberEquivalent_append_resetPower
    (M : Cipher P C S)
    {u r : List P}
    (hreset :
      M.PrefixFiberResetWord u r)
    (n : Nat) :
    M.PrefixFiberEquivalent
      u (u ++ wordPower r n) := by
  rcases hreset with
    ⟨_hnonempty, hreset⟩

  unfold PrefixFiberEquivalent

  rw [M.prefixFiberStates_append]

  exact
    (M.advanceFiber_wordPower_of_reset
      (M.prefixFiberStates u)
      hreset n).symm

/-- A bad cone cycle gives one recurrent non-XGAK prefix class and all powers
of its reset word remain in that class. -/
theorem badConeCycle_gives_recurrentPrefixClass
    (M : Cipher P C S)
    (hbad : M.BadConeCycle) :
    ∃ (u r : List P),
      ¬ M.PrefixConeCoherent u ∧
      r ≠ [] ∧
      ∀ n : Nat,
        M.PrefixFiberEquivalent
          u (u ++ wordPower r n) := by
  rcases hbad with
    ⟨u, r, hnot,
      hnonempty, hreset⟩

  refine
    ⟨u, r, hnot, hnonempty, ?_⟩

  intro n

  exact
    M.prefixFiberEquivalent_append_resetPower
      ⟨hnonempty, hreset⟩ n

/-! ## Finite graph theorem -/

/-- The segment of `u` beginning at `i` and ending before `j`. -/
private def fiberSegment
    (u : List P)
    (i j : Nat) :
    List P :=
  (u.drop i).take (j - i)

/-- Split an earlier prefix from a later prefix. -/
private theorem take_append_fiberSegment
    (u : List P)
    {i j : Nat}
    (hij : i ≤ j) :
    u.take i ++ fiberSegment u i j =
      u.take j := by
  simpa [
    fiberSegment,
    Nat.add_sub_of_le hij
  ] using
    (@List.take_add
      P u i (j - i)).symm

/-- The segment between two valid indices has positive length when the indices
are distinct and ordered. -/
private theorem length_fiberSegment
    (u : List P)
    {i j : Nat}
    (_hij : i ≤ j)
    (hj : j ≤ u.length) :
    (fiberSegment u i j).length =
      j - i := by
  have hle :
      j - i ≤ u.length - i :=
    Nat.sub_le_sub_right hj i

  simp [
    fiberSegment,
    List.length_take,
    List.length_drop,
    Nat.min_eq_left hle
  ]

/-- A repeated prefix-fiber vertex yields a reset loop.  If no bad cone cycle
exists, the repeated vertex is good, and goodness propagates through the
remaining suffix. -/
private theorem prefixConeCoherent_of_repeatedFibers
    (M : Cipher P C S)
    (hno : M.NoBadConeCycles)
    (u : List P)
    {i j : Nat}
    (hij : i < j)
    (hj : j ≤ u.length)
    (heq :
      M.prefixFiberStates (u.take i) =
        M.prefixFiberStates (u.take j)) :
    M.PrefixConeCoherent u := by
  let pre : List P :=
    u.take i

  let cycle : List P :=
    fiberSegment u i j

  have hsplit :
      pre ++ cycle = u.take j := by
    dsimp [pre, cycle]

    exact
      take_append_fiberSegment
        u (Nat.le_of_lt hij)

  have hcycleLength :
      cycle.length = j - i := by
    dsimp [cycle]

    exact
      length_fiberSegment
        u
        (Nat.le_of_lt hij)
        hj

  have hcycleNonempty :
      cycle ≠ [] := by
    apply List.ne_nil_of_length_pos

    rw [hcycleLength]

    exact
      Nat.sub_pos_of_lt hij

  have hreset :
      M.advanceFiber
          (M.prefixFiberStates pre)
          cycle =
        M.prefixFiberStates pre := by
    calc
      M.advanceFiber
          (M.prefixFiberStates pre)
          cycle
          =
        M.prefixFiberStates
          (pre ++ cycle) :=
        (M.prefixFiberStates_append
          pre cycle).symm

      _ =
        M.prefixFiberStates
          (u.take j) := by
        rw [hsplit]

      _ =
        M.prefixFiberStates
          (u.take i) :=
        heq.symm

      _ =
        M.prefixFiberStates pre :=
        rfl

  have hpre :
      M.PrefixConeCoherent pre :=
    hno pre cycle
      hcycleNonempty hreset

  have hsuffix :
      M.PrefixConeCoherent
        (pre ++ u.drop i) :=
    M.prefixConeCoherent_append
      hpre (u.drop i)

  have hu :
      pre ++ u.drop i = u := by
    dsimp [pre]

    exact
      List.take_append_drop i u

  simpa [hu] using hsuffix

/-- No bad cycle in the finite reachable prefix-fiber graph implies that all
sufficiently long prefix cones are coherent.  A valid bound is the number of
all finite subsets of `S`. -/
theorem prefixConesEventuallyCoherent_of_noBadConeCycles
    (M : Cipher P C S)
    (hno : M.NoBadConeCycles) :
    M.PrefixConesEventuallyCoherent := by
  classical

  let N : Nat :=
    Fintype.card (S → Bool)

  refine ⟨N, ?_⟩
  intro u hu

  let fiberAt :
      Fin (N + 1) → (S → Bool) :=
    fun k =>
      fiberCode
        (M.prefixFiberStates
          (u.take k.1))

  have hcard :
      Fintype.card (S → Bool) <
        Fintype.card (Fin (N + 1)) := by
    simp [N]

  rcases
      Fintype.exists_ne_map_eq_of_card_lt
        fiberAt hcard
    with ⟨i, j, hij, hfiber⟩

  have hvals :
      i.1 ≠ j.1 := by
    intro h
    apply hij
    exact Fin.ext h

  have hiBound :
      i.1 ≤ u.length := by
    have hiN : i.1 ≤ N :=
      Nat.lt_succ_iff.mp i.2

    exact
      Nat.le_trans hiN hu

  have hjBound :
      j.1 ≤ u.length := by
    have hjN : j.1 ≤ N :=
      Nat.lt_succ_iff.mp j.2

    exact
      Nat.le_trans hjN hu

  have hcode :
      fiberCode
          (M.prefixFiberStates (u.take i.1)) =
        fiberCode
          (M.prefixFiberStates (u.take j.1)) := by
    simpa [fiberAt] using hfiber

  have heq :
      M.prefixFiberStates (u.take i.1) =
        M.prefixFiberStates (u.take j.1) :=
    fiberCode_injective hcode

  by_cases hijlt : i.1 < j.1

  · exact
      prefixConeCoherent_of_repeatedFibers
        M hno u
        hijlt hjBound heq

  · have hji : j.1 ≤ i.1 :=
      Nat.le_of_not_gt hijlt

    have hjilt : j.1 < i.1 :=
      lt_of_le_of_ne
        hji hvals.symm

    exact
      prefixConeCoherent_of_repeatedFibers
        M hno u
        hjilt hiBound heq.symm

/-- Eventual coherent prefix cones exclude every bad graph cycle. -/
theorem noBadConeCycles_of_prefixConesEventuallyCoherent
    (M : Cipher P C S)
    (heventual :
      M.PrefixConesEventuallyCoherent) :
    M.NoBadConeCycles := by
  rcases heventual with
    ⟨N, hN⟩

  intro u r hnonempty hreset

  have hpowerLength :
      N ≤ (wordPower r N).length :=
    le_length_wordPower
      r hnonempty N

  have hlongLength :
      N ≤ (u ++ wordPower r N).length := by
    rw [List.length_append]

    exact
      Nat.le_trans
        hpowerLength
        (Nat.le_add_left
          (wordPower r N).length
          u.length)

  have hlong :
      M.PrefixConeCoherent
        (u ++ wordPower r N) :=
    hN (u ++ wordPower r N)
      hlongLength

  have hequiv :
      M.PrefixFiberEquivalent
        u (u ++ wordPower r N) :=
    M.prefixFiberEquivalent_append_resetPower
      ⟨hnonempty, hreset⟩ N

  have hconeEquiv :
      M.PrefixConeEquivalent
        u (u ++ wordPower r N) :=
    PrefixFiberEquivalent.toPrefixConeEquivalent
      M hequiv

  exact
    (M.prefixConeCoherent_iff_of_prefixConeEquivalent
      hconeEquiv).2 hlong

/-- Exact finite graph characterization of eventual XGAK-representable prefix
cones. -/
theorem prefixConesEventuallyCoherent_iff_noBadConeCycles
    (M : Cipher P C S) :
    M.PrefixConesEventuallyCoherent ↔
      M.NoBadConeCycles := by
  constructor

  · exact
      M.noBadConeCycles_of_prefixConesEventuallyCoherent

  · exact
      M.prefixConesEventuallyCoherent_of_noBadConeCycles

/-- The equivalent statement phrased directly using XGAK representations. -/
theorem eventuallyPrefixIndexedXGAK_iff_noBadConeCycles
    (M : Cipher P C S)
    [Nonempty S] :
    (∃ N : Nat,
      M.PrefixIndexedXGAKAfter N) ↔
      M.NoBadConeCycles := by
  rw [M.exists_prefixIndexedXGAKAfter_iff]

  exact
    M.prefixConesEventuallyCoherent_iff_noBadConeCycles

end PrefixFiberGraph

end Cipher
end IsomorphicCipher
