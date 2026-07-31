import IsomorphicCipher.Beyond.EventualCoherence
import IsomorphicCipher.Equivalence.Representability

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeDrop

set_option autoImplicit false

universe uP uC uS uX

namespace IsomorphicCipher
namespace Cipher

variable
  {P : Type uP}
  {C : Type uC}
  {S : Type uS}

/-!
# Prefix fibers, noncoherent pair cycles, and XGAK components

This file separates three related notions.

1. `PrefixFiberCoherent M u` says that all states obtained from the original
   state family after the *same* prefix `u` are coherently equivalent.

2. `PrefixConeCoherent M u` says that the complete derivative closure beyond
   `u` is coherently perfectly isomorphic.  This is the exact condition under
   which the full future cone after `u` has an ordinary XGAK representation.

3. A noncoherent pair cycle is a noncoherent state pair together with a
   nonempty word returning both states.  Such a word is a pair-reset word and
   identifies infinitely many prefixes in the synchronous pair automaton.

For finite state spaces, incoherence is confined to a uniformly bounded
same-prefix region exactly when there are no noncoherent pair cycles.

A pair-reset word is weaker than a reset of the entire prefix fiber.  In
particular, a noncoherent pair-reset class cannot itself be jointly represented
by one XGAK: every pair of decks in one XGAK is coherently related.  Global
prefix-reset words, on the other hand, preserve the full future cone and hence
allow prefix-indexed XGAK components to be quotiented by those resets.
-/

/-! ## Powers of a plaintext word -/

/-- Concatenate `w` with itself `n` times. -/
def wordPower
    (w : List P) :
    Nat → List P
  | 0 =>
      []

  | n + 1 =>
      w ++ wordPower w n

@[simp]
theorem wordPower_zero
    (w : List P) :
    wordPower w 0 = [] :=
  rfl

@[simp]
theorem wordPower_succ
    (w : List P)
    (n : Nat) :
    wordPower w (n + 1) =
      w ++ wordPower w n :=
  rfl

/-- A state-return word returns the state after every positive or zero power. -/
theorem runState_wordPower_of_return
    (M : Cipher P C S)
    {s : S}
    {w : List P}
    (hreturn :
      M.runState s w = s) :
    ∀ n : Nat,
      M.runState s (wordPower w n) = s
  | 0 => by
      rfl

  | n + 1 => by
      rw [
        wordPower_succ,
        M.runState_append,
        hreturn
      ]

      exact
        runState_wordPower_of_return
          M hreturn n

/-- A power of a nonempty word has length at least its exponent. -/
theorem le_length_wordPower
    (w : List P)
    (hnonempty : w ≠ []) :
    ∀ n : Nat,
      n ≤ (wordPower w n).length
  | 0 => by
      simp

  | n + 1 => by
      have hlength :
          1 ≤ w.length := by
        cases w with
        | nil =>
            exact (hnonempty rfl).elim

        | cons a w =>
            simp

      have hind :
          n ≤ (wordPower w n).length :=
        le_length_wordPower w hnonempty n

      have hadd :=
        Nat.add_le_add hlength hind

      simpa [
        wordPower_succ,
        List.length_append,
        Nat.succ_eq_add_one,
        Nat.add_comm
      ] using hadd

/-! ## Noncoherent pair cycles -/

/-- A nonempty word that returns both members of a synchronous state pair. -/
def PairResetWord
    (M : Cipher P C S)
    (s t : S)
    (w : List P) : Prop :=
  w ≠ [] ∧
    M.runState s w = s ∧
    M.runState t w = t

/-- A synchronous cycle whose state pair is not coherently equivalent. -/
def NoncoherentPairCycle
    (M : Cipher P C S) : Prop :=
  ∃ (s t : S) (w : List P),
    ¬ M.CoherentPair s t ∧
      M.PairResetWord s t w

/-- There is no synchronous nonempty cycle based at a noncoherent pair. -/
def NoNoncoherentPairCycles
    (M : Cipher P C S) : Prop :=
  ∀ (s t : S) (w : List P),
    w ≠ [] →
    M.runState s w = s →
    M.runState t w = t →
    M.CoherentPair s t

theorem noNoncoherentPairCycles_iff
    (M : Cipher P C S) :
    M.NoNoncoherentPairCycles ↔
      ¬ M.NoncoherentPairCycle := by
  constructor

  · intro hno hcycle
    rcases hcycle with
      ⟨s, t, w, hnoncoherent,
        hnonempty, hs, ht⟩

    exact
      hnoncoherent
        (hno s t w hnonempty hs ht)

  · intro hnot s t w hnonempty hs ht
    by_contra hnoncoherent

    exact
      hnot
        ⟨s, t, w, hnoncoherent,
          hnonempty, hs, ht⟩

/-! ## Eventual coherence implies absence of noncoherent cycles -/

/-- If incoherence is confined to a finite prefix, a noncoherent pair cannot
lie on a synchronous cycle.  Repeating the cycle past the eventual bound would
return to the same noncoherent pair. -/
theorem noNoncoherentPairCycles_of_eventuallyCoherent
    (M : Cipher P C S)
    (heventual :
      M.EventuallyCoherent) :
    M.NoNoncoherentPairCycles := by
  rcases heventual with ⟨N, hN⟩

  intro s t w hnonempty hs ht

  have hlength :
      N ≤ (wordPower w N).length :=
    le_length_wordPower
      w hnonempty N

  have hcoherent :=
    hN s t (wordPower w N) hlength

  have hsPower :
      M.runState s (wordPower w N) = s :=
    runState_wordPower_of_return
      M hs N

  have htPower :
      M.runState t (wordPower w N) = t :=
    runState_wordPower_of_return
      M ht N

  simpa [hsPower, htPower] using
    hcoherent

/-! ## Extracting a cycle from a repeated pair of prefixes -/

/-- The segment of `u` beginning at `i` and ending immediately before `j`. -/
private def segment
    (u : List P)
    (i j : Nat) :
    List P :=
  (u.drop i).take (j - i)

/-- Split the prefix of length `j` into the prefix of length `i` and the
intervening segment. -/
private theorem take_append_segment
    (u : List P)
    {i j : Nat}
    (hij : i ≤ j) :
    u.take i ++ segment u i j =
      u.take j := by
  simpa [
    segment,
    Nat.add_sub_of_le hij
  ] using
    (@List.take_add
      P u i (j - i)).symm

/-- The intervening segment has the expected length. -/
private theorem length_segment
    (u : List P)
    {i j : Nat}
    (_hij : i ≤ j)
    (hj : j ≤ u.length) :
    (segment u i j).length =
      j - i := by
  have hle :
      j - i ≤ u.length - i :=
    Nat.sub_le_sub_right hj i

  simp [
    segment,
    List.length_take,
    List.length_drop,
    Nat.min_eq_left hle
  ]

/- TODO: Duplicate? -/
/-- A repeated synchronous pair of prefixes yields a pair-reset word.  If
noncoherent pair cycles are excluded, the repeated pair is coherent, and
coherence propagates through the remaining suffix. -/
private theorem coherentPair_of_repeated_prefixes_alt
    (M : Cipher P C S)
    (hno :
      M.NoNoncoherentPairCycles)
    (s t : S)
    (u : List P)
    {i j : Nat}
    (hij : i < j)
    (hj : j ≤ u.length)
    (hpair :
      (M.runState s (u.take i),
        M.runState t (u.take i)) =
      (M.runState s (u.take j),
        M.runState t (u.take j))) :
    M.CoherentPair
      (M.runState s u)
      (M.runState t u) := by
  let pre : List P :=
    u.take i

  let cycle : List P :=
    segment u i j

  have hsplit :
      pre ++ cycle =
        u.take j := by
    dsimp [pre, cycle]

    exact
      take_append_segment
        u (Nat.le_of_lt hij)

  have hcycleLength :
      cycle.length =
        j - i := by
    dsimp [cycle]

    exact
      length_segment
        u
        (Nat.le_of_lt hij)
        hj

  have hcycleNonempty :
      cycle ≠ [] := by
    apply List.ne_nil_of_length_pos

    rw [hcycleLength]

    exact
      Nat.sub_pos_of_lt hij

  have hsPair :
      M.runState s (u.take i) =
        M.runState s (u.take j) :=
    congrArg Prod.fst hpair

  have htPair :
      M.runState t (u.take i) =
        M.runState t (u.take j) :=
    congrArg Prod.snd hpair

  have hsReturn :
      M.runState
          (M.runState s pre)
          cycle =
        M.runState s pre := by
    calc
      M.runState
          (M.runState s pre)
          cycle
          =
        M.runState s (pre ++ cycle) :=
          (M.runState_append
            s pre cycle).symm

      _ =
        M.runState s (u.take j) := by
          rw [hsplit]

      _ =
        M.runState s (u.take i) :=
          hsPair.symm

      _ =
        M.runState s pre :=
          rfl

  have htReturn :
      M.runState
          (M.runState t pre)
          cycle =
        M.runState t pre := by
    calc
      M.runState
          (M.runState t pre)
          cycle
          =
        M.runState t (pre ++ cycle) :=
          (M.runState_append
            t pre cycle).symm

      _ =
        M.runState t (u.take j) := by
          rw [hsplit]

      _ =
        M.runState t (u.take i) :=
          htPair.symm

      _ =
        M.runState t pre :=
          rfl

  have hprefixCoherent :
      M.CoherentPair
        (M.runState s pre)
        (M.runState t pre) :=
    hno
      (M.runState s pre)
      (M.runState t pre)
      cycle
      hcycleNonempty
      hsReturn
      htReturn

  have hsuffixCoherent :
      M.CoherentPair
        (M.runState
          (M.runState s pre)
          (u.drop i))
        (M.runState
          (M.runState t pre)
          (u.drop i)) :=
    CoherentPair.runState
      M
      hprefixCoherent
      (u.drop i)

  have hu :
      pre ++ u.drop i = u := by
    dsimp [pre]

    exact
      List.take_append_drop i u

  simpa only [
    ← M.runState_append,
    hu
  ] using hsuffixCoherent

/-! ## No noncoherent cycles imply eventual coherence -/

/-- In a finite state space, absence of noncoherent pair cycles implies a
uniform eventual-coherence bound.  A valid bound is the number of synchronous
state pairs. -/
theorem eventuallyCoherent_of_noNoncoherentPairCycles
    [Fintype S]
    (M : Cipher P C S)
    (hno :
      M.NoNoncoherentPairCycles) :
    M.EventuallyCoherent := by
  classical

  let N : Nat :=
    Fintype.card (S × S)

  refine ⟨N, ?_⟩
  intro s t u hu

  let pairAt :
      Fin (N + 1) → S × S :=
    fun k =>
      (M.runState s (u.take k.1),
        M.runState t (u.take k.1))

  have hcard :
      Fintype.card (S × S) <
        Fintype.card (Fin (N + 1)) := by
    simp [N]

  rcases
      Fintype.exists_ne_map_eq_of_card_lt
        pairAt hcard
    with ⟨i, j, hij, hpairAt⟩

  have hvals :
      i.1 ≠ j.1 := by
    intro h

    apply hij

    exact
      Fin.ext h

  have hiBound :
      i.1 ≤ u.length := by
    have hiN :
        i.1 ≤ N :=
      Nat.lt_succ_iff.mp i.2

    exact
      Nat.le_trans hiN hu

  have hjBound :
      j.1 ≤ u.length := by
    have hjN :
        j.1 ≤ N :=
      Nat.lt_succ_iff.mp j.2

    exact
      Nat.le_trans hjN hu

  have hpair :
      (M.runState s (u.take i.1),
        M.runState t (u.take i.1)) =
      (M.runState s (u.take j.1),
        M.runState t (u.take j.1)) := by
    simpa [pairAt] using hpairAt

  by_cases hijlt :
      i.1 < j.1

  · exact
      coherentPair_of_repeated_prefixes_alt
        M hno s t u
        hijlt
        hjBound
        hpair

  · have hji :
        j.1 ≤ i.1 :=
      Nat.le_of_not_gt hijlt

    have hjilt :
        j.1 < i.1 :=
      lt_of_le_of_ne
        hji hvals.symm

    exact
      coherentPair_of_repeated_prefixes_alt
        M hno s t u
        hjilt
        hiBound
        hpair.symm

/-- Exact finite-state graph characterization: incoherence is confined to a
uniformly bounded prefix exactly when the synchronous pair graph contains no
noncoherent directed cycle. -/
theorem eventuallyCoherent_iff_noNoncoherentPairCycles
    [Fintype S]
    (M : Cipher P C S) :
    M.EventuallyCoherent ↔
      M.NoNoncoherentPairCycles := by
  constructor

  · exact
      M.noNoncoherentPairCycles_of_eventuallyCoherent

  · exact
      M.eventuallyCoherent_of_noNoncoherentPairCycles

/-- Terminological alias for the left side of the graph characterization. -/
def IncoherenceConfinedToFinitePrefix
    (M : Cipher P C S) : Prop :=
  M.EventuallyCoherent

theorem incoherenceConfinedToFinitePrefix_iff_noNoncoherentPairCycles
    [Fintype S]
    (M : Cipher P C S) :
    M.IncoherenceConfinedToFinitePrefix ↔
      M.NoNoncoherentPairCycles :=
  M.eventuallyCoherent_iff_noNoncoherentPairCycles

/-! ## Same-prefix coherent fibers -/

/-- All initial states, after one common prefix, form a coherent family of
complete future behaviors. -/
def PrefixFiberCoherent
    (M : Cipher P C S)
    (u : List P) : Prop :=
  ∀ s t : S,
    M.CoherentPair
      (M.runState s u)
      (M.runState t u)

/-- The existing eventual-coherence predicate is exactly eventual coherence
of every same-prefix fiber. -/
theorem eventuallyCoherent_iff_prefixFiberCoherent
    (M : Cipher P C S) :
    M.EventuallyCoherent ↔
      ∃ N : Nat,
        ∀ u : List P,
          N ≤ u.length →
            M.PrefixFiberCoherent u := by
  constructor

  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro u hu s t
    exact hN s t u hu

  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro s t u hu
    exact hN u hu s t

/-- With no noncoherent pair cycles, sufficiently long prefixes index
coherent same-prefix fibers. -/
theorem prefixFibersCoherent_of_noNoncoherentPairCycles
    [Fintype S]
    (M : Cipher P C S)
    (hno :
      M.NoNoncoherentPairCycles) :
    ∃ N : Nat,
      ∀ u : List P,
        N ≤ u.length →
          M.PrefixFiberCoherent u := by
  exact
    (M.eventuallyCoherent_iff_prefixFiberCoherent).1
      (M.eventuallyCoherent_of_noNoncoherentPairCycles
        hno)

/-!
The preceding theorem is deliberately stated for same-prefix fibers rather
than autonomous XGAK ciphers.  An ordinary XGAK component must contain the
entire derivative closure of its initial states.  Coherence of states reached
after the same prefix does not by itself compare states reached after
*different* future continuations.

The following future-cone construction records the exact stronger condition.
-/

/-! ## Complete future cones and prefix-indexed XGAK components -/

/-- The state of the future cone after `u` represented by an original initial
state `s` and an additional continuation prefix `v`. -/
def prefixConeState
    (M : Cipher P C S)
    (u : List P)
    (q : S × List P) :
    S :=
  M.runState q.1 (u ++ q.2)

/-- The derivative-closed cipher consisting of every future state reachable
after a fixed prefix `u`.

The second state coordinate records the continuation already processed after
`u`, so the state space is closed under further plaintext steps. -/
def prefixConeCipher
    (M : Cipher P C S)
    (u : List P) :
    Cipher P C (S × List P) where
  output q a :=
    M.output
      (M.prefixConeState u q)
      a

  step q a :=
    (q.1, q.2 ++ [a])

@[simp]
theorem prefixConeState_step
    (M : Cipher P C S)
    (u v : List P)
    (s : S)
    (a : P) :
    M.prefixConeState
        u (s, v ++ [a]) =
      M.step
        (M.prefixConeState u (s, v))
        a := by
  unfold prefixConeState

  rw [
    ← List.append_assoc,
    M.runState_append
  ]

  rfl

/-- Encryption in the future-cone cipher is exactly encryption in `M` from
the corresponding reached state. -/
theorem prefixConeCipher_encrypt
    (M : Cipher P C S)
    (u : List P)
    (s : S)
    (v : List P) :
    ∀ w : List P,
      (M.prefixConeCipher u).encrypt
          (s, v) w =
        M.encrypt
          (M.prefixConeState u (s, v))
          w := by
  intro w

  induction w generalizing s v with
  | nil =>
      rfl

  | cons a w ih =>
      simp only [
        Cipher.encrypt_cons,
        prefixConeCipher
      ]

      change
        M.output
            (M.prefixConeState u (s, v))
            a ::
          (M.prefixConeCipher u).encrypt
            (s, v ++ [a]) w =
        M.output
            (M.prefixConeState u (s, v))
            a ::
          M.encrypt
            (M.step
              (M.prefixConeState u (s, v))
              a)
            w

      rw [ih]
      rw [M.prefixConeState_step u v s a]

/-- The complete future cone after `u` is coherent. -/
def PrefixConeCoherent
    (M : Cipher P C S)
    (u : List P) : Prop :=
  (M.prefixConeCipher u).CoherentlyPerfectlyIsomorphic

/-- Concrete statewise characterization of future-cone coherence. -/
theorem prefixConeCoherent_iff
    (M : Cipher P C S)
    (u : List P) :
    M.PrefixConeCoherent u ↔
      ∀ (s t : S) (v w : List P),
        M.CoherentPair
          (M.prefixConeState u (s, v))
          (M.prefixConeState u (t, w)) := by
  unfold PrefixConeCoherent
  unfold CoherentlyPerfectlyIsomorphic
  unfold CoherentPair

  constructor

  · intro h s t v w

    rcases
        h (s, v) (t, w)
      with ⟨σ, hσ⟩

    refine ⟨σ, ?_⟩
    intro z

    have hz :=
      hσ z

    rw [
      M.prefixConeCipher_encrypt,
      M.prefixConeCipher_encrypt
    ] at hz

    exact hz

  · intro h q r

    rcases q with ⟨s, v⟩
    rcases r with ⟨t, w⟩

    rcases
        h s t v w
      with ⟨σ, hσ⟩

    refine ⟨σ, ?_⟩
    intro z

    rw [
      M.prefixConeCipher_encrypt,
      M.prefixConeCipher_encrypt
    ]

    exact
      hσ z

/-- A complete future cone has an ordinary XGAK representation exactly when
it is coherent. -/
theorem prefixCone_hasXGAKRepresentation_iff
    (M : Cipher P C S)
    [Nonempty S]
    (u : List P) :
    (M.prefixConeCipher u).HasXGAKRepresentation.{uP, uC, max uP uS, uC} ↔
      M.PrefixConeCoherent u := by
  change
    (M.prefixConeCipher u).HasXGAKRepresentation.{uP, uC, max uP uS, uC} ↔
      (M.prefixConeCipher u).CoherentlyPerfectlyIsomorphic

  exact
    hasXGAKRepresentation_iff_coherentlyPerfectlyIsomorphic
      (M.prefixConeCipher u)

/-- After the bound `N`, every complete future cone is an XGAK component. -/
def PrefixIndexedXGAKAfter
    (M : Cipher P C S)
    (N : Nat) : Prop :=
  ∀ u : List P,
    N ≤ u.length →
      (M.prefixConeCipher u).HasXGAKRepresentation.{uP, uC, max uP uS, uC}

/-- The exact stronger hypothesis needed for prefix-indexed autonomous XGAK
components. -/
def PrefixConesEventuallyCoherent
    (M : Cipher P C S) : Prop :=
  ∃ N : Nat,
    ∀ u : List P,
      N ≤ u.length →
        M.PrefixConeCoherent u

theorem prefixIndexedXGAKAfter_iff_prefixConesCoherent
    (M : Cipher P C S)
    [Nonempty S]
    (N : Nat) :
    M.PrefixIndexedXGAKAfter N ↔
      ∀ u : List P,
        N ≤ u.length →
          M.PrefixConeCoherent u := by
  constructor

  · intro h u hu

    exact
      (M.prefixCone_hasXGAKRepresentation_iff
        u).1
        (h u hu)

  · intro h u hu

    exact
      (M.prefixCone_hasXGAKRepresentation_iff
        u).2
        (h u hu)

theorem exists_prefixIndexedXGAKAfter_iff
    (M : Cipher P C S)
    [Nonempty S] :
    (∃ N : Nat,
      M.PrefixIndexedXGAKAfter N) ↔
      M.PrefixConesEventuallyCoherent := by
  constructor

  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩

    exact
      (M.prefixIndexedXGAKAfter_iff_prefixConesCoherent
        N).1 hN

  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩

    exact
      (M.prefixIndexedXGAKAfter_iff_prefixConesCoherent
        N).2 hN

/-! ## Prefixes modulo pair-reset words -/

/-- The synchronous pair reached after processing a prefix. -/
def pairAfter
    (M : Cipher P C S)
    (s t : S)
    (u : List P) :
    S × S :=
  (M.runState s u,
    M.runState t u)

/-- Two prefixes are equivalent for a selected state pair when they reach the
same synchronous pair. -/
def PairPrefixEquivalent
    (M : Cipher P C S)
    (s t : S)
    (u v : List P) : Prop :=
  M.pairAfter s t u =
    M.pairAfter s t v

/-- Prefix equivalence for a selected state pair is an equivalence relation. -/
def pairPrefixSetoid
    (M : Cipher P C S)
    (s t : S) :
    Setoid (List P) where
  r :=
    M.PairPrefixEquivalent s t

  iseqv := by
    constructor

    · intro u
      rfl

    · intro u v huv
      exact huv.symm

    · intro u v w huv hvw
      exact huv.trans hvw

/-- Prefixes modulo equality of the reached synchronous pair. -/
abbrev PairPrefixQuotient
    (M : Cipher P C S)
    (s t : S) :=
  Quotient (M.pairPrefixSetoid s t)

/-- Pair-prefix equivalence is stable under a common continuation. -/
theorem PairPrefixEquivalent.append_right
    (M : Cipher P C S)
    {s t : S}
    {u v : List P}
    (h :
      M.PairPrefixEquivalent s t u v)
    (w : List P) :
    M.PairPrefixEquivalent
      s t (u ++ w) (v ++ w) := by
  unfold PairPrefixEquivalent pairAfter at h ⊢

  have hs :
      M.runState s u =
        M.runState s v :=
    congrArg Prod.fst h

  have ht :
      M.runState t u =
        M.runState t v :=
    congrArg Prod.snd h

  rw [
    M.runState_append,
    M.runState_append,
    M.runState_append,
    M.runState_append,
    hs,
    ht
  ]

/-- A word resets a selected pair after the prefix `u`. -/
def PairResetAfterPrefix
    (M : Cipher P C S)
    (s t : S)
    (u r : List P) : Prop :=
  r ≠ [] ∧
    M.runState
        (M.runState s u) r =
      M.runState s u ∧
    M.runState
        (M.runState t u) r =
      M.runState t u

/-- Appending a pair-reset word does not change the pair-prefix quotient
class. -/
theorem pairPrefixEquivalent_append_reset
    (M : Cipher P C S)
    {s t : S}
    {u r : List P}
    (hreset :
      M.PairResetAfterPrefix
        s t u r) :
    M.PairPrefixEquivalent
      s t u (u ++ r) := by
  rcases hreset with
    ⟨hnonempty, hs, ht⟩

  unfold PairPrefixEquivalent pairAfter

  rw [
    M.runState_append,
    M.runState_append,
    hs,
    ht
  ]

/-- Every power of a reset word represents the same pair-prefix class. -/
theorem pairPrefixEquivalent_append_resetPower
    (M : Cipher P C S)
    {s t : S}
    {u r : List P}
    (hreset :
      M.PairResetAfterPrefix
        s t u r)
    (n : Nat) :
    M.PairPrefixEquivalent
      s t u
      (u ++ wordPower r n) := by
  rcases hreset with
    ⟨hnonempty, hs, ht⟩

  unfold PairPrefixEquivalent pairAfter

  rw [
    M.runState_append,
    M.runState_append
  ]

  have hsPower :
      M.runState
          (M.runState s u)
          (wordPower r n) =
        M.runState s u :=
    runState_wordPower_of_return
      M hs n

  have htPower :
      M.runState
          (M.runState t u)
          (wordPower r n) =
        M.runState t u :=
    runState_wordPower_of_return
      M ht n

  rw [hsPower, htPower]

/-- Equality in the explicit pair-prefix quotient induced by a reset word. -/
theorem pairPrefixQuotient_mk_append_resetPower
    (M : Cipher P C S)
    {s t : S}
    {u r : List P}
    (hreset :
      M.PairResetAfterPrefix
        s t u r)
    (n : Nat) :
    Quotient.mk
        (M.pairPrefixSetoid s t) u =
      Quotient.mk
        (M.pairPrefixSetoid s t)
        (u ++ wordPower r n) := by
  apply Quotient.sound

  exact
    M.pairPrefixEquivalent_append_resetPower
      hreset n

/-- A noncoherent pair cycle supplies a nonempty reset modulus and infinitely
many equivalent prefixes in the pair automaton. -/
theorem noncoherentPairCycle_gives_reset_modulus
    (M : Cipher P C S)
    (hcycle :
      M.NoncoherentPairCycle) :
    ∃ (s t : S) (r : List P),
      ¬ M.CoherentPair s t ∧
      M.PairResetWord s t r ∧
      ∀ n : Nat,
        M.PairPrefixEquivalent
          s t [] (wordPower r n) := by
  rcases hcycle with
    ⟨s, t, r, hnoncoherent,
      hnonempty, hs, ht⟩

  refine
    ⟨s, t, r,
      hnoncoherent,
      ⟨hnonempty, hs, ht⟩,
      ?_⟩

  intro n

  unfold PairPrefixEquivalent pairAfter

  simp only [runState_nil]

  rw [
    runState_wordPower_of_return
      M hs n,
    runState_wordPower_of_return
      M ht n
  ]

/-! ## Why a noncoherent reset class is not one XGAK -/

/-- Two selected state behaviors are jointly realized as two initial decks of
one XGAK setting. -/
def PairJointlyRealizedByXGAK
    (M : Cipher P C S)
    (s t : S) : Prop :=
  ∃ (X : Type uX)
      (K : XGAK P C X)
      (D E : X ≃ C),
    (∀ w : List P,
      K.toCipher.encrypt D w =
        M.encrypt s w) ∧
    (∀ w : List P,
      K.toCipher.encrypt E w =
        M.encrypt t w)

/-- Any two behaviors jointly realized inside one XGAK are coherently
related. -/
theorem coherentPair_of_pairJointlyRealizedByXGAK
    (M : Cipher P C S)
    {s t : S}
    (h :
      PairJointlyRealizedByXGAK.{uP, uC, uS, uX}
        M s t) :
    M.CoherentPair s t := by
  rcases h with
    ⟨X, K, D, E, hD, hE⟩

  rcases
      XGAK.coherentlyPerfectlyIsomorphic
        K D E
    with ⟨σ, hσ⟩

  refine ⟨σ, ?_⟩
  intro w

  rw [
    ← hE w,
    ← hD w
  ]

  exact
    hσ w

/-- A noncoherent pair, cyclic or not, cannot be represented by two decks in
one common XGAK.  Thus a noncoherent reset modulus indexes repeated
noncoherent pair states; it does not turn that pair itself into an XGAK
component. -/
theorem not_pairJointlyRealizedByXGAK_of_not_coherentPair
    (M : Cipher P C S)
    {s t : S}
    (hnoncoherent :
      ¬ M.CoherentPair s t) :
    ¬ PairJointlyRealizedByXGAK.{uP, uC, uS, uX}
        M s t := by
  intro hrealize

  exact
    hnoncoherent
      (coherentPair_of_pairJointlyRealizedByXGAK
        M hrealize)

/-! ## Global prefix resets and quotienting actual XGAK components -/

/-- A nonempty word returning every state in the same-prefix fiber after `u`.
This is stronger than a pair-reset word. -/
def PrefixResetWord
    (M : Cipher P C S)
    (u r : List P) : Prop :=
  r ≠ [] ∧
    ∀ s : S,
      M.runState
          (M.runState s u) r =
        M.runState s u

/-- A global prefix reset leaves the reached state unchanged before every
further continuation. -/
theorem prefixConeState_append_reset
    (M : Cipher P C S)
    {u r : List P}
    (hreset :
      M.PrefixResetWord u r)
    (s : S)
    (v : List P) :
    M.prefixConeState
        (u ++ r) (s, v) =
      M.prefixConeState
        u (s, v) := by
  rcases hreset with
    ⟨_hnonempty, hreturn⟩

  unfold prefixConeState

  change
    M.runState s ((u ++ r) ++ v) =
      M.runState s (u ++ v)

  calc
    M.runState s ((u ++ r) ++ v)
        =
      M.runState
        (M.runState s (u ++ r)) v :=
      M.runState_append s (u ++ r) v

    _ =
      M.runState
        (M.runState
          (M.runState s u) r) v := by
        rw [M.runState_append]

    _ =
      M.runState
        (M.runState s u) v := by
        rw [hreturn s]

    _ =
      M.runState s (u ++ v) :=
      (M.runState_append s u v).symm

/-- The two future-cone ciphers before and after a global prefix reset produce
identical ciphertexts from corresponding states. -/
theorem prefixConeCipher_encrypt_append_reset
    (M : Cipher P C S)
    {u r : List P}
    (hreset :
      M.PrefixResetWord u r)
    (s : S)
    (v w : List P) :
    (M.prefixConeCipher
      (u ++ r)).encrypt (s, v) w =
    (M.prefixConeCipher
      u).encrypt (s, v) w := by
  rw [
    M.prefixConeCipher_encrypt,
    M.prefixConeCipher_encrypt,
    M.prefixConeState_append_reset
      hreset
  ]

/-- Global prefix-reset words preserve full future-cone coherence. -/
theorem prefixConeCoherent_append_reset_iff
    (M : Cipher P C S)
    {u r : List P}
    (hreset :
      M.PrefixResetWord u r) :
    M.PrefixConeCoherent
        (u ++ r) ↔
      M.PrefixConeCoherent u := by
  change
    (M.prefixConeCipher (u ++ r)).CoherentlyPerfectlyIsomorphic ↔
      (M.prefixConeCipher u).CoherentlyPerfectlyIsomorphic

  constructor

  · intro h q t

    rcases h q t with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    intro w

    rw [
      ← M.prefixConeCipher_encrypt_append_reset
        hreset q.1 q.2 w,
      ← M.prefixConeCipher_encrypt_append_reset
        hreset t.1 t.2 w
    ]

    exact
      hσ w

  · intro h q t

    rcases h q t with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    intro w

    rw [
      M.prefixConeCipher_encrypt_append_reset
        hreset q.1 q.2 w,
      M.prefixConeCipher_encrypt_append_reset
        hreset t.1 t.2 w
    ]

    exact
      hσ w

/-- Consequently, a global prefix reset identifies prefixes indexing genuine
autonomous XGAK components. -/
theorem prefixCone_hasXGAK_append_reset_iff
    (M : Cipher P C S)
    [Nonempty S]
    {u r : List P}
    (hreset :
      M.PrefixResetWord u r) :
    (M.prefixConeCipher
      (u ++ r)).HasXGAKRepresentation.{uP, uC, max uP uS, uC} ↔
    (M.prefixConeCipher
      u).HasXGAKRepresentation.{uP, uC, max uP uS, uC} := by
  rw [
    M.prefixCone_hasXGAKRepresentation_iff,
    M.prefixCone_hasXGAKRepresentation_iff
  ]

  exact
    M.prefixConeCoherent_append_reset_iff
      hreset

end Cipher
end IsomorphicCipher
