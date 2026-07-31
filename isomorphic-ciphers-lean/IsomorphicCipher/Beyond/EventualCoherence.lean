import IsomorphicCipher.Isomorphism.Coherent

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeDrop

set_option autoImplicit false

universe uP uC uS

namespace IsomorphicCipher
namespace Cipher

variable
  {P : Type uP}
  {C : Type uC}
  {S : Type uS}

/-!
# Eventual coherence from determining pair cycles

Perfect isomorphism permits the witnessing ciphertext permutation to depend on
the complete plaintext word. A prefix removes this freedom once its ciphertext
determines the permutation uniquely.

For a finite state space, a sufficiently long synchronous run of two states
must repeat a state pair. If every such pair cycle has a determining
ciphertext, the repeated pair is coherently equivalent. Coherence is preserved
by all later transitions, yielding a uniform eventual-coherence bound.
-/

/-! ## Ciphertexts that determine a permutation -/

/-- A ciphertext list determines a permutation of `C` when two permutations
that act identically on the list must be equal everywhere. -/
def DeterminesPerm
    (ct : List C) : Prop :=
  ∀ σ τ : Equiv.Perm C,
    ct.map σ = ct.map τ →
      σ = τ

/-- Equality of two mapped lists implies pointwise equality at every element
occurring in the original list. -/
private theorem eq_on_mem_of_map_eq_map
    {α : Type uP}
    {β : Type uC}
    (f g : α → β) :
    ∀ (ct : List α),
      ct.map f = ct.map g →
      ∀ x, x ∈ ct → f x = g x
  | [], _, x, hx => by
      simp at hx

  | y :: ys, hmap, x, hx => by
      have hhead :
          f y = g y :=
        (List.cons.inj hmap).1

      have htail :
          ys.map f = ys.map g :=
        (List.cons.inj hmap).2

      rcases List.mem_cons.mp hx with hxy | hx
      · subst x
        exact hhead

      · exact
          eq_on_mem_of_map_eq_map
            f g ys htail x hx

/-- A list containing every ciphertext symbol determines every ciphertext
permutation. -/
theorem determinesPerm_of_forall_mem
    (ct : List C)
    (hmem : ∀ c : C, c ∈ ct) :
    DeterminesPerm ct := by
  intro σ τ hmap
  apply Equiv.ext
  intro c

  exact
    eq_on_mem_of_map_eq_map
      σ τ ct hmap c (hmem c)

/-! ## Coherent equivalence of a pair of states -/

/-- Two states are coherently equivalent when one fixed ciphertext
permutation relates their encryptions for every plaintext word.
This is like coherent perfect isomorphism,
but limited to a single pair of initial states. -/
def CoherentPair
    (M : Cipher P C S)
    (s t : S) : Prop :=
  ∃ σ : Equiv.Perm C,
    ∀ w : List P,
      M.encrypt t w =
        (M.encrypt s w).map σ

/-- Coherent equivalence of a state pair is preserved by processing one
plaintext symbol synchronously from both states. -/
theorem CoherentPair.step
    (M : Cipher P C S)
    {s t : S}
    (h : M.CoherentPair s t)
    (a : P) :
    M.CoherentPair
      (M.step s a)
      (M.step t a) := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  intro w

  have hw := hσ (a :: w)

  simp only [
    Cipher.encrypt_cons,
    List.map_cons
  ] at hw

  exact (List.cons.inj hw).2

/-- Coherent equivalence is preserved after processing any common plaintext
word. -/
theorem CoherentPair.runState
    (M : Cipher P C S)
    {s t : S}
    (h : M.CoherentPair s t)
    (u : List P) :
    M.CoherentPair
      (M.runState s u)
      (M.runState t u) := by
  induction u generalizing s t with
  | nil =>
      simpa using h

  | cons a u ih =>
      simp only [Cipher.runState_cons]

      exact
        ih
          (CoherentPair.step M h a)

/-- A plaintext prefix is considered "determining" from state `s` when the ciphertext
emitted on that prefix fully determines the ciphertext permutation. -/
def DeterminingPrefix
    (M : Cipher P C S)
    (s : S)
    (u : List P) : Prop :=
  DeterminesPerm (M.encrypt s u)

/-! ## A determining prefix locks the pathwise permutation -/

/-- Under perfect isomorphism, once a prefix plaintext determines the
permutation, the residual states after that prefix are coherently equivalent.

Perfect isomorphism supplies one permutation for the prefix and potentially a
different permutation for each extension. Equality of the prefix portions
forces all those permutations to coincide.
-/
theorem coherentPair_after_determiningPrefix
    (M : Cipher P C S)
    (hperfect : M.PerfectlyIsomorphic)
    {s t : S}
    {u : List P}
    (hdet : M.DeterminingPrefix s u) :
    M.CoherentPair
      (M.runState s u)
      (M.runState t u) := by
  rcases hperfect s t u with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  intro v

  rcases
      hperfect s t (u ++ v)
    with ⟨τ, hτ⟩

  have hτ' := hτ

  rw [
    M.encrypt_append,
    M.encrypt_append,
    List.map_append
  ] at hτ'

  have hparts :
      M.encrypt t u =
          (M.encrypt s u).map τ ∧
        M.encrypt (M.runState t u) v =
          (M.encrypt (M.runState s u) v).map τ := by
    apply List.append_inj hτ'

    simp

  have hστ :
      σ = τ := by
    apply hdet σ τ

    exact
      hσ.symm.trans hparts.1

  simpa [hστ] using hparts.2

/-! ## Eventual coherence and the pair-cycle condition -/

/- TODO: Explain this property better -/
/-- Every synchronous nonempty cycle of a state pair emits a determining
ciphertext from its first component. -/
def PairCyclesAreDetermining
    (M : Cipher P C S) : Prop :=
  ∀ (s t : S) (u : List P),
    u ≠ [] →
    M.runState s u = s →
    M.runState t u = t →
    M.DeterminingPrefix s u

/-- A cipher is eventually coherent if after some uniform finite prefix length,
every synchronously reached pair of states is coherently equivalent. -/
def EventuallyCoherent
    (M : Cipher P C S) : Prop :=
  ∃ N : Nat,
    ∀ (s t : S) (u : List P),
      N ≤ u.length →
      M.CoherentPair
        (M.runState s u)
        (M.runState t u)

/-! ## List segments between two prefix lengths -/

/-- The segment of `u` beginning at position `i` and ending before position
`j`. -/
private def segment
    (u : List P)
    (i j : Nat) :
    List P :=
  (u.drop i).take (j - i)

/-- Splitting a prefix at an earlier index. -/
private theorem take_append_segment
    (u : List P)
    {i j : Nat}
    (hij : i ≤ j) :
    u.take i ++ segment u i j =
      u.take j := by
  simpa [segment, Nat.add_sub_of_le hij] using
    (@List.take_add P u i (j - i)).symm

/-- Length of the segment between two valid indices. -/
private theorem length_segment
    (u : List P)
    {i j : Nat}
    (_ : i ≤ j)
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

/-! ## A repeated synchronous pair yields coherence -/

/-- If two prefix lengths reach the same synchronous state pair and the
intervening nonempty cycle is determining, then the final pair after the whole
word is coherent. -/
theorem coherentPair_of_repeated_prefixes
    [Fintype S]
    (M : Cipher P C S)
    (hperfect : M.PerfectlyIsomorphic)
    (hcycles : M.PairCyclesAreDetermining)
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
    exact Nat.sub_pos_of_lt hij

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
          (M.runState_append s pre cycle).symm

      _ = M.runState s (u.take j) := by
        rw [hsplit]

      _ = M.runState s (u.take i) :=
        hsPair.symm

      _ = M.runState s pre :=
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
          (M.runState_append t pre cycle).symm

      _ = M.runState t (u.take j) := by
        rw [hsplit]

      _ = M.runState t (u.take i) :=
        htPair.symm

      _ = M.runState t pre :=
        rfl

  have hdet :
      M.DeterminingPrefix
        (M.runState s pre)
        cycle :=
    hcycles
      (M.runState s pre)
      (M.runState t pre)
      cycle
      hcycleNonempty
      hsReturn
      htReturn

  have hcycleCoherent :
      M.CoherentPair
        (M.runState
          (M.runState s pre)
          cycle)
        (M.runState
          (M.runState t pre)
          cycle) :=
    coherentPair_after_determiningPrefix
      M hperfect hdet

  have hprefixCoherent :
      M.CoherentPair
        (M.runState s pre)
        (M.runState t pre) := by
    simpa [hsReturn, htReturn] using
      hcycleCoherent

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
    exact List.take_append_drop i u

  simpa only [
    ← M.runState_append,
    hu
  ] using hsuffixCoherent

/-! ## Main finite-state theorem -/

/-- In a finite perfectly isomorphic cipher, determining every synchronous
pair cycle implies eventual coherence.

A uniform valid bound is the number of synchronous state pairs,
`Fintype.card (S × S)`.
-/
theorem eventuallyCoherent_of_perfect_of_pairCyclesAreDetermining
    [Fintype S]
    (M : Cipher P C S)
    (hperfect : M.PerfectlyIsomorphic)
    (hcycles : M.PairCyclesAreDetermining) :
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
    exact Fin.ext h

  have hiBound :
      i.1 ≤ u.length := by
    have hiN : i.1 ≤ N :=
      Nat.lt_succ_iff.mp i.2
    exact Nat.le_trans hiN hu

  have hjBound :
      j.1 ≤ u.length := by
    have hjN : j.1 ≤ N :=
      Nat.lt_succ_iff.mp j.2
    exact Nat.le_trans hjN hu

  have hpair :
      (M.runState s (u.take i.1),
        M.runState t (u.take i.1)) =
      (M.runState s (u.take j.1),
        M.runState t (u.take j.1)) := by
    simpa [pairAt] using hpairAt

  by_cases hijlt : i.1 < j.1

  · exact
      coherentPair_of_repeated_prefixes
        M hperfect hcycles s t u
        hijlt
        hjBound
        hpair

  · have hji :
        j.1 ≤ i.1 :=
      Nat.le_of_not_gt hijlt

    have hjilt :
        j.1 < i.1 :=
      lt_of_le_of_ne hji hvals.symm

    exact
      coherentPair_of_repeated_prefixes
        M hperfect hcycles s t u
        hjilt
        hiBound
        hpair.symm

end Cipher
end IsomorphicCipher
