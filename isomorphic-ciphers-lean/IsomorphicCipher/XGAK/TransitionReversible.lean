import IsomorphicCipher.XGAK.Representation
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic

set_option autoImplicit false

universe uP uC uS uX

namespace IsomorphicCipher
namespace Cipher

variable {P : Type uP} {C : Type uC} {S : Type uS}

/-- Explicit words that undo arbitrary plaintext words on every state. -/
structure UndoSystem (M : Cipher P C S) where
  undo : List P → List P
  cancels : ∀ w s, M.runState s (w ++ undo w) = s

/-- Explicit words that undo one known plaintext symbol on every state. -/
structure SymbolUndoSystem (M : Cipher P C S) where
  undoSymbol : P → List P
  cancelsSymbol : ∀ a s, M.runState (M.step s a) (undoSymbol a) = s

namespace SymbolUndoSystem

variable {M : Cipher P C S}

/-- Undo a word by undoing its symbols in reverse processing order. -/
def undoWord (U : SymbolUndoSystem M) : List P → List P
  | [] => []
  | a :: w => U.undoWord w ++ U.undoSymbol a

lemma cancelsWord (U : SymbolUndoSystem M) :
    ∀ w s, M.runState s (w ++ U.undoWord w) = s := by
  intro w
  induction w with
  | nil => intro s; rfl
  | cons a w ih =>
    intro s
    simp only [undoWord, List.cons_append, Cipher.runState_cons]
    rw [← List.append_assoc, Cipher.runState_append]
    rw [ih (M.step s a)]
    exact U.cancelsSymbol a s

/-- Symbol-wise undo data gives undo words for all plaintext words. -/
def toUndoSystem (U : SymbolUndoSystem M) : UndoSystem M where
  undo := U.undoWord
  cancels := U.cancelsWord

end SymbolUndoSystem

namespace UndoSystem

variable {M : Cipher P C S}

/-- Concatenate a list of test words, returning to the starting state after
each one. -/
def masterWord (U : UndoSystem M) : List (List P) → List P
  | [] => []
  | w :: ws => w ++ U.undo w ++ U.masterWord ws

lemma masterWord_cons (U : UndoSystem M) (w : List P) (ws : List (List P)) :
    U.masterWord (w :: ws) = (w ++ U.undo w) ++ U.masterWord ws := by
  simp [masterWord, List.append_assoc]

/-- Equality of substituted ciphertexts on a concatenation implies equality on
its first plaintext segment. -/
lemma relation_on_prefix
    (M : Cipher P C S) (σ : Equiv.Perm C)
    (s t : S) (u v : List P)
    (h : M.encrypt t (u ++ v) = (M.encrypt s (u ++ v)).map σ) :
    M.encrypt t u = (M.encrypt s u).map σ := by
  have htake := congrArg (List.take u.length) h
  simpa [Cipher.encrypt_append, List.map_append, Cipher.length_encrypt] using htake

/-- If a prefix returns both executions to their starting states, equality on
the whole concatenation implies equality on the suffix. -/
lemma relation_after_reset
    (M : Cipher P C S) (σ : Equiv.Perm C)
    (s t : S) (u v : List P)
    (hs : M.runState s u = s)
    (ht : M.runState t u = t)
    (h : M.encrypt t (u ++ v) = (M.encrypt s (u ++ v)).map σ) :
    M.encrypt t v = (M.encrypt s v).map σ := by
  have hdrop := congrArg (List.drop u.length) h
  simpa [Cipher.encrypt_append, List.map_append, Cipher.length_encrypt, hs, ht] using hdrop

/-- A substitution that works on a master word works on every test word listed
inside it. -/
lemma relation_of_mem_masterWord
    (U : UndoSystem M) (σ : Equiv.Perm C) (s t : S) :
    ∀ {tests : List (List P)} {w : List P},
      w ∈ tests →
      M.encrypt t (U.masterWord tests) =
        (M.encrypt s (U.masterWord tests)).map σ →
      M.encrypt t w = (M.encrypt s w).map σ := by
  intro tests
  induction tests with
  | nil =>
      intro w hw
      simp at hw
    | cons head tail ih =>
      intro w hw hmaster
      rcases List.mem_cons.mp hw with hEq | hMem
      · subst w

        -- First extract the complete `head ++ undo head` block.
        have hblock :
            M.encrypt t (head ++ U.undo head) =
              (M.encrypt s (head ++ U.undo head)).map σ := by
          apply relation_on_prefix M σ s t
            (head ++ U.undo head) (U.masterWord tail)
          simpa only [masterWord] using hmaster

        -- Then extract `head` from that block.
        apply relation_on_prefix M σ s t head (U.undo head)
        exact hblock

      · apply ih hMem
        apply relation_after_reset M σ s t
          (head ++ U.undo head) (U.masterWord tail)
        · exact U.cancels head s
        · exact U.cancels head t
        · simpa only [masterWord] using hmaster

end UndoSystem

/-- Perfect isomorphism becomes coherent whenever every plaintext word has a
uniform state-resetting continuation. -/
theorem perfect_implies_coherent_of_undo
    [Fintype C] [DecidableEq C]
    (M : Cipher P C S)
    (U : UndoSystem M)
    (hperfect : M.PerfectlyIsomorphic) :
    M.CoherentlyPerfectlyIsomorphic := by
  intro s t
  classical
  by_contra hcoherent
  have hbad : ∀ σ : Equiv.Perm C, ∃ w : List P,
      M.encrypt t w ≠ (M.encrypt s w).map σ := by
    intro σ
    by_contra hnot
    apply hcoherent
    refine ⟨σ, ?_⟩
    intro w
    by_contra hne
    exact hnot ⟨w, hne⟩
  let badWord : Equiv.Perm C → List P := fun σ => Classical.choose (hbad σ)
  have badWord_spec : ∀ σ : Equiv.Perm C,
      M.encrypt t (badWord σ) ≠ (M.encrypt s (badWord σ)).map σ :=
    fun σ => Classical.choose_spec (hbad σ)
  let tests : List (List P) :=
    (Finset.univ : Finset (Equiv.Perm C)).toList.map badWord
  obtain ⟨τ, hτ⟩ := hperfect s t (U.masterWord tests)
  have hmem : badWord τ ∈ tests := by
    simp [tests]
  have hrelation := U.relation_of_mem_masterWord τ s t hmem hτ
  exact badWord_spec τ hrelation

/-- The state permutation associated with one plaintext symbol. -/
noncomputable def stepEquiv
    (M : Cipher P C S)
    (hrev : M.StateTransitionReversible)
    (a : P) : Equiv.Perm S :=
  Equiv.ofBijective (fun s => M.step s a) (hrev a)

lemma runState_replicate
    (M : Cipher P C S)
    (hrev : M.StateTransitionReversible)
    (a : P) :
    ∀ n s,
      M.runState s (List.replicate n a) = ((stepEquiv M hrev a) ^ n) s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
      intro s
      simp only [List.replicate_succ, Cipher.runState_cons, ih, pow_succ]
      rfl

/-- On a finite state set, bijective one-symbol transitions provide explicit
plaintext words that undo each symbol. -/
noncomputable def symbolUndoOfStateTransitionReversible
    [Fintype S]
    (M : Cipher P C S)
    (hrev : M.StateTransitionReversible) :
    SymbolUndoSystem M where
  undoSymbol a :=
    List.replicate (Monoid.exponent (Equiv.Perm S) - 1) a
  cancelsSymbol a s := by
    classical
    let N := Monoid.exponent (Equiv.Perm S)
    let e := stepEquiv M hrev a
    have hN : N ≠ 0 := by
      simpa [N] using
        (Monoid.exponent_ne_zero_of_finite :
          Monoid.exponent (Equiv.Perm S) ≠ 0)
    obtain ⟨n, hNsucc⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hp : e ^ N = 1 := by
      simpa [N, e] using Monoid.pow_exponent_eq_one e
    have hp_at_s := congrArg (fun f : Equiv.Perm S => f s) hp
    change M.runState (e s) (List.replicate (N - 1) a) = s
    rw [hNsucc]
    simp only [Nat.succ_sub_one]
    rw [runState_replicate]
    rw [hNsucc, pow_succ] at hp_at_s
    simpa using hp_at_s

/-- Main practical theorem: finite perfect isomorphism plus bijective state
transitions implies coherent perfect isomorphism. -/
theorem perfect_implies_coherent_of_stateTransitionReversible
    [Fintype S] [Fintype C] [DecidableEq C]
    (M : Cipher P C S)
    (hrev : M.StateTransitionReversible)
    (hperfect : M.PerfectlyIsomorphic) :
    M.CoherentlyPerfectlyIsomorphic := by
  let U := (symbolUndoOfStateTransitionReversible M hrev).toUndoSystem
  exact perfect_implies_coherent_of_undo M U hperfect

/-- Consequently, the reversible-state case has an XGAK realization. -/
theorem perfect_stateTransitionReversible_has_XGAK_realization
    [Fintype S] [Fintype C] [DecidableEq C]
    (M : Cipher P C S) (s₀ : S)
    (hrev : M.StateTransitionReversible)
    (hperfect : M.PerfectlyIsomorphic) :
    ∃ K : XGAK P C C, ∃ initialDeck : S → Equiv.Perm C,
      ∀ s w, K.toCipher.encrypt (initialDeck s) w = M.encrypt s w := by
  apply coherent_has_XGAK_realization M s₀
  exact perfect_implies_coherent_of_stateTransitionReversible M hrev hperfect

end Cipher

namespace XGAK

variable {P : Type uP} {C : Type uC} {S : Type uS} {X : Type uX}

/-- Every XGAK plaintext transition is a bijection of the complete deck-state
space. No transitivity assumption on the position action is needed. -/
theorem stateTransitionReversible (K : XGAK P C X) :
    K.toCipher.StateTransitionReversible := by
  intro a
  constructor
  · intro D E hDE
    apply Equiv.ext
    intro x
    have hx := congrArg
      (fun F : X ≃ C => F ((K.perm a).symm x)) hDE
    simpa [toCipher] using hx
  · intro E
    refine ⟨(K.perm a).symm.trans E, ?_⟩
    ext x
    simp [toCipher]

end XGAK

/- As a result, state transition reversibility applies to all
subclasses of XGAK as well (FixedReadoutXGAK, GAK, GCTAK, CTAK).
TODO: Add these proofs here. They are pretty much trivial but
kind of annoying because of imports required. -/

end IsomorphicCipher
