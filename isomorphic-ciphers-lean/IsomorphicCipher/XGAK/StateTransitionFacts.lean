import IsomorphicCipher.XGAK.TransitionReversible
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

universe uP uC uS uX

namespace IsomorphicCipher
namespace Cipher

variable {P : Type uP} {C : Type uC} {S : Type uS}

/-- Every plaintext word has one continuation that resets every state. -/
def HasUniformResetWords (M : Cipher P C S) : Prop :=
  ∀ u : List P, ∃ v : List P, ∀ s : S,
    M.runState s (u ++ v) = s

/-- Every plaintext word has one continuation that simultaneously returns any
chosen pair of states. -/
def HasPairReturnWords (M : Cipher P C S) : Prop :=
  ∀ s t : S, ∀ u : List P, ∃ v : List P,
    M.runState s (u ++ v) = s ∧
    M.runState t (u ++ v) = t

/-- Bijective state transitions on a finite state set provide uniform reset
words. -/
theorem stateTransitionReversible_implies_uniformReset
    [Fintype S]
    (M : Cipher P C S)
    (hrev : M.StateTransitionReversible) :
    M.HasUniformResetWords := by
  let U := (symbolUndoOfStateTransitionReversible M hrev).toUndoSystem
  intro u
  exact ⟨U.undo u, U.cancels u⟩

/-- Uniform reset words immediately provide simultaneous pair-return words. -/
theorem uniformReset_implies_pairReturn
    (M : Cipher P C S)
    (hreset : M.HasUniformResetWords) :
    M.HasPairReturnWords := by
  intro s t u
  obtain ⟨v, hv⟩ := hreset u
  exact ⟨v, hv s, hv t⟩

/-- Pair-return words force every one-symbol state transition to be injective.
If two states merged, no common continuation could return them to two distinct
states. -/
theorem step_injective_of_pairReturn
    (M : Cipher P C S)
    (hreturn : M.HasPairReturnWords) :
    ∀ a : P, Function.Injective (fun s => M.step s a) := by
  intro a s t hst
  obtain ⟨v, hs, ht⟩ := hreturn s t [a]
  simp only [List.singleton_append, Cipher.runState_cons] at hs ht
  have hst' : M.step s a = M.step t a := hst
  calc
    s = M.runState (M.step s a) v := hs.symm
    _ = M.runState (M.step t a) v :=
      congrArg (fun q => M.runState q v) hst'
    _ = t := ht

/-- On a finite state set, pair-return words are therefore equivalent to
bijective state transitions. -/
theorem pairReturn_iff_stateTransitionReversible
    [Fintype S]
    (M : Cipher P C S) :
    M.HasPairReturnWords ↔ M.StateTransitionReversible := by
  constructor
  · intro hreturn a
    exact (step_injective_of_pairReturn M hreturn a).bijective_of_finite
  · intro hrev
    exact uniformReset_implies_pairReturn M
      (stateTransitionReversible_implies_uniformReset M hrev)

/-- On a finite state set, the uniform-reset condition used in the master-word
proof is also equivalent to bijective state transitions. -/
theorem uniformReset_iff_stateTransitionReversible
    [Fintype S]
    (M : Cipher P C S) :
    M.HasUniformResetWords ↔ M.StateTransitionReversible := by
  constructor
  · intro hreset
    rw [← pairReturn_iff_stateTransitionReversible M]
    exact uniformReset_implies_pairReturn M hreset
  · exact stateTransitionReversible_implies_uniformReset M

end Cipher

end IsomorphicCipher
