import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

universe uP uC uS uX

namespace IsomorphicCipher

/-- A deterministic symbol-by-symbol cipher, with plaintext alphabet `P`, ciphertext alphabet `C`, and internal state space `S`.
No restrictions except that there is some state update function (`step`) and some output function (`output`), both depending on the current state. -/
structure Cipher (P : Type uP) (C : Type uC) (S : Type uS) where
  output : S → P → C
  step : S → P → S

namespace Cipher

variable {P : Type uP} {C : Type uC} {S : Type uS}

/-- State reached after processing a plaintext word. -/
def runState (M : Cipher P C S) : S → List P → S
  | s, [] => s
  | s, a :: w => runState M (M.step s a) w

/-- Ciphertext emitted while processing a plaintext word. -/
def encrypt (M : Cipher P C S) : S → List P → List C
  | _, [] => []
  | s, a :: w => M.output s a :: encrypt M (M.step s a) w

/- Basic concatenation and state update facts -/

@[simp] theorem runState_nil (M : Cipher P C S) (s : S) :
    M.runState s [] = s := rfl

@[simp] theorem runState_cons (M : Cipher P C S) (s : S) (a : P) (w : List P) :
    M.runState s (a :: w) = M.runState (M.step s a) w := rfl

@[simp] theorem encrypt_nil (M : Cipher P C S) (s : S) :
    M.encrypt s [] = [] := rfl

@[simp] theorem encrypt_cons (M : Cipher P C S) (s : S) (a : P) (w : List P) :
    M.encrypt s (a :: w) = M.output s a :: M.encrypt (M.step s a) w := rfl

@[simp] theorem runState_append (M : Cipher P C S) (s : S) (u v : List P) :
    M.runState s (u ++ v) = M.runState (M.runState s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
      simp only [List.cons_append, runState_cons]
      exact ih (M.step s a)

@[simp] theorem encrypt_append (M : Cipher P C S) (s : S) (u v : List P) :
    M.encrypt s (u ++ v) =
      M.encrypt s u ++ M.encrypt (M.runState s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
      simp only [List.cons_append, encrypt_cons, runState_cons, List.cons_append]
      rw [ih]

/-- The length of encrypted ciphertext equals the length of the plaintext. -/
@[simp] theorem length_encrypt (M : Cipher P C S) (s : S) (w : List P) :
    (M.encrypt s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp [encrypt_cons, ih]

/-- Also called "uniquely reversible." The usual practical decryption condition:
at a known state, the next ciphertext symbol determines the next plaintext symbol. -/
def PlaintextReversible (M : Cipher P C S) : Prop :=
  ∀ s, Function.Injective (M.output s)

/-- If the cipher is plaintext reversible, then each plaintext symbol
acts injectively on the internal state space. -/
theorem encrypt_injective_of_plaintextReversible
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S) :
    Function.Injective (M.encrypt s) := by
  intro u
  induction u generalizing s with
  | nil =>
      intro v huv
      cases v <;> simp at huv
      rfl
  | cons a u ih =>
      intro v huv
      cases v with
      | nil =>
          simp at huv
      | cons b v =>
          simp only [encrypt_cons, List.cons.injEq] at huv
          rcases huv with ⟨hhead, htail⟩
          have hab : a = b := h s hhead
          subst b
          have huv' : u = v :=
            ih (M.step s a) htail
          subst v
          rfl

/-- A cipher is said to be state transition reversible if each plaintext symbol acts bijectively on the internal state space. -/
def StateTransitionReversible (M : Cipher P C S) : Prop :=
  ∀ a, Function.Bijective (fun s => M.step s a)

/-- If the cipher is state transition reversible, and the current plaintext and state are known, the previous state can be computed. -/
theorem previousStateComputable_of_stateTransitionReversible
    (M : Cipher P C S)
    (h : M.StateTransitionReversible)
    (s : S) (a : P) :
    ∃! s', M.step s' a = s := by
  have hbij : Function.Bijective (fun s' => M.step s' a) := h a
  rcases hbij.2 s with ⟨s', hs'⟩
  refine ⟨s', hs', ?_⟩
  intro t ht
  apply hbij.1
  exact ht.trans hs'.symm

/-- In a state transition reversible cipher, one can uniquely undo the state change caused by any known plaintext word. -/
theorem previousStateComputableForWord_of_stateTransitionReversible
    (M : Cipher P C S)
    (h : M.StateTransitionReversible)
    (s : S) (w : List P) :
    ∃! s', M.runState s' w = s := by
    induction w generalizing s with
    | nil =>
      refine ⟨s, ?_, ?_⟩
      · simp
      · intro t ht
        simpa using ht
    | cons a w ih =>
      rcases ih s with ⟨t, ht, ht_unique⟩
      rcases previousStateComputable_of_stateTransitionReversible M h t a
        with ⟨s', hs', hs'_unique⟩
      refine ⟨s', ?_, ?_⟩
      · change M.runState s' (a :: w) = s
        rw [runState_cons, hs']
        exact ht
      · intro u hu
        apply hs'_unique
        apply ht_unique
        rw [← runState_cons]
        exact hu

end Cipher

end IsomorphicCipher
