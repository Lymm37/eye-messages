import IsomorphicCipher.GAK.GAK
import IsomorphicCipher.XGAK.XGAK
import IsomorphicCipher.XGAK.FixedReadoutXGAK
import IsomorphicCipher.Conventions.OutputConventions

set_option autoImplicit false

universe uP uC uG

namespace IsomorphicCipher
namespace GAK

variable
  {P : Type uP}
  {C : Type uC}
  {G : Type uG}
  [Group G]

/-!
# Permutation presentations of algebraic GAK

An algebraic GAK state `g : G` is represented by the deck

    Hx ↦ label (H x g).

A plaintext mapping element `p(a)` acts on deck positions by right
multiplication:

    Hx ↦ H x p(a).

Consequently, applying the position permutation before reading the identity
coset produces

    H · p(a) · g,

which is exactly the algebraic GAK output after the state update

    g ↦ p(a)g.
-/

/-- The fixed-readout XGAK presentation of an algebraic GAK cipher.

The position set is the right-coset space of the hidden subgroup. The fixed
post-permutation readout position is the identity coset `H`, and plaintext
symbol `a` acts on positions by right multiplication by `K.plain a`.
-/
def toFixedReadoutXGAK
    (K : GAK P C G) :
    FixedReadoutXGAK
      P C (RightCoset K.hidden) where
  readAfter :=
    rightCoset K.hidden 1

  perm a :=
    rightMulEquiv K.hidden (K.plain a)

/-- The generic output-last XGAK presentation of an algebraic GAK cipher. -/
def toOutputLast
    (K : GAK P C G) :
    OutputLastXGAK
      P C (RightCoset K.hidden) where
  readAfter := fun _ =>
    rightCoset K.hidden 1

  perm a :=
    rightMulEquiv K.hidden (K.plain a)

/-- The canonical output-first XGAK presentation of an algebraic GAK cipher. -/
def toOutputFirst
    (K : GAK P C G) :
    XGAK
      P C (RightCoset K.hidden) :=
  K.toOutputLast.toOutputFirst

/-- The fixed-readout and generic output-last presentations have the same
effective output-first XGAK setting. -/
theorem toFixedReadoutXGAK_toOutputFirst
    (K : GAK P C G) :
    K.toFixedReadoutXGAK.toOutputFirst =
      K.toOutputFirst :=
  rfl

/-- The deck corresponding to algebraic state `g`.

At position `H x`, this deck contains the ciphertext label of `H x g`.
-/
def deckOfState
    (K : GAK P C G)
    (g : G) :
    RightCoset K.hidden ≃ C :=
  (rightMulEquiv K.hidden g).trans K.label

@[simp]
theorem deckOfState_apply_rightCoset
    (K : GAK P C G)
    (g x : G) :
    K.deckOfState g
        (rightCoset K.hidden x) =
      K.label
        (rightCoset K.hidden (x * g)) := by
  simp [deckOfState]

/-- The output-last XGAK realization produces the same next ciphertext symbol
as the algebraic GAK cipher. -/
@[simp]
theorem toOutputLast_output_deckOfState
    (K : GAK P C G)
    (g : G)
    (a : P) :
    K.toOutputLast.toCipher.output
        (K.deckOfState g) a =
      K.toCipher.output g a := by
  change
    K.deckOfState g
        (rightMulEquiv K.hidden (K.plain a)
          (rightCoset K.hidden 1)) =
      K.label
        (rightCoset K.hidden
          (K.plain a * g))

  simp [deckOfState]

/-- The output-last XGAK realization sends the deck representing state `g` to
the deck representing the algebraic next state `K.plain a * g`. -/
@[simp]
theorem toOutputLast_step_deckOfState
    (K : GAK P C G)
    (g : G)
    (a : P) :
    K.toOutputLast.toCipher.step
        (K.deckOfState g) a =
      K.deckOfState (K.plain a * g) := by
  change
    (rightMulEquiv K.hidden (K.plain a)).trans
        ((rightMulEquiv K.hidden g).trans K.label) =
      (rightMulEquiv K.hidden (K.plain a * g)).trans
        K.label

  rw [← Equiv.trans_assoc]
  rw [rightMulEquiv_trans]

/-- Starting the output-last realization from the deck corresponding to
algebraic state `g` produces exactly the same ciphertext as the algebraic GAK
cipher starting from `g`. -/
theorem encrypt_toOutputLast
    (K : GAK P C G)
    (g : G) :
    ∀ w : List P,
      K.toOutputLast.toCipher.encrypt
          (K.deckOfState g) w =
        K.toCipher.encrypt g w := by
  intro w

  induction w generalizing g with
  | nil =>
      rfl

  | cons a w ih =>
      simp only [Cipher.encrypt_cons]

      rw [
        toOutputLast_output_deckOfState,
        toOutputLast_step_deckOfState,
        ih (K.plain a * g)
      ]

      rfl

/-- The output-first realization also produces exactly the algebraic GAK
ciphertext. -/
theorem encrypt_toOutputFirst
    (K : GAK P C G)
    (g : G)
    (w : List P) :
    K.toOutputFirst.toCipher.encrypt
        (K.deckOfState g) w =
      K.toCipher.encrypt g w := by
  calc
    K.toOutputFirst.toCipher.encrypt
        (K.deckOfState g) w
        =
      K.toOutputLast.toCipher.encrypt
        (K.deckOfState g) w := by
          exact
            OutputLastXGAK.encrypt_toOutputFirst
              K.toOutputLast
              (K.deckOfState g)
              w

    _ = K.toCipher.encrypt g w :=
      encrypt_toOutputLast K g w

/-- The fixed-readout XGAK realization produces exactly the algebraic GAK
ciphertext. -/
theorem encrypt_toFixedReadoutXGAK
    (K : GAK P C G)
    (g : G)
    (w : List P) :
    K.toFixedReadoutXGAK.toCipher.encrypt
        (K.deckOfState g) w =
      K.toCipher.encrypt g w := by
  change
    K.toOutputFirst.toCipher.encrypt
        (K.deckOfState g) w =
      K.toCipher.encrypt g w

  exact encrypt_toOutputFirst K g w

end GAK
end IsomorphicCipher
