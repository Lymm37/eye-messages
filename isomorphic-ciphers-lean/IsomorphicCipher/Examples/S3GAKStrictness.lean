import IsomorphicCipher.Examples.StrictnessInfrastructure

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace IsomorphicCipher
namespace S3GAKStrictness

abbrev S3 :=
  Equiv.Perm (Fin 3)

def x₀ : Fin 3 :=
  0

/-- The hidden `C₂` is the stabilizer of one point in the natural `S₃`
action. -/
abbrev hiddenC2 :
    Subgroup S3 :=
  FixedReadoutXGAK.readStabilizer x₀

/-- A three-letter GAK using the natural action of `S₃` on `Fin 3`. -/
noncomputable def cipher :
    GAK (Fin 3) (Fin 3) S3 where
  hidden :=
    hiddenC2

  plain a :=
    Equiv.swap a x₀

  label :=
    FixedReadoutXGAK.rightCosetReadEquiv x₀

/-- At group state `g`, plaintext `a` outputs `g⁻¹ a`. -/
@[simp]
theorem cipher_output
    (g : S3)
    (a : Fin 3) :
    cipher.toCipher.output g a =
      g⁻¹ a := by
  change
    (FixedReadoutXGAK.rightCosetReadEquiv x₀)
        (GAK.rightCoset hiddenC2
          (Equiv.swap a x₀ * g)) =
      g⁻¹ a

  rw [FixedReadoutXGAK.rightCosetReadEquiv_apply_rightCoset]

  simp [Equiv.Perm.mul_apply]

theorem plaintextReversible :
    cipher.toCipher.PlaintextReversible := by
  intro g a b hab

  have hab' :
      g⁻¹ a =
        g⁻¹ b := by
    simpa only [
      cipher_output
    ] using hab

  exact
    (g⁻¹).injective hab'

theorem behaviorDistinct :
    cipher.toCipher.BehaviorDistinct := by
  intro s t hbehavior

  have hinv :
      s⁻¹ = t⁻¹ := by
    apply Equiv.ext
    intro a

    have hw :=
      hbehavior (a :: [])

    change
      cipher.toCipher.output s a :: [] =
        cipher.toCipher.output t a :: []
      at hw

    simpa only [
      cipher_output
    ] using
      (List.cons.inj hw).1

  calc
    s = (s⁻¹)⁻¹ := by
      simp

    _ = (t⁻¹)⁻¹ := by
      rw [hinv]

    _ = t := by
      simp

theorem card_ciphertext_lt_state :
    Fintype.card (Fin 3) <
      Fintype.card S3 := by
  norm_num [
    S3,
    Fintype.card_perm,
    Nat.factorial
  ]

theorem hasGAKRepresentation :
    Cipher.HasGAKRepresentation.{0, 0, 0, 0}
      cipher.toCipher := by
  refine
    ⟨S3, inferInstance, cipher, ?_⟩

  exact
    Cipher.RealizedBy.refl
      cipher.toCipher

theorem not_hasGCTAKRepresentation :
    ¬ Cipher.HasGCTAKRepresentation.{0, 0, 0, 0}
        cipher.toCipher := by
  exact
    Cipher.not_hasGCTAKRepresentation_of_card_ciphertext_lt_state
        cipher.toCipher
        behaviorDistinct
        card_ciphertext_lt_state

/-- Concrete strictness witness for `GCTAK ⊊ GAK`. -/
theorem witness :
    Cipher.HasGAKRepresentation.{0, 0, 0, 0}
        cipher.toCipher ∧
      ¬ Cipher.HasGCTAKRepresentation.{0, 0, 0, 0}
          cipher.toCipher :=
  ⟨hasGAKRepresentation,
    not_hasGCTAKRepresentation⟩

end S3GAKStrictness
end IsomorphicCipher
