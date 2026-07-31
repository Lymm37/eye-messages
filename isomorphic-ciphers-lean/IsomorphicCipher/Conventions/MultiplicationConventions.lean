import IsomorphicCipher.Core
import Mathlib.Algebra.Group.Subgroup.Basic

set_option autoImplicit false

universe uP uC uG

namespace IsomorphicCipher

/-!
# Left- and right-multiplication conventions

A left-multiplication group cipher updates a state by

`g ↦ plain a * g`.

The equivalent right-multiplication presentation uses inverted state
coordinates, inverted plaintext elements, and the transformed output map

`labelRight g = labelLeft g⁻¹`.

Thus

`(plain a * g)⁻¹ = g⁻¹ * (plain a)⁻¹`.

For GAK, inversion also exchanges right cosets and left cosets.
-/

/-- Group cipher written using left multiplication on its state. -/
structure LeftGroupCipher
    (P : Type uP) (C : Type uC) (G : Type uG) [Group G] where
  plain : P → G
  label : G → C

/-- Group cipher written using right multiplication on its state. -/
structure RightGroupCipher
    (P : Type uP) (C : Type uC) (G : Type uG) [Group G] where
  plain : P → G
  label : G → C

namespace LeftGroupCipher

variable {P : Type uP} {C : Type uC} {G : Type uG} [Group G]

/-- The deterministic cipher associated with the left-multiplication
presentation. -/
def toCipher (K : LeftGroupCipher P C G) : Cipher P C G where
  output g a := K.label (K.plain a * g)
  step g a := K.plain a * g

end LeftGroupCipher

namespace RightGroupCipher

variable {P : Type uP} {C : Type uC} {G : Type uG} [Group G]

/-- The deterministic cipher associated with the right-multiplication
presentation. -/
def toCipher (K : RightGroupCipher P C G) : Cipher P C G where
  output g a := K.label (g * K.plain a)
  step g a := g * K.plain a

end RightGroupCipher

namespace LeftGroupCipher

variable {P : Type uP} {C : Type uC} {G : Type uG} [Group G]

/-- Convert a left-multiplication presentation to right multiplication by
inverting state coordinates and plaintext mapping elements. -/
def toRight (K : LeftGroupCipher P C G) : RightGroupCipher P C G where
  plain a := (K.plain a)⁻¹
  label g := K.label g⁻¹

@[simp] theorem toRight_output_inv
    (K : LeftGroupCipher P C G) (g : G) (a : P) :
    K.toRight.toCipher.output g⁻¹ a = K.toCipher.output g a := by
  simp [toRight, RightGroupCipher.toCipher, toCipher]

@[simp] theorem toRight_step_inv
    (K : LeftGroupCipher P C G) (g : G) (a : P) :
    K.toRight.toCipher.step g⁻¹ a = (K.toCipher.step g a)⁻¹ := by
  simp [toRight, RightGroupCipher.toCipher, toCipher]

/-- Left and right multiplication produce exactly the same ciphertext after
inverting the initial state and converting the settings above. -/
theorem encrypt_toRight
    (K : LeftGroupCipher P C G) (g : G) :
    ∀ w,
      K.toRight.toCipher.encrypt g⁻¹ w =
        K.toCipher.encrypt g w := by
  intro w
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
      simp only [Cipher.encrypt_cons]
      rw [toRight_output_inv, toRight_step_inv]
      congr 1
      exact ih (K.toCipher.step g a)

end LeftGroupCipher

namespace RightGroupCipher

variable {P : Type uP} {C : Type uC} {G : Type uG} [Group G]

/-- Convert a right-multiplication presentation to left multiplication. -/
def toLeft (K : RightGroupCipher P C G) : LeftGroupCipher P C G where
  plain a := (K.plain a)⁻¹
  label g := K.label g⁻¹

@[simp] theorem toLeft_output_inv
    (K : RightGroupCipher P C G) (g : G) (a : P) :
    K.toLeft.toCipher.output g⁻¹ a = K.toCipher.output g a := by
  simp [toLeft, LeftGroupCipher.toCipher, toCipher]

@[simp] theorem toLeft_step_inv
    (K : RightGroupCipher P C G) (g : G) (a : P) :
    K.toLeft.toCipher.step g⁻¹ a = (K.toCipher.step g a)⁻¹ := by
  simp [toLeft, LeftGroupCipher.toCipher, toCipher]

/-- The converse exact ciphertext equivalence. -/
theorem encrypt_toLeft
    (K : RightGroupCipher P C G) (g : G) :
    ∀ w,
      K.toLeft.toCipher.encrypt g⁻¹ w =
        K.toCipher.encrypt g w := by
  intro w
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
      simp only [Cipher.encrypt_cons]
      rw [toLeft_output_inv, toLeft_step_inv]
      congr 1
      exact ih (K.toCipher.step g a)

end RightGroupCipher

namespace CosetConvention

variable {C : Type uC} {G : Type uG} [Group G]

/-- Equality of right cosets `H x = H y`. -/
def SameRightCoset (H : Subgroup G) (x y : G) : Prop :=
  x * y⁻¹ ∈ H

/-- Equality of left cosets `x H = y H`. -/
def SameLeftCoset (H : Subgroup G) (x y : G) : Prop :=
  x⁻¹ * y ∈ H

/-- Inversion exchanges right-coset and left-coset equality. -/
theorem right_iff_left_inverse (H : Subgroup G) (x y : G) :
    SameRightCoset H x y ↔ SameLeftCoset H x⁻¹ y⁻¹ := by
  simp [SameRightCoset, SameLeftCoset]

/-- A map labels right cosets exactly when equality of labels agrees with
right-coset equality. -/
def ExactRightCosetMap (H : Subgroup G) (label : G → C) : Prop :=
  ∀ x y, label x = label y ↔ SameRightCoset H x y

/-- The corresponding definition for left cosets. -/
def ExactLeftCosetMap (H : Subgroup G) (label : G → C) : Prop :=
  ∀ x y, label x = label y ↔ SameLeftCoset H x y

/-- Transforming the output map by inversion converts an exact right-coset
labeling into an exact left-coset labeling. -/
theorem exactRight_to_exactLeft
    (H : Subgroup G) (label : G → C)
    (hlabel : ExactRightCosetMap H label) :
    ExactLeftCosetMap H (fun g => label g⁻¹) := by
  intro x y
  simpa [SameRightCoset, SameLeftCoset] using hlabel x⁻¹ y⁻¹

/-- Conversely, inversion converts exact left-coset labeling to exact
right-coset labeling. -/
theorem exactLeft_to_exactRight
    (H : Subgroup G) (label : G → C)
    (hlabel : ExactLeftCosetMap H label) :
    ExactRightCosetMap H (fun g => label g⁻¹) := by
  intro x y
  simpa [SameRightCoset, SameLeftCoset] using hlabel x⁻¹ y⁻¹

end CosetConvention

end IsomorphicCipher
