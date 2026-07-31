import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

set_option autoImplicit false

universe uG

namespace IsomorphicCipher
namespace GAK

variable {G : Type uG} [Group G]

/-!
# Right cosets and their regular right action

This file contains only the group-theoretic substrate needed by GAK:
representative equality, the quotient of right cosets, and right
multiplication on that quotient.
-/

/-- `x` and `y` represent the same right coset of `H`. -/
def SameRightCoset
    (H : Subgroup G)
    (x y : G) : Prop :=
  x * y⁻¹ ∈ H

@[refl]
theorem sameRightCoset_refl
    (H : Subgroup G)
    (x : G) :
    SameRightCoset H x x := by
  simp [SameRightCoset]

@[symm]
theorem sameRightCoset_symm
    (H : Subgroup G)
    {x y : G}
    (hxy : SameRightCoset H x y) :
    SameRightCoset H y x := by
  have h := H.inv_mem hxy
  simpa [SameRightCoset] using h

@[trans]
theorem sameRightCoset_trans
    (H : Subgroup G)
    {x y z : G}
    (hxy : SameRightCoset H x y)
    (hyz : SameRightCoset H y z) :
    SameRightCoset H x z := by
  have h := H.mul_mem hxy hyz
  simpa [SameRightCoset, mul_assoc] using h

/-- A common right factor preserves and reflects right-coset equality. -/
theorem sameRightCoset_mul_right_iff
    (H : Subgroup G)
    (x y k : G) :
    SameRightCoset H (x * k) (y * k) ↔
      SameRightCoset H x y := by
  simp [SameRightCoset, mul_assoc]

/-- For the trivial subgroup, right-coset equality is ordinary equality. -/
theorem sameRightCoset_trivialSubgroup_iff_eq
    (x y : G) :
    SameRightCoset (⊥ : Subgroup G) x y ↔
      x = y := by
  change x * y⁻¹ = 1 ↔ x = y
  exact mul_inv_eq_one

/-- The equivalence relation defining the right-coset quotient of `H`. -/
def rightCosetSetoid
    (H : Subgroup G) :
    Setoid G where
  r := SameRightCoset H

  iseqv := {
    refl := sameRightCoset_refl H

    symm := by
      intro x y hxy
      exact sameRightCoset_symm H hxy

    trans := by
      intro x y z hxy hyz
      exact sameRightCoset_trans H hxy hyz
  }

/-- The type of right cosets of `H`. -/
abbrev RightCoset
    (H : Subgroup G) :=
  Quotient (rightCosetSetoid H)

/-- The right coset represented by `g`. -/
def rightCoset
    (H : Subgroup G)
    (g : G) :
    RightCoset H :=
  Quotient.mk (rightCosetSetoid H) g

/-- Equality in the quotient is exactly representative right-coset equality. -/
theorem rightCoset_eq_iff
    (H : Subgroup G)
    (x y : G) :
    rightCoset H x = rightCoset H y ↔
      SameRightCoset H x y := by
  constructor
  · intro h
    exact
      @Quotient.exact
        G
        (rightCosetSetoid H)
        x y h
  · intro h
    exact
      @Quotient.sound
        G
        (rightCosetSetoid H)
        x y h

/-- Right multiplication by `k` on right cosets. -/
def rightMul
    (H : Subgroup G)
    (k : G) :
    RightCoset H → RightCoset H :=
  Quotient.map
    (fun x => x * k)
    (fun _ _ h =>
      (sameRightCoset_mul_right_iff H _ _ k).2 h)

@[simp]
theorem rightMul_rightCoset
    (H : Subgroup G)
    (k x : G) :
    rightMul H k (rightCoset H x) =
      rightCoset H (x * k) :=
  rfl

/-- Right multiplication is a permutation of the right-coset space. -/
def rightMulEquiv
    (H : Subgroup G)
    (k : G) :
    Equiv.Perm (RightCoset H) where
  toFun := rightMul H k
  invFun := rightMul H k⁻¹
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    change rightCoset H ((x * k) * k⁻¹) = rightCoset H x
    simp
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    change rightCoset H ((x * k⁻¹) * k) = rightCoset H x
    simp

@[simp]
theorem rightMulEquiv_rightCoset
    (H : Subgroup G)
    (k x : G) :
    rightMulEquiv H k (rightCoset H x) =
      rightCoset H (x * k) :=
  rfl

/-- Successive right multiplications multiply their group elements. -/
theorem rightMulEquiv_trans
    (H : Subgroup G)
    (u v : G) :
    (rightMulEquiv H u).trans (rightMulEquiv H v) =
      rightMulEquiv H (u * v) := by
  apply Equiv.ext
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  change rightCoset H ((x * u) * v) = rightCoset H (x * (u * v))
  rw [mul_assoc]

/-- The regular right action on right cosets is transitive. -/
theorem rightCoset_action_transitive
    (H : Subgroup G)
    (q₁ q₂ : RightCoset H) :
    ∃ k : G,
      rightMulEquiv H k q₁ = q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ ?_
  intro x y
  refine ⟨x⁻¹ * y, ?_⟩
  change rightCoset H (x * (x⁻¹ * y)) = rightCoset H y
  simp

end GAK
end IsomorphicCipher
