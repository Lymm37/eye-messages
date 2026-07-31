import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

set_option autoImplicit false

universe uV uH

namespace IsomorphicCipher
namespace SemidirectGAK

variable {V : Type uV} {H : Type uH}
variable [Group V] [Group H]
variable (φ : H →* MulAut V)

/-!
# Fixed-hidden-state permutations in a semidirect-product GAK

Mathlib uses the standard semidirect-product convention `V ⋊[φ] H`, with the
normal/visible group first and the hidden group second.  An element has
coordinates `(v, h)` and multiplication

`(v₁, h₁) * (v₂, h₂) = (v₁ * φ(h₁)(v₂), h₁ * h₂)`.

Fixing the hidden-state value `h₀` means choosing the representatives
`(v, h₀)`, indexed by `v : V`.  The theorems below show that left
multiplication by any semidirect-product element induces a permutation of
these representatives.  On the visible subgroup, this action is the faithful
left-regular action of `V`.
-/

/-- Left multiplication by a group element, as a permutation. -/
def leftMulPerm (u : V) : Equiv.Perm V where
  toFun x := u * x
  invFun x := u⁻¹ * x
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem leftMulPerm_apply (u x : V) :
    leftMulPerm u x = u * x := rfl

/-- The representative with visible coordinate `v` and fixed hidden
coordinate `h₀`. -/
def fixedHiddenRepresentative (h₀ : H) (v : V) : V ⋊[φ] H :=
  ⟨v, h₀⟩

/-- The hidden element used to return the result of left multiplication to the
chosen transversal with hidden coordinate `h₀`. -/
def correction (h₀ : H) (g : V ⋊[φ] H) : H :=
  h₀ * (g.right * h₀)⁻¹

@[simp] theorem correction_mul_right (h₀ : H) (g : V ⋊[φ] H) :
    correction φ h₀ g * (g.right * h₀) = h₀ := by
  simp [correction]

/-- The permutation of ciphertext representatives induced by left
multiplication by `g`, while retaining the fixed hidden coordinate `h₀`. -/
def inducedPerm (h₀ : H) (g : V ⋊[φ] H) : Equiv.Perm V :=
  ((φ g.right).toEquiv.trans (leftMulPerm g.left)).trans
    (φ (correction φ h₀ g)).toEquiv

@[simp] theorem inducedPerm_apply
    (h₀ : H) (g : V ⋊[φ] H) (v : V) :
    inducedPerm φ h₀ g v =
      φ (correction φ h₀ g) (g.left * φ g.right v) := rfl

/-- An element of the hidden subgroup, written in semidirect coordinates. -/
def hiddenElement (h : H) : V ⋊[φ] H :=
  ⟨1, h⟩

/-- An element of the visible subgroup, written in semidirect coordinates. -/
def visibleElement (v : V) : V ⋊[φ] H :=
  ⟨v, 1⟩

/-- After left multiplication by `g`, multiplying on the left by a suitable
hidden element returns to the fixed-hidden-state transversal.  Its visible
coordinate is exactly `inducedPerm φ h₀ g v`.

This equality is the precise representative-level form of the wiki claim
that left multiplication induces a permutation of ciphertext symbols when the
hidden-state value is fixed. -/
theorem normalize_left_mul
    (h₀ : H) (g : V ⋊[φ] H) (v : V) :
    hiddenElement φ (correction φ h₀ g) *
        (g * fixedHiddenRepresentative φ h₀ v) =
      fixedHiddenRepresentative φ h₀ (inducedPerm φ h₀ g v) := by
  ext
  · simp [hiddenElement, fixedHiddenRepresentative, inducedPerm,
      leftMulPerm, correction, mul_assoc]
  · simp [hiddenElement, fixedHiddenRepresentative, correction, mul_assoc]

/-- Thus, for every fixed `g`, the induced ciphertext transformation is a
bijection—indeed, it is explicitly an element of `Equiv.Perm V`. -/
theorem induced_is_bijective
    (h₀ : H) (g : V ⋊[φ] H) :
    Function.Bijective (inducedPerm φ h₀ g) :=
  (inducedPerm φ h₀ g).bijective

/-- The faithful left-regular action of the visible group on the fixed-hidden
ciphertext representatives. -/
def visibleAction : V →* Equiv.Perm V where
  toFun := leftMulPerm
  map_one' := by
    ext x
    simp [leftMulPerm]
  map_mul' u v := by
    ext x
    simp [leftMulPerm, mul_assoc]

@[simp] theorem visibleAction_apply (u v : V) :
    visibleAction u v = u * v := rfl

/-- Restricting the induced transformation to a visible subgroup element gives
ordinary left multiplication on the visible coordinates. -/
theorem induced_visible
    (h₀ : H) (u : V) :
    inducedPerm φ h₀ (visibleElement φ u) = visibleAction u := by
  ext v
  simp [inducedPerm, correction, visibleElement, visibleAction,
    leftMulPerm]

/-- The visible action is a homomorphism.  This is contained in the type of
`visibleAction`, but is provided as an explicit theorem matching the wiki
calculation. -/
theorem visibleAction_mul (u₁ u₂ : V) :
    visibleAction (u₁ * u₂) = visibleAction u₁ * visibleAction u₂ :=
  map_mul visibleAction u₁ u₂

/-- The visible action has trivial kernel, equivalently it is injective. -/
theorem visibleAction_injective :
    Function.Injective (visibleAction : V → Equiv.Perm V) := by
  intro u v huv
  have hone := congrArg (fun σ : Equiv.Perm V => σ 1) huv
  simpa [visibleAction, leftMulPerm] using hone

/-- The restriction of the fixed-hidden-state permutation construction to the
visible subgroup is faithful. -/
theorem induced_visible_injective (h₀ : H) :
    Function.Injective
      (fun u : V => inducedPerm φ h₀ (visibleElement φ u)) := by
  intro u v huv
  have hone :=
    congrArg (fun σ : Equiv.Perm V => σ 1) huv
  simpa only [
    induced_visible,
    visibleAction_apply,
    mul_one
  ] using hone

end SemidirectGAK
end IsomorphicCipher
