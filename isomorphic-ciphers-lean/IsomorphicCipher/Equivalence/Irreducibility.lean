import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

set_option autoImplicit false

universe uG uX

namespace IsomorphicCipher

/-!
# Irreducibility of GAK and observable group actions

The wiki uses a right action on right cosets because its state convention uses
left multiplication.  Mathlib's canonical quotient action is the equivalent
left action on left cosets.  Inversion identifies these two presentations, and
both have the same kernel: the normal core of the hidden subgroup.
-/

namespace ActionReduction

variable {G : Type uG} [Group G]
variable {X : Type uX}

/-- An abstract state-group action on the positions that are actually being
observed.  For ordinary GAK, `X` is the coset space.  For XGAK, `X` should be
the union of the group orbits containing at least one plaintext readout
position. -/
abbrev actionHom [MulAction G X] : G →* Equiv.Perm X :=
  MulAction.toPermHom G X

/-- The subgroup of state elements that act trivially on every observed
position. -/
abbrev actionKernel [MulAction G X] : Subgroup G :=
  (actionHom (G := G) (X := X)).ker

/-- The action is irreducible exactly when its kernel is trivial. -/
theorem kernel_eq_bot_iff_injective [MulAction G X] :
    actionKernel (G := G) (X := X) = ⊥ ↔
      Function.Injective (actionHom (G := G) (X := X)) := by
  exact MonoidHom.ker_eq_bot_iff (actionHom (G := G) (X := X))

/-- First isomorphism theorem for an observable action: quotienting the state
group by the elements that do nothing gives exactly the induced permutation
group. -/
noncomputable def quotientKernelEquivRange [MulAction G X] :
    G ⧸ actionKernel (G := G) (X := X) ≃*
      (actionHom (G := G) (X := X)).range :=
  QuotientGroup.quotientKerEquivRange
    (actionHom (G := G) (X := X))

/-- The quotient map preserves a state update.  This is the algebraic step in
the wiki's short proof that the original and reduced state calculations agree.
-/
@[simp] theorem quotient_update [MulAction G X] (p q : G) :
    QuotientGroup.mk' (actionKernel (G := G) (X := X)) (p * q) =
      QuotientGroup.mk' (actionKernel (G := G) (X := X)) p *
        QuotientGroup.mk' (actionKernel (G := G) (X := X)) q := by
  exact map_mul (QuotientGroup.mk'
    (actionKernel (G := G) (X := X))) p q

end ActionReduction

namespace GAKIrreducibility

variable {G : Type uG} [Group G]

/-- The canonical permutation representation of `G` on the cosets of `H`.

Mathlib writes `G ⧸ H` for the left-coset type and uses left multiplication.
This is convention-equivalent to the wiki's right action on right cosets. -/
abbrev cosetAction (H : Subgroup G) : G →* Equiv.Perm (G ⧸ H) :=
  MulAction.toPermHom G (G ⧸ H)

/-- The kernel of the GAK coset action is exactly the normal core of the hidden
subgroup.  This is the central claim of the wiki proof. -/
theorem kernel_eq_normalCore (H : Subgroup G) :
    (cosetAction H).ker = H.normalCore := by
  exact (Subgroup.normalCore_eq_ker H).symm

/-- Equivalent orientation of the kernel theorem. -/
theorem normalCore_eq_kernel (H : Subgroup G) :
    H.normalCore = (cosetAction H).ker :=
  Subgroup.normalCore_eq_ker H

/-- The hidden subgroup is irreducible exactly when the coset action is
faithful. -/
theorem normalCore_eq_bot_iff_injective (H : Subgroup G) :
    H.normalCore = ⊥ ↔ Function.Injective (cosetAction H) := by
  rw [Subgroup.normalCore_eq_ker H]
  exact MonoidHom.ker_eq_bot_iff (cosetAction H)

/-- The reduced state group `G / normalCore(H)` is isomorphic to the actual
permutation group induced on ciphertext cosets. -/
noncomputable def quotientNormalCoreEquivRange (H : Subgroup G) :
    G ⧸ H.normalCore ≃* (cosetAction H).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (Subgroup.normalCore_eq_ker H)).trans
    (QuotientGroup.quotientKerEquivRange (cosetAction H))

/-- The reduced hidden subgroup is the image of `H` under the quotient map.
This is the formal subgroup corresponding to the wiki notation `H / K`, where
`K = normalCore(H)`. -/
def reducedHiddenSubgroup (H : Subgroup G) :
    Subgroup (G ⧸ H.normalCore) :=
  H.map (QuotientGroup.mk' H.normalCore)

/-- The quotient map sends an original state update to the corresponding
update in the reduced state group. -/
@[simp] theorem reduced_update (H : Subgroup G) (p q : G) :
    QuotientGroup.mk' H.normalCore (p * q) =
      QuotientGroup.mk' H.normalCore p * QuotientGroup.mk' H.normalCore q := by
  exact map_mul (QuotientGroup.mk' H.normalCore) p q

end GAKIrreducibility

namespace XGAKIrreducibility

/-!
## Extension to XGAK

For XGAK, there need not be one stabilizer subgroup whose cosets are all
ciphertext positions.  The correct replacement is the kernel of the action on
**observable positions**.

Let `Y` be the union of all group orbits containing at least one plaintext
readout position.  Restrict the abstract state-group action to `Y`, obtaining

    ρ_obs : G →* Equiv.Perm Y.

Then:

* `ker ρ_obs` consists exactly of state elements that can never change any
  position that can ever be read;
* quotienting by `ker ρ_obs` gives the exact induced permutation group on `Y`;
* the representation is irreducible exactly when `ρ_obs` is injective.

The following theorem packages those conclusions for any supplied observable
action.  Instantiating `X` with the observable-position subtype gives the XGAK
criterion without requiring transitivity.
-/

variable {G : Type uG} [Group G]
variable {X : Type uX} [MulAction G X]

/-- General XGAK irreducibility criterion for the action on observable
positions. -/
theorem observable_irreducible_iff :
    ActionReduction.actionKernel (G := G) (X := X) = ⊥ ↔
      Function.Injective
        (ActionReduction.actionHom (G := G) (X := X)) :=
  ActionReduction.kernel_eq_bot_iff_injective
    (G := G) (X := X)

/-- The reduced abstract XGAK state group is exactly the induced permutation
group on observable positions. -/
noncomputable def reducedObservableStateEquiv :
    G ⧸ ActionReduction.actionKernel (G := G) (X := X) ≃*
      (ActionReduction.actionHom (G := G) (X := X)).range :=
  ActionReduction.quotientKernelEquivRange (G := G) (X := X)

end XGAKIrreducibility

end IsomorphicCipher
