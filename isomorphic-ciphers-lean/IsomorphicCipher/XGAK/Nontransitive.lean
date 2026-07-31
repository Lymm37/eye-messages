import IsomorphicCipher.XGAK.XGAK
import Mathlib.Data.Set.Image

set_option autoImplicit false

universe uP uC uX

namespace IsomorphicCipher
namespace XGAK

variable {P : Type uP} {C : Type uC} {X : Type uX}

/-- A set of positions is invariant under every plaintext permutation when both
the permutation and its inverse map the set into itself. -/
def InvariantPositions (K : XGAK P C X) (A : Set X) : Prop :=
  ∀ a : P,
    Set.MapsTo (K.perm a) A A ∧
    Set.MapsTo (K.perm a).symm A A

/-- The set of card labels occupying an invariant position component is
preserved by every plaintext step.  This is the precise multiple-deck
invariant for a non-transitive XGAK action. -/
theorem image_invariantPositions_step
    (K : XGAK P C X) (A : Set X)
    (hA : K.InvariantPositions A)
    (D : X ≃ C) (a : P) :
    (K.toCipher.step D a) '' A = D '' A := by
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨K.perm a x, (hA a).1 hx, ?_⟩
    rfl
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(K.perm a).symm y, (hA a).2 hy, ?_⟩
    simp [XGAK.toCipher]

/-- Non-transitive XGAK remains coherently perfectly isomorphic; the general
XGAK proof never assumes transitivity of the position action. -/
theorem coherentlyPerfectlyIsomorphic_without_transitivity
    (K : XGAK P C X) :
    K.toCipher.CoherentlyPerfectlyIsomorphic :=
  K.coherentlyPerfectlyIsomorphic
/- TODO: Vacuous proof? -/

end XGAK
end IsomorphicCipher
