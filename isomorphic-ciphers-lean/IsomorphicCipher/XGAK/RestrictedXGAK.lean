import IsomorphicCipher.XGAK.XGAK

namespace IsomorphicCipher

/-- Only allow a subset of deck states. This doesn't change much, but it might be worth looking into. -/
structure RestrictedXGAK
    (P : Type uP)
    (C : Type uC)
    (X : Type uX) where
  setting : XGAK P C X
  Allowed : Set (X ≃ C)
  nonempty_allowed : Allowed.Nonempty
  step_closed :
    ∀ D ∈ Allowed, ∀ a,
      setting.toCipher.step D a ∈ Allowed

namespace RestrictedXGAK



end RestrictedXGAK

end IsomorphicCipher
