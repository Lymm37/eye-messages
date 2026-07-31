import IsomorphicCipher.GAK.GAK
import IsomorphicCipher.GAK.GAKConditions
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

universe uP uC uG

namespace IsomorphicCipher
namespace GAK

variable {P : Type uP} {C : Type uC} {G : Type uG} [Group G]

/-! # Finite plaintext bounds for GAK -/

/-- A plaintext-reversible finite GAK has no more plaintext symbols than
visible right cosets. -/
theorem card_plaintext_le_card_rightCosets
    (K : GAK P C G)
    [Fintype P]
    [Fintype (RightCoset K.hidden)]
    (hrev : K.toCipher.PlaintextReversible) :
    Fintype.card P ≤ Fintype.card (RightCoset K.hidden) :=
  Fintype.card_le_of_injective
    K.plainCoset
    ((K.plaintextReversible_iff_injective_plainCoset).1 hrev)

/-- The coset space and ciphertext alphabet have equal cardinality. -/
theorem card_rightCosets_eq_card_ciphertext
    (K : GAK P C G)
    [Fintype (RightCoset K.hidden)]
    [Fintype C] :
    Fintype.card (RightCoset K.hidden) = Fintype.card C :=
  Fintype.card_congr K.label

/-- Therefore a plaintext-reversible finite GAK has no more plaintext symbols
than ciphertext symbols. -/
theorem card_plaintext_le_card_ciphertext
    (K : GAK P C G)
    [Fintype P]
    [Fintype C]
    (hrev : K.toCipher.PlaintextReversible) :
    Fintype.card P ≤ Fintype.card C :=
  Fintype.card_le_of_injective
    K.visiblePlain
    ((K.plaintextReversible_iff_injective_visiblePlain).1 hrev)

/-- If every coset is used, the reversible plaintext alphabet reaches the
maximum possible size. -/
theorem card_plaintext_eq_card_rightCosets
    (K : GAK P C G)
    [Fintype P]
    [Fintype (RightCoset K.hidden)]
    (hrev : K.toCipher.PlaintextReversible)
    (hfull : K.UsesEveryRightCoset) :
    Fintype.card P = Fintype.card (RightCoset K.hidden) := by
  classical
  exact Fintype.card_congr
    (Equiv.ofBijective K.plainCoset
      ⟨(K.plaintextReversible_iff_injective_plainCoset).1 hrev,
        hfull⟩)

/-- At maximum reversible size, plaintext and ciphertext cardinalities agree. -/
theorem card_plaintext_eq_card_ciphertext
    (K : GAK P C G)
    [Fintype P]
    [Fintype C]
    [Fintype (RightCoset K.hidden)]
    (hrev : K.toCipher.PlaintextReversible)
    (hfull : K.UsesEveryRightCoset) :
    Fintype.card P = Fintype.card C := by
  rw [K.card_plaintext_eq_card_rightCosets hrev hfull]
  exact K.card_rightCosets_eq_card_ciphertext

/-- If the cipher avoids doubles consistently, then the plaintext alphabet cardinality
must be strictly smaller than the ciphertext alphabet cardinality. -/
theorem card_plaintext_lt_card_ciphertext
    (K : GAK P C G)
    [Fintype P]
    [Fintype C]
    (hrev : K.toCipher.PlaintextReversible)
    (hndbl : K.NoDoubledCiphertext) :
    Fintype.card P < Fintype.card C := by
  apply Fintype.card_lt_of_injective_not_surjective
    K.visiblePlain
    ((K.plaintextReversible_iff_injective_visiblePlain).1 hrev)
  intro hsurj
  have hfull : K.UsesEveryRightCoset := by
    intro q
    rcases hsurj (K.label q) with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply K.label.injective
    simpa [visiblePlain] using ha
  exact (K.not_noDoubled_of_usesEveryRightCoset hfull) hndbl

end GAK
end IsomorphicCipher
