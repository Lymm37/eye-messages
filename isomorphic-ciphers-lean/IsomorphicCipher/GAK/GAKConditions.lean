import IsomorphicCipher.GAK.GAK

set_option autoImplicit false

universe uP uC uG

namespace IsomorphicCipher
namespace GAK

variable {P : Type uP} {C : Type uC} {G : Type uG} [Group G]

/-!
# Additional elementary conditions on GAK

The basic plaintext-reversibility/coset-injectivity equivalence belongs in
`GAK.lean`.  This file now contains only the independent adjacent-ciphertext
condition.
-/

/-- The visible ciphertext of the current group state, before another
plaintext symbol is processed. -/
def currentCiphertext
    (K : GAK P C G)
    (g : G) : C :=
  K.label (rightCoset K.hidden g)

/-- No plaintext mapping element lies in the hidden subgroup. -/
def AvoidsHiddenSubgroup
    (K : GAK P C G) : Prop :=
  ∀ a : P,
    K.plain a ∉ K.hidden

/-- No next ciphertext repeats the current visible ciphertext. -/
def NoDoubledCiphertext
    (K : GAK P C G) : Prop :=
  ∀ g : G, ∀ a : P,
    K.toCipher.output g a ≠ K.currentCiphertext g

/-- The next ciphertext equals the current ciphertext exactly when the
plaintext mapping element lies in the hidden subgroup. -/
theorem next_output_eq_current_iff_mem
    (K : GAK P C G)
    (a : P)
    (g : G) :
    K.toCipher.output g a = K.currentCiphertext g ↔
      K.plain a ∈ K.hidden := by
  constructor
  · intro h
    change
      K.label (rightCoset K.hidden (K.plain a * g)) =
        K.label (rightCoset K.hidden g)
      at h
    have hcoset :
        rightCoset K.hidden (K.plain a * g) =
          rightCoset K.hidden g :=
      K.label.injective h
    have hsame :=
      (rightCoset_eq_iff K.hidden _ _).1 hcoset
    simpa [SameRightCoset, mul_assoc] using hsame
  · intro h
    change
      K.label (rightCoset K.hidden (K.plain a * g)) =
        K.label (rightCoset K.hidden g)
    apply congrArg K.label
    apply (rightCoset_eq_iff K.hidden _ _).2
    simpa [SameRightCoset, mul_assoc] using h

/-- Avoiding the hidden subgroup is exactly avoiding adjacent doubles. -/
theorem noDoubledCiphertext_iff
    (K : GAK P C G) :
    K.NoDoubledCiphertext ↔
      K.AvoidsHiddenSubgroup := by
  constructor
  · intro h a ha
    exact h 1 a ((K.next_output_eq_current_iff_mem a 1).2 ha)
  · intro h g a heq
    exact h a ((K.next_output_eq_current_iff_mem a g).1 heq)

/-- If every right coset is used, some plaintext lies in the hidden subgroup. -/
theorem exists_plain_mem_hidden_of_usesEveryRightCoset
    (K : GAK P C G)
    (hfull : K.UsesEveryRightCoset) :
    ∃ a : P,
      K.plain a ∈ K.hidden := by
  rcases hfull (rightCoset K.hidden 1) with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have hsame := (rightCoset_eq_iff K.hidden _ _).1 ha
  simpa [SameRightCoset] using hsame

/-- A GAK that uses every coset must allow at least one adjacent doubled
ciphertext. -/
theorem not_noDoubled_of_usesEveryRightCoset
    (K : GAK P C G)
    (hfull : K.UsesEveryRightCoset) :
    ¬ K.NoDoubledCiphertext := by
  intro hnodouble
  have havoid := (K.noDoubledCiphertext_iff).1 hnodouble
  rcases K.exists_plain_mem_hidden_of_usesEveryRightCoset hfull with ⟨a, ha⟩
  exact havoid a ha

end GAK
end IsomorphicCipher
