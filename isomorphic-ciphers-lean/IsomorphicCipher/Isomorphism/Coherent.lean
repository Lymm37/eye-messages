import IsomorphicCipher.Isomorphism.Perfect

namespace IsomorphicCipher

namespace Cipher

/-- Coherent perfect isomorphism is defined very slightly differently from perfect isomorphism.
One ciphertext permutation must work for all plaintext words for each fixed pair of states. -/
def CoherentlyPerfectlyIsomorphic (M : Cipher P C S) : Prop :=
  ∀ s t, ∃ σ : Equiv.Perm C, ∀ w,
    M.encrypt t w = (M.encrypt s w).map σ

/-- Every coherently perfect isomorphic cipher is perfectly isomorphic. -/
theorem coherent_implies_perfect
    {M : Cipher P C S}
    (h : M.CoherentlyPerfectlyIsomorphic) :
    M.PerfectlyIsomorphic := by
  intro s t w
  obtain ⟨σ, hσ⟩ := h s t
  exact ⟨σ, hσ w⟩

end Cipher

end IsomorphicCipher
