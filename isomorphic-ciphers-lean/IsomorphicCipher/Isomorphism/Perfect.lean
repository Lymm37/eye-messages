import IsomorphicCipher.Core
import Mathlib.Data.Set.Basic

namespace IsomorphicCipher

namespace Cipher

/-- Perfect isomorphism. For every pair of states and plaintext word, there is
some permutation which maps between the ciphertexts produced by encrypting that
word starting from the two states. The witnessing ciphertext permutation may vary
with the plaintext word. -/
def PerfectlyIsomorphic (M : Cipher P C S) : Prop :=
  ∀ s t w, ∃ σ : Equiv.Perm C,
    M.encrypt t w = (M.encrypt s w).map σ


/-- A cipher is isomorphic on a set of words when every pair of initial states produces
isomorphic ciphertexts for every plaintext word in the set.

The witnessing ciphertext permutation may depend on both states and on the
tested plaintext word.

This excludes partially isomorphic ciphers, where some initial states result in
non-isomorphic ciphertexts for the same plaintext word.
-/
def IsomorphicOn
    (M : Cipher P C S)
    (tests : Set (List P)) : Prop :=
  ∀ (s t : S) (w : List P),
    w ∈ tests →
    ∃ σ : Equiv.Perm C,
      M.encrypt t w =
        (M.encrypt s w).map σ

/-- Restricting the plaintext test domain preserves isomorphism. -/
theorem IsomorphicOn.mono
    (M : Cipher P C S)
    {smaller larger : Set (List P)}
    (hsubset : smaller ⊆ larger)
    (hlarge : M.IsomorphicOn larger) :
    M.IsomorphicOn smaller := by
  intro s t w hw
  exact hlarge s t w (hsubset hw)

/-- Perfect isomorphism implies isomorphism on every selected test domain. -/
theorem PerfectlyIsomorphic.isomorphicOn
    (M : Cipher P C S)
    (h : M.PerfectlyIsomorphic)
    (tests : Set (List P)) :
    M.IsomorphicOn tests := by
  intro s t w _
  exact h s t w

/-- The existing `PerfectlyIsomorphic` definition is exactly isomorphism on all
plaintext words. -/
theorem perfectlyIsomorphic_iff_isomorphicOn_univ
    (M : Cipher P C S) :
    M.PerfectlyIsomorphic ↔ M.IsomorphicOn Set.univ := by
  constructor
  · intro h s t w _
    exact h s t w
  · intro h s t w
    exact h s t w (Set.mem_univ w)

/- Isomorphism on different scales here is a bit of a placeholder here for now.
An example of a cipher which has perfect phrase isomorphism but not full
perfect isomorphism is the Ragbaby cipher, which is like a progressive alphabet
cipher, but adds an extra rule at the word boundaries. -/

/-- There are less perfect notions of isomorphism, depending on the scale of the
plaintext. These apply to ciphers which have extra rules on word boundaries or sentence
boundaries, which can also be considered in this cipher model as having additional
plaintext characters which contain those word or sentence boundaries.
For now this is a bit of a placeholder. -/
structure IsomorphismScales (P : Type uP) where
  observed : Set (List P)
  word : Set (List P)
  phrase : Set (List P)
  observed_subset_word : observed ⊆ word
  word_subset_phrase : word ⊆ phrase

namespace IsomorphismScales

/-- Perfect isomorphism implies phrase-scale isomorphism for every chosen
phrase domain. -/
theorem perfect_implies_phrase
    (M : Cipher P C S) (D : IsomorphismScales P)
    (h : M.PerfectlyIsomorphic) :
    M.IsomorphicOn D.phrase := by
  rw [perfectlyIsomorphic_iff_isomorphicOn_univ M] at h
  exact IsomorphicOn.mono M (Set.subset_univ D.phrase) h

/-- Phrase-scale isomorphism implies word-scale isomorphism whenever every word
test is included among the phrase tests. -/
theorem phrase_implies_word
    (M : Cipher P C S) (D : IsomorphismScales P)
    (h : M.IsomorphicOn D.phrase) :
    M.IsomorphicOn D.word :=
  IsomorphicOn.mono M D.word_subset_phrase h

/-- Word-scale isomorphism implies the weakest selected isomorphism tests. -/
theorem word_implies_observed
    (M : Cipher P C S) (D : IsomorphismScales P)
    (h : M.IsomorphicOn D.word) :
    M.IsomorphicOn D.observed :=
  IsomorphicOn.mono M D.observed_subset_word h

/-- The non-strict logical part of the upper isomorphic-cipher hierarchy. -/
theorem upper_hierarchy
    (M : Cipher P C S) (D : IsomorphismScales P)
    (h : M.PerfectlyIsomorphic) :
    M.IsomorphicOn D.phrase ∧
      M.IsomorphicOn D.word ∧
      M.IsomorphicOn D.observed := by
  have hphrase := perfect_implies_phrase M D h
  have hword := phrase_implies_word M D hphrase
  exact ⟨hphrase, hword, word_implies_observed M D hword⟩

end IsomorphismScales

end Cipher

end IsomorphicCipher
