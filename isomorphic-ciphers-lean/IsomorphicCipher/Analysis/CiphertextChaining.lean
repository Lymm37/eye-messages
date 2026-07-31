import IsomorphicCipher.Beyond.CollisionTemplateTransformationXGAK

set_option autoImplicit false

universe uC uV

namespace IsomorphicCipher

/-!
# Ciphertext isomorphs and permutation chaining

The practical chaining graph starts from repeated ciphertext equality
patterns. Two ciphertext blocks are candidate isomorphs when they have the
same equality pattern. The collision-template development proves that this is
equivalent to the existence of a ciphertext-alphabet permutation carrying one
block to the other.

A valid permutation edge records such a witness between two observed blocks.
Edges compose and reverse exactly as the corresponding permutations do.
-/

/-- Two ciphertext blocks are candidate isomorphs when their repeated-symbol
patterns agree. -/
def CandidateIsomorph
    {C : Type uC}
    (u v : List C) : Prop :=
  SameEqualityPattern u v

/-- Candidate isomorphs are exactly blocks related by a ciphertext
permutation. -/
theorem candidateIsomorph_iff_exists_perm
    {C : Type uC}
    (u v : List C) :
    CandidateIsomorph u v ↔
      ∃ σ : Equiv.Perm C,
        v = u.map σ := by
  change
    SameEqualityPattern u v ↔
      TransformationSubstitutionEquivalent u v

  exact
    (transformationSubstitutionEquivalent_iff_sameEqualityPattern
      u v).symm

/-- A selected permutation witness between two ciphertext blocks. -/
def IsomorphWitness
    {C : Type uC}
    (u v : List C)
    (σ : Equiv.Perm C) : Prop :=
  v = u.map σ

/-- Identity is a witness from a block to itself. -/
theorem isomorphWitness_refl
    {C : Type uC}
    (u : List C) :
    IsomorphWitness u u
      (Equiv.refl C) := by
  simp [IsomorphWitness]

/-- Reverse a witnessed ciphertext isomorphism. -/
theorem IsomorphWitness.symm
    {C : Type uC}
    {u v : List C}
    {σ : Equiv.Perm C}
    (h : IsomorphWitness u v σ) :
    IsomorphWitness v u σ.symm := by
  unfold IsomorphWitness at h ⊢
  subst v
  simp

/-- Compose two witnessed ciphertext isomorphisms. -/
theorem IsomorphWitness.trans
    {C : Type uC}
    {u v w : List C}
    {σ τ : Equiv.Perm C}
    (huv : IsomorphWitness u v σ)
    (hvw : IsomorphWitness v w τ) :
    IsomorphWitness u w
      (σ.trans τ) := by
  unfold IsomorphWitness at huv hvw ⊢
  subst v
  subst w
  simp [List.map_map, Function.comp_def]

/-- A directed edge in a permutation chaining graph. -/
structure PermutationChainingEdge
    (V : Type uV)
    (C : Type uC) where
  source : V
  target : V
  perm : Equiv.Perm C

namespace PermutationChainingEdge

variable
  {V : Type uV}
  {C : Type uC}

/-- An edge is valid for a family of observed ciphertext blocks when its
permutation maps the source block to the target block. -/
def ValidFor
    (blocks : V → List C)
    (e : PermutationChainingEdge V C) : Prop :=
  blocks e.target =
    (blocks e.source).map e.perm

/-- Identity loop at a vertex. -/
def refl
    (v : V) :
    PermutationChainingEdge V C where
  source := v
  target := v
  perm := Equiv.refl C

theorem validFor_refl
    (blocks : V → List C)
    (v : V) :
    (refl (C := C) v).ValidFor blocks := by
  simp [ValidFor, refl]

/-- Reverse an edge and invert its permutation. -/
def reverse
    (e : PermutationChainingEdge V C) :
    PermutationChainingEdge V C where
  source := e.target
  target := e.source
  perm := e.perm.symm

theorem ValidFor.reverse
    {blocks : V → List C}
    {e : PermutationChainingEdge V C}
    (h : e.ValidFor blocks) :
    e.reverse.ValidFor blocks := by
  change
    blocks e.source =
      (blocks e.target).map e.perm.symm

  rw [h]
  simp [List.map_map, Function.comp_def]

/-- Compose two adjacent permutation edges. -/
def comp
    (e f : PermutationChainingEdge V C)
    (_h : e.target = f.source) :
    PermutationChainingEdge V C where
  source := e.source
  target := f.target
  perm := e.perm.trans f.perm

/-- Valid adjacent edges compose to a valid chaining edge. -/
theorem ValidFor.comp
    {blocks : V → List C}
    {e f : PermutationChainingEdge V C}
    (he : e.ValidFor blocks)
    (hf : f.ValidFor blocks)
    (hmatch : e.target = f.source) :
    (e.comp f hmatch).ValidFor blocks := by
  change
    blocks f.target =
      (blocks e.source).map
        (e.perm.trans f.perm)

  rw [hf, ← hmatch, he]
  simp [List.map_map, Function.comp_def]

/-- Every valid edge connects candidate-isomorphic ciphertext blocks. -/
theorem candidateIsomorph_of_validFor
    {blocks : V → List C}
    {e : PermutationChainingEdge V C}
    (h : e.ValidFor blocks) :
    CandidateIsomorph
      (blocks e.source)
      (blocks e.target) := by
  apply
    (candidateIsomorph_iff_exists_perm
      (blocks e.source)
      (blocks e.target)).2
  exact ⟨e.perm, h⟩

/-- Every candidate-isomorphic pair of blocks supplies at least one valid
permutation edge. -/
theorem exists_validEdge_of_candidateIsomorph
    (blocks : V → List C)
    (v w : V)
    (h :
      CandidateIsomorph
        (blocks v)
        (blocks w)) :
    ∃ e : PermutationChainingEdge V C,
      e.source = v ∧
      e.target = w ∧
      e.ValidFor blocks := by
  rcases
      (candidateIsomorph_iff_exists_perm
        (blocks v)
        (blocks w)).1 h
    with ⟨σ, hσ⟩
  refine
    ⟨
      { source := v
        target := w
        perm := σ },
      rfl,
      rfl,
      hσ
    ⟩

end PermutationChainingEdge

end IsomorphicCipher
