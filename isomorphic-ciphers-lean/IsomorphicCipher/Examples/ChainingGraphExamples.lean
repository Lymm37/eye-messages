import IsomorphicCipher.Analysis.ChainingGraph

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour

set_option autoImplicit false

universe uG uH

namespace IsomorphicCipher

/-!
# Chaining-graph invariants and the Klein-four example

A complete rooted Cayley graph whose edge colours are themselves identified
with group elements determines the group multiplication. Consequently, a
rooted colour-preserving equivalence of complete Cayley graphs induces a group
isomorphism.

This gives a direct chaining-graph obstruction between the Klein-four GCTAK
example and every CTAK state group: the former is noncyclic, whereas every
CTAK state group is cyclic.

This is a structural graph distinction. Turning it into a theorem about the
weaker behavioral `RealizedBy` relation still requires the behavioral
minimal-state quotient discussed elsewhere in the project.
-/

/-- A rooted colour-preserving equivalence of complete left Cayley graphs.

`vertexEquiv` renames vertices and `colourEquiv` renames edge colours.
Preservation of every Cayley edge recovers multiplication. -/
structure RootedLeftCayleyEquiv
    (G : Type uG)
    (H : Type uH)
    [Group G]
    [Group H] where
  vertexEquiv : G ≃ H
  colourEquiv : G ≃ H
  map_one :
    vertexEquiv 1 = 1
  map_target :
    ∀ g x : G,
      vertexEquiv (g * x) =
        colourEquiv g *
          vertexEquiv x

namespace RootedLeftCayleyEquiv

variable
  {G : Type uG}
  {H : Type uH}
  [Group G]
  [Group H]

/-- Vertex and colour renamings agree, because both describe the edge from the
root. -/
theorem vertexEquiv_eq_colourEquiv
    (E : RootedLeftCayleyEquiv G H)
    (g : G) :
    E.vertexEquiv g =
      E.colourEquiv g := by
  calc
    E.vertexEquiv g =
        E.vertexEquiv (g * 1) := by
      simp
    _ =
        E.colourEquiv g *
          E.vertexEquiv 1 :=
      E.map_target g 1
    _ =
        E.colourEquiv g := by
      rw [E.map_one]
      simp

/-- A rooted colour-preserving Cayley-graph equivalence induces a group
isomorphism. -/
def toMulEquiv
    (E : RootedLeftCayleyEquiv G H) :
    G ≃* H where
  toEquiv := E.colourEquiv
  map_mul' := by
    intro g h
    calc
      E.colourEquiv (g * h) =
          E.vertexEquiv (g * h) :=
        (E.vertexEquiv_eq_colourEquiv
          (g * h)).symm
      _ =
          E.colourEquiv g *
            E.vertexEquiv h :=
        E.map_target g h
      _ =
          E.colourEquiv g *
            E.colourEquiv h := by
        rw [E.vertexEquiv_eq_colourEquiv h]

end RootedLeftCayleyEquiv

/-- Cyclicity transfers backward across a multiplicative equivalence. -/
theorem isCyclic_of_mulEquiv
    {G : Type uG}
    {H : Type uH}
    [Group G]
    [Group H]
    (e : G ≃* H)
    [IsCyclic H] :
    IsCyclic G := by
  constructor

  rcases
      IsCyclic.exists_generator
        (α := H)
    with ⟨h, hh⟩

  refine ⟨e.symm h, ?_⟩
  intro g

  have hg :
      e g ∈ Subgroup.zpowers h :=
    hh (e g)

  rw [Subgroup.mem_zpowers_iff] at hg
  rcases hg with ⟨n, hn⟩

  refine ⟨n, ?_⟩
  apply e.injective
  simpa using hn

/-- A complete rooted Cayley chaining graph of a Klein-four group cannot be
equivalent to the complete rooted Cayley graph of a cyclic group. -/
theorem no_rootedLeftCayleyEquiv_kleinFour_cyclic
    {G : Type uG}
    {H : Type uH}
    [Group G]
    [Group H]
    [IsKleinFour G]
    [IsCyclic H] :
    ¬ Nonempty
        (RootedLeftCayleyEquiv G H) := by
  rintro ⟨E⟩
  letI : IsCyclic G :=
    isCyclic_of_mulEquiv E.toMulEquiv
  exact
    IsKleinFour.not_isCyclic
      (G := G)
      (inferInstance : IsCyclic G)

/-- Every edge colour in a Klein-four Cayley graph is an involution. -/
theorem kleinFour_colour_twice_returns
    {G : Type uG}
    [Group G]
    [IsKleinFour G]
    (g x : G) :
    g * (g * x) = x := by
  rw [← mul_assoc, IsKleinFour.mul_self]
  simp

end IsomorphicCipher
