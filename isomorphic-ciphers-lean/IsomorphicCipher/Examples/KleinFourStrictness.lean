import IsomorphicCipher.Examples.StrictnessInfrastructure

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

set_option autoImplicit false

universe uG uH

namespace IsomorphicCipher

namespace GCTAK

variable
  {G : Type uG}
  [Group G]

/-- The regular GCTAK over `G`. -/
def regular :
    GCTAK G G G where
  plain := id
  encode := Equiv.refl G

@[simp]
theorem regular_output
    (s a : G) :
    (regular (G := G)).toCipher.output s a =
      a * s :=
  rfl

@[simp]
theorem regular_step
    (s a : G) :
    (regular (G := G)).toCipher.step s a =
      a * s :=
  rfl

theorem regular_behaviorDistinct :
    (regular (G := G)).toCipher.BehaviorDistinct := by
  apply
    Cipher.behaviorDistinct_of_output_injective
      (regular (G := G)).toCipher
      1

  intro s t hst

  simpa only [
    regular_output,
    one_mul
  ] using hst

theorem regular_plaintextReversible :
    (regular (G := G)).toCipher.PlaintextReversible := by
  apply
    (GCTAK.plaintextReversible_iff
      (regular (G := G))).2

  exact
    Function.injective_id

/-- Any CTAK realization of the regular GCTAK induces an injective
homomorphism from `G` into the cyclic CTAK state group. -/
theorem isCyclic_of_regular_realizedBy_CTAK
    {H : Type uH}
    [Group H]
    [IsCyclic H]
    (K : CTAK G G H)
    (hrealize :
      (regular (G := G)).toCipher.RealizedBy
        K.toCipher) :
    IsCyclic G := by
  rcases hrealize with
    ⟨f, hf⟩

  have hfInjective :
      Function.Injective f :=
    Cipher.RealizedBy.stateMap_injective
      (regular_behaviorDistinct (G := G))
      hf

  have htargetDistinct :
      K.toCipher.BehaviorDistinct := by
    apply
      Cipher.behaviorDistinct_of_output_injective
        K.toCipher
        1

    intro x y hxy

    exact
      mul_left_cancel
        (K.toGCTAK.encode.injective hxy)

  have hintertwine :
      ∀ a s : G,
        K.toGCTAK.plain a * f s =
          f (a * s) := by
    intro a s

    have h :=
      Cipher.RealizedBy.step_intertwines
        htargetDistinct hf s a

    change
      K.toGCTAK.plain a * f s =
        f ((regular (G := G)).plain a * s)
      at h

    simpa [regular] using h

  let φ : G →* H :=
    { toFun :=
        K.toGCTAK.plain

      map_one' := by
        have h :=
          hintertwine 1 1

        have hcancel :
            K.toGCTAK.plain 1 * f 1 =
              1 * f 1 := by
          simpa using h

        exact
          mul_right_cancel hcancel

      map_mul' := by
        intro a b

        have hab1 :
            K.toGCTAK.plain (a * b) * f 1 =
              f (a * b) := by
          simpa using
            hintertwine (a * b) 1

        have ha :
            K.toGCTAK.plain a * f b =
              f (a * b) :=
          hintertwine a b

        have hb1 :
            K.toGCTAK.plain b * f 1 =
              f b := by
          simpa using
            hintertwine b 1

        have hcancel :
            K.toGCTAK.plain (a * b) * f 1 =
              (K.toGCTAK.plain a *
                K.toGCTAK.plain b) * f 1 := by
          calc
            K.toGCTAK.plain (a * b) * f 1 =
                f (a * b) :=
              hab1

            _ =
                K.toGCTAK.plain a * f b :=
              ha.symm

            _ =
                K.toGCTAK.plain a *
                  (K.toGCTAK.plain b * f 1) := by
              rw [hb1]

            _ =
                (K.toGCTAK.plain a *
                  K.toGCTAK.plain b) * f 1 := by
              rw [mul_assoc]

        exact
          mul_right_cancel hcancel }

  have hφInjective :
      Function.Injective φ := by
    intro a b hab

    change
      K.toGCTAK.plain a =
        K.toGCTAK.plain b
      at hab

    apply hfInjective

    calc
      f a =
          K.toGCTAK.plain a * f 1 := by
        simpa using
          (hintertwine a 1).symm

      _ =
          K.toGCTAK.plain b * f 1 := by
        rw [hab]

      _ =
          f b := by
        simpa using
          hintertwine b 1

  exact
    isCyclic_of_injective
      φ hφInjective

theorem regular_not_hasCTAKRepresentation
    (hnoncyclic :
      ¬ IsCyclic G) :
    ¬ Cipher.HasCTAKRepresentation.{uG, uG, uG, uH}
        (regular (G := G)).toCipher := by
  intro hrepresentation

  rcases hrepresentation with
    ⟨H, instH, instCyclic, K, hrealize⟩

  letI : Group H :=
    instH

  letI : IsCyclic H :=
    instCyclic

  exact
    hnoncyclic
      (isCyclic_of_regular_realizedBy_CTAK
        (G := G) K hrealize)

end GCTAK

namespace KleinFourStrictness

abbrev V4 :=
  Multiplicative
    (ZMod 2 × ZMod 2)

def cipher :
    GCTAK V4 V4 V4 :=
  GCTAK.regular (G := V4)

theorem hasGCTAKRepresentation :
    Cipher.HasGCTAKRepresentation.{0, 0, 0, 0}
      cipher.toCipher := by
  refine
    ⟨V4, inferInstance, cipher, ?_⟩

  exact
    Cipher.RealizedBy.refl
      cipher.toCipher

theorem not_hasCTAKRepresentation :
    ¬ Cipher.HasCTAKRepresentation.{0, 0, 0, 0}
        cipher.toCipher := by
  apply
    GCTAK.regular_not_hasCTAKRepresentation
      (G := V4)

  exact
    IsKleinFour.not_isCyclic
      (G := V4)

/-- Concrete strictness witness for `CTAK ⊊ GCTAK`. -/
theorem witness :
    Cipher.HasGCTAKRepresentation.{0, 0, 0, 0}
        cipher.toCipher ∧
      ¬ Cipher.HasCTAKRepresentation.{0, 0, 0, 0}
          cipher.toCipher :=
  ⟨hasGCTAKRepresentation,
    not_hasCTAKRepresentation⟩

end KleinFourStrictness
end IsomorphicCipher
