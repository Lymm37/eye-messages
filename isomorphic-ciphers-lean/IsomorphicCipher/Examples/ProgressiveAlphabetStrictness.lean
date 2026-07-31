import IsomorphicCipher.Examples.StrictnessInfrastructure

set_option autoImplicit false

universe uA uG

namespace IsomorphicCipher
namespace XGAK

variable
  {A : Type uA}

/-- A progressive/static alphabet cipher: plaintext `a` reads position `a`,
and no plaintext symbol changes the deck. -/
def progressiveAlphabet :
    XGAK A A A where
  read := id
  perm := fun _ =>
    Equiv.refl A

@[simp]
theorem progressiveAlphabet_output
    (D : A ≃ A)
    (a : A) :
    (progressiveAlphabet (A := A)).toCipher.output D a =
      D a :=
  rfl

@[simp]
theorem progressiveAlphabet_step
    (D : A ≃ A)
    (a : A) :
    (progressiveAlphabet (A := A)).toCipher.step D a =
      D := by
  rfl

theorem progressiveAlphabet_plaintextReversible :
    (progressiveAlphabet (A := A)).toCipher.PlaintextReversible := by
  intro D

  exact
    D.injective

/-- A nontrivial progressive alphabet cipher has no GAK realization. -/
theorem progressiveAlphabet_not_hasGAKRepresentation
    [Nontrivial A] :
    ¬ Cipher.HasGAKRepresentation.{uA, uA, uA, uG}
        (progressiveAlphabet (A := A)).toCipher := by
  intro hrepresentation

  rcases hrepresentation with
    ⟨G, instG, K, f, hf⟩

  letI : Group G :=
    instG

  let D₀ : A ≃ A :=
    Equiv.refl A

  let g₀ : G :=
    f D₀

  have houtput :
      ∀ a : A,
        K.toCipher.output g₀ a =
          a := by
    intro a

    have hw :=
      hf D₀ (a :: [])

    change
      K.toCipher.output (f D₀) a :: [] =
        (progressiveAlphabet (A := A)).toCipher.output D₀ a :: []
      at hw

    have hhead :=
      (List.cons.inj hw).1

    simpa [
      g₀,
      D₀
    ] using hhead

  have hplainCosetSurjective :
      Function.Surjective
        (fun a : A =>
          GAK.rightCoset
            K.hidden
            (K.plain a)) := by
    intro q

    let a : A :=
      K.label
        (GAK.rightMulEquiv
          K.hidden g₀ q)

    refine
      ⟨a, ?_⟩

    apply
      (GAK.rightMulEquiv
        K.hidden g₀).injective

    apply
      K.label.injective

    calc
      K.label
          (GAK.rightMulEquiv
            K.hidden g₀
            (GAK.rightCoset
              K.hidden
              (K.plain a))) =
        K.toCipher.output g₀ a := by
          rfl

      _ = a :=
        houtput a

      _ =
        K.label
          (GAK.rightMulEquiv
            K.hidden g₀ q) := by
          rfl

  have hstateFixed :
      ∀ a : A,
        ∀ w : List A,
          K.toCipher.encrypt
              (K.plain a * g₀) w =
            K.toCipher.encrypt g₀ w := by
    intro a w

    have hcons :=
      hf D₀ (a :: w)

    change
      K.toCipher.output (f D₀) a ::
          K.toCipher.encrypt
            (K.toCipher.step
              (f D₀) a) w =
        (progressiveAlphabet (A := A)).toCipher.output D₀ a ::
          (progressiveAlphabet (A := A)).toCipher.encrypt
              ((progressiveAlphabet (A := A)).toCipher.step D₀ a) w
      at hcons

    have htail :=
      (List.cons.inj hcons).2

    have htail' :
        K.toCipher.encrypt
            (K.plain a * g₀) w =
          (progressiveAlphabet (A := A)).toCipher.encrypt D₀ w := by
      simpa [
        g₀,
        GAK.toCipher
      ] using htail

    have hbase :
        K.toCipher.encrypt g₀ w =
          (progressiveAlphabet (A := A)).toCipher.encrypt D₀ w := by
      simpa [
        g₀
      ] using
        hf D₀ w

    exact
      htail'.trans hbase.symm

  have hplain_mem_hidden :
      ∀ a : A,
        K.plain a ∈
          K.hidden := by
    intro a

    rcases
        hplainCosetSurjective
          (GAK.rightCoset
            K.hidden 1)
      with
      ⟨b, hb⟩

    have hbmem :
        K.plain b ∈
          K.hidden := by
      have hsame :=
        (GAK.rightCoset_eq_iff
          K.hidden
          (K.plain b)
          1).1 hb

      change
        K.plain b * (1 : G)⁻¹ ∈
          K.hidden
        at hsame

      simpa using hsame

    have hw :=
      hstateFixed a (b :: [])

    change
      K.toCipher.output
            (K.plain a * g₀) b :: [] =
        K.toCipher.output g₀ b :: []
      at hw

    have hout :=
      (List.cons.inj hw).1

    change
      K.label
          (GAK.rightCoset
            K.hidden
            (K.plain b *
              (K.plain a * g₀))) =
        K.label
          (GAK.rightCoset
            K.hidden
            (K.plain b * g₀))
      at hout

    have hcoset :=
      K.label.injective hout

    have hcoset' :
        GAK.rightCoset
            K.hidden
            ((K.plain b *
              K.plain a) * g₀) =
          GAK.rightCoset
            K.hidden
            (K.plain b * g₀) := by
      simpa [mul_assoc] using hcoset

    have hsameWithState :=
      (GAK.rightCoset_eq_iff
        K.hidden
        ((K.plain b *
          K.plain a) * g₀)
        (K.plain b * g₀)).1
          hcoset'

    have hsame :=
      (GAK.sameRightCoset_mul_right_iff
        K.hidden
        (K.plain b *
          K.plain a)
        (K.plain b)
        g₀).1
          hsameWithState

    change
      (K.plain b *
          K.plain a) *
        (K.plain b)⁻¹ ∈
          K.hidden
      at hsame

    have hleft :=
      K.hidden.mul_mem
        (K.hidden.inv_mem hbmem)
        hsame

    have hfinal :=
      K.hidden.mul_mem
        hleft hbmem

    simpa [mul_assoc] using hfinal

  have hsubsingleton :
      Subsingleton A := by
    constructor
    intro a b

    calc
      a =
          K.toCipher.output g₀ a :=
        (houtput a).symm

      _ =
          K.toCipher.output g₀ b := by
        change
          K.label
              (GAK.rightCoset
                K.hidden
                (K.plain a * g₀)) =
            K.label
              (GAK.rightCoset
                K.hidden
                (K.plain b * g₀))

        apply congrArg K.label

        apply
          (GAK.rightCoset_eq_iff
            K.hidden
            (K.plain a * g₀)
            (K.plain b * g₀)).2

        apply
          (GAK.sameRightCoset_mul_right_iff
            K.hidden
            (K.plain a)
            (K.plain b)
            g₀).2

        change
          K.plain a *
              (K.plain b)⁻¹ ∈
            K.hidden

        exact
          K.hidden.mul_mem
            (hplain_mem_hidden a)
            (K.hidden.inv_mem
              (hplain_mem_hidden b))

      _ = b :=
        houtput b

  exact
    (not_nontrivial_iff_subsingleton.mpr
      hsubsingleton)
      inferInstance

end XGAK

namespace ProgressiveAlphabetStrictness

def cipher :
    XGAK (Fin 2) (Fin 2) (Fin 2) :=
  XGAK.progressiveAlphabet
    (A := Fin 2)

theorem hasXGAKRepresentation :
    Cipher.HasXGAKRepresentation.{0, 0, 0, 0}
      cipher.toCipher := by
  refine
    ⟨Fin 2, cipher, ?_⟩

  exact
    Cipher.RealizedBy.refl
      cipher.toCipher

theorem not_hasGAKRepresentation :
    ¬ Cipher.HasGAKRepresentation.{0, 0, 0, 0}
        cipher.toCipher :=
  XGAK.progressiveAlphabet_not_hasGAKRepresentation
    (A := Fin 2)

/-- Concrete strictness witness for `GAK ⊊ XGAK`. -/
theorem witness :
    Cipher.HasXGAKRepresentation.{0, 0, 0, 0}
        cipher.toCipher ∧
      ¬ Cipher.HasGAKRepresentation.{0, 0, 0, 0}
          cipher.toCipher :=
  ⟨hasXGAKRepresentation,
    not_hasGAKRepresentation⟩

end ProgressiveAlphabetStrictness
end IsomorphicCipher
