import IsomorphicCipher.Equivalence.Representability
import IsomorphicCipher.CTAK.CTAK

set_option autoImplicit false

universe uP uC uS uT uG

namespace IsomorphicCipher
namespace Cipher

variable
  {P : Type uP}
  {C : Type uC}
  {S : Type uS}
  {T : Type uT}

/-- Distinct internal states have distinct complete encryption behaviors. -/
def BehaviorDistinct
    (M : Cipher P C S) : Prop :=
  ∀ ⦃s t : S⦄,
    (∀ w : List P,
      M.encrypt s w = M.encrypt t w) →
    s = t

/-- It is enough for one one-symbol output map to distinguish all states. -/
theorem behaviorDistinct_of_output_injective
    (M : Cipher P C S)
    (a : P)
    (ha :
      Function.Injective
        (fun s => M.output s a)) :
    M.BehaviorDistinct := by
  intro s t hbehavior

  have hw :=
    hbehavior (a :: [])

  change
    M.output s a :: [] =
      M.output t a :: []
    at hw

  exact
    ha ((List.cons.inj hw).1)

/-- A realization map out of a behaviorally distinct source cipher is
injective. -/
theorem RealizedBy.stateMap_injective
    {M : Cipher P C S}
    {N : Cipher P C T}
    (hdistinct : M.BehaviorDistinct)
    {f : S → T}
    (hf :
      ∀ s w,
        N.encrypt (f s) w =
          M.encrypt s w) :
    Function.Injective f := by
  intro s t hst

  apply hdistinct
  intro w

  rw [
    ← hf s w,
    ← hf t w,
    hst
  ]

/-- A realization intertwines transitions when the target cipher has no
behaviorally duplicate states. -/
theorem RealizedBy.step_intertwines
    {M : Cipher P C S}
    {N : Cipher P C T}
    (hdistinct : N.BehaviorDistinct)
    {f : S → T}
    (hf :
      ∀ s w,
        N.encrypt (f s) w =
          M.encrypt s w)
    (s : S)
    (a : P) :
    N.step (f s) a =
      f (M.step s a) := by
  apply hdistinct
  intro w

  have hcons :=
    hf s (a :: w)

  change
    N.output (f s) a ::
        N.encrypt (N.step (f s) a) w =
      M.output s a ::
        M.encrypt (M.step s a) w
    at hcons

  have htail :
      N.encrypt (N.step (f s) a) w =
        M.encrypt (M.step s a) w :=
    (List.cons.inj hcons).2

  have hrepresented :=
    hf (M.step s a) w

  exact
    htail.trans hrepresented.symm

/-- A realization of a finite behaviorally distinct cipher has at least as
many target states. -/
theorem card_state_le_of_realizedBy
    [Fintype S]
    [Fintype T]
    {M : Cipher P C S}
    {N : Cipher P C T}
    (hdistinct : M.BehaviorDistinct)
    (hrealize : M.RealizedBy N) :
    Fintype.card S ≤
      Fintype.card T := by
  rcases hrealize with
    ⟨f, hf⟩

  exact
    Fintype.card_le_of_injective
      f
      (RealizedBy.stateMap_injective
        hdistinct hf)

/-- A finite behaviorally distinct cipher with more states than ciphertext
symbols cannot have a GCTAK realization. -/
theorem not_hasGCTAKRepresentation_of_card_ciphertext_lt_state
    [Fintype S]
    [Fintype C]
    (M : Cipher P C S)
    (hdistinct : M.BehaviorDistinct)
    (hcard :
      Fintype.card C <
        Fintype.card S) :
    ¬ Cipher.HasGCTAKRepresentation.{uP, uC, uS, uG} M := by
  intro hrepresentation

  rcases hrepresentation with
    ⟨G, instG, K, hrealize⟩

  letI : Group G :=
    instG

  letI : Fintype G :=
    Fintype.ofEquiv C K.encode.symm

  have hle :
      Fintype.card S ≤
        Fintype.card G :=
    card_state_le_of_realizedBy
      hdistinct hrealize

  have hGC :
      Fintype.card G =
        Fintype.card C :=
    Fintype.card_congr K.encode

  rw [hGC] at hle

  exact
    (Nat.not_le_of_gt hcard) hle

end Cipher
end IsomorphicCipher
