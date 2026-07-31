import IsomorphicCipher.Beyond.CollisionTemplateTransformationXGAK

set_option autoImplicit false

universe uP uC uX

namespace IsomorphicCipher

/-!
# Equivalence of perfect and collision-template transformation XGAKs

`PerfectTransformationXGAK` stores the tracewise perfect-isomorphism
condition.  A collision-template transformation XGAK stores one invariant
observable collision pattern instead.

They describe exactly the same underlying `TransformationXGAK` settings.
The collision-template presentation has an additional noncanonical template
choice, so the raw structure types are equivalent only after quotienting by
equality of the underlying setting.
-/

namespace TransformationXGAK

variable
  {P : Type uP}
  {C : Type uC}
  {X : Type uX}

/-- A transformation XGAK admits a collision-template presentation. -/
def HasCollisionTemplate
    (K : TransformationXGAK P C X) : Prop :=
  ∃ template : X → C,
    K.CollisionPatternInvariant template ∧
      ∀ D : K.State,
        K.CompatibleWithTemplate template D.1

/-- Admitting a collision template is exactly perfect isomorphism. -/
theorem hasCollisionTemplate_iff_perfectlyIsomorphic
    (K : TransformationXGAK P C X) :
    K.HasCollisionTemplate ↔
      K.toCipher.PerfectlyIsomorphic := by
  constructor
  · rintro ⟨template, hinvariant, hcompatible⟩

    let L :
        CollisionTemplateTransformationXGAK P C X :=
      { setting := K
        template := template
        collision_invariant := hinvariant
        allowed_compatible := hcompatible }

    exact L.perfectlyIsomorphic

  · intro hperfect
    exact
      K.exists_collisionTemplate_of_perfectlyIsomorphic
        hperfect

/-- Admitting a collision template is exactly the tracewise condition stored
by `PerfectTransformationXGAK`. -/
theorem hasCollisionTemplate_iff_tracewisePerfectlyIsomorphic
    (K : TransformationXGAK P C X) :
    K.HasCollisionTemplate ↔
      K.TracewisePerfectlyIsomorphic := by
  calc
    K.HasCollisionTemplate
        ↔ K.toCipher.PerfectlyIsomorphic :=
      K.hasCollisionTemplate_iff_perfectlyIsomorphic

    _ ↔ K.TracewisePerfectlyIsomorphic :=
      K.tracewisePerfectlyIsomorphic_iff.symm

namespace CollisionTemplateTransformationXGAK

variable
  (K : CollisionTemplateTransformationXGAK P C X)

/-- Forgetting the template preserves the underlying setting. -/
@[simp]
theorem toPerfectTransformationXGAK_setting :
    K.toPerfectTransformationXGAK.setting =
      K.setting :=
  rfl

/-- Forgetting the template preserves the generated cipher. -/
@[simp]
theorem toPerfectTransformationXGAK_toCipher :
    K.toPerfectTransformationXGAK.toCipher =
      K.toCipher :=
  rfl

end CollisionTemplateTransformationXGAK
end TransformationXGAK

namespace PerfectTransformationXGAK

variable
  {P : Type uP}
  {C : Type uC}
  {X : Type uX}

/-- A perfect-transformation bundle is determined by its underlying setting;
the remaining field is proposition-valued. -/
theorem ext_setting
    {K L : PerfectTransformationXGAK P C X}
    (h : K.setting = L.setting) :
    K = L := by
  cases K with
  | mk Ksetting Kperfect =>
      cases L with
      | mk Lsetting Lperfect =>
          dsimp at h
          subst Lsetting
          rfl

variable
  (K : PerfectTransformationXGAK P C X)

/-- Choosing a collision template preserves the underlying setting. -/
@[simp]
theorem toCollisionTemplateTransformationXGAK_setting :
    K.toCollisionTemplateTransformationXGAK.setting =
      K.setting :=
  rfl

/-- Choosing a collision template preserves the generated cipher. -/
@[simp]
theorem toCollisionTemplateTransformationXGAK_toCipher :
    K.toCollisionTemplateTransformationXGAK.toCipher =
      K.toCipher :=
  rfl

/-- Perfect → collision template → perfect is the identity. -/
@[simp]
theorem toPerfect_toCollisionTemplate :
    TransformationXGAK.CollisionTemplateTransformationXGAK.toPerfectTransformationXGAK
        (PerfectTransformationXGAK.toCollisionTemplateTransformationXGAK K) =
      K := by
  apply ext_setting
  rfl

end PerfectTransformationXGAK

namespace TransformationXGAK
namespace CollisionTemplateTransformationXGAK

variable
  {P : Type uP}
  {C : Type uC}
  {X : Type uX}

/-- Two template presentations are equivalent when they have the same
underlying transformation XGAK setting. -/
def SameSetting
    (K L : CollisionTemplateTransformationXGAK P C X) : Prop :=
  K.setting = L.setting

theorem sameSetting_refl
    (K : CollisionTemplateTransformationXGAK P C X) :
    SameSetting K K :=
  rfl

theorem sameSetting_symm
    {K L : CollisionTemplateTransformationXGAK P C X}
    (h : SameSetting K L) :
    SameSetting L K :=
  h.symm

theorem sameSetting_trans
    {K L N : CollisionTemplateTransformationXGAK P C X}
    (hKL : SameSetting K L)
    (hLN : SameSetting L N) :
    SameSetting K N :=
  hKL.trans hLN

/-- The setoid that forgets only the noncanonical template choice. -/
def sameSettingSetoid :
    Setoid (CollisionTemplateTransformationXGAK P C X) where
  r := SameSetting
  iseqv := by
    constructor
    · exact sameSetting_refl
    · intro K L h
      exact sameSetting_symm h
    · intro K L N hKL hLN
      exact sameSetting_trans hKL hLN

/-- Collision-template presentations modulo template choice. -/
abbrev ModTemplateChoice :=
  Quotient
    (sameSettingSetoid
      (P := P) (C := C) (X := X))

/-- Forget the template choice on a quotient class. -/
def quotientToPerfect :
    ModTemplateChoice
        (P := P) (C := C) (X := X) →
      PerfectTransformationXGAK P C X :=
  Quotient.lift
    (fun K => K.toPerfectTransformationXGAK)
    (by
      intro K L hsetting
      apply PerfectTransformationXGAK.ext_setting
      exact hsetting)

/-- Choose a template for a perfect bundle and pass to its quotient class. -/
noncomputable def perfectToQuotient
    (K : PerfectTransformationXGAK P C X) :
    ModTemplateChoice
      (P := P) (C := C) (X := X) :=
  Quotient.mk
    (sameSettingSetoid
      (P := P) (C := C) (X := X))
    K.toCollisionTemplateTransformationXGAK

@[simp]
theorem quotientToPerfect_perfectToQuotient
    (K : PerfectTransformationXGAK P C X) :
    quotientToPerfect
        (perfectToQuotient K) =
      K :=
  PerfectTransformationXGAK.toPerfect_toCollisionTemplate K

@[simp]
theorem perfectToQuotient_quotientToPerfect
    (q : ModTemplateChoice
      (P := P) (C := C) (X := X)) :
    perfectToQuotient
        (quotientToPerfect q) =
      q := by
  refine Quotient.inductionOn q ?_
  intro K
  apply Quotient.sound
  rfl

/-- Exact equivalence after quotienting away the template choice. -/
noncomputable def modTemplateChoiceEquivPerfect :
    ModTemplateChoice
        (P := P) (C := C) (X := X) ≃
      PerfectTransformationXGAK P C X where
  toFun := quotientToPerfect
  invFun := perfectToQuotient
  left_inv := perfectToQuotient_quotientToPerfect
  right_inv := quotientToPerfect_perfectToQuotient

/-- Every perfect bundle has a collision-template presentation. -/
theorem toPerfectTransformationXGAK_surjective :
    Function.Surjective
      (fun K : CollisionTemplateTransformationXGAK P C X =>
        K.toPerfectTransformationXGAK) := by
  intro K
  refine
    ⟨K.toCollisionTemplateTransformationXGAK, ?_⟩
  exact PerfectTransformationXGAK.toPerfect_toCollisionTemplate K

/-- Existence of the two bundled presentations is equivalent. -/
theorem nonempty_collisionTemplate_iff_nonempty_perfect :
    Nonempty
        (CollisionTemplateTransformationXGAK P C X) ↔
      Nonempty
        (PerfectTransformationXGAK P C X) := by
  constructor
  · rintro ⟨K⟩
    exact ⟨K.toPerfectTransformationXGAK⟩
  · rintro ⟨K⟩
    exact ⟨K.toCollisionTemplateTransformationXGAK⟩

end CollisionTemplateTransformationXGAK
end TransformationXGAK

end IsomorphicCipher
