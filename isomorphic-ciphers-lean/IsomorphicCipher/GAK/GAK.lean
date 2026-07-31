import IsomorphicCipher.Core
import IsomorphicCipher.GAK.Cosets
import IsomorphicCipher.Isomorphism.Coherent
import Mathlib.Algebra.Group.Subgroup.Basic

set_option autoImplicit false

universe uP uC uG

namespace IsomorphicCipher

/-- Algebraic Group Autokey data.
The internal state is an element of `G`. Processing plaintext symbol `a`
left-multiplies the state by `plain a`. The visible ciphertext is the right
coset of `hidden` containing the updated state. -/
structure GAK
    (P : Type uP)
    (C : Type uC)
    (G : Type uG)
    [Group G] where
  hidden : Subgroup G
  plain : P → G
  label : GAK.RightCoset hidden ≃ C

namespace GAK

variable {P : Type uP} {C : Type uC} {G : Type uG} [Group G]

/-- The deterministic cipher associated with algebraic GAK data. -/
def toCipher
    (K : GAK P C G) :
    Cipher P C G where
  output g a :=
    K.label (rightCoset K.hidden (K.plain a * g))
  step g a :=
    K.plain a * g

/-- The visible right coset selected by a plaintext symbol. -/
def plainCoset
    (K : GAK P C G) :
    P → RightCoset K.hidden :=
  fun a => rightCoset K.hidden (K.plain a)

/-- The ciphertext seen for a plaintext symbol at identity state. -/
def visiblePlain
    (K : GAK P C G) :
    P → C :=
  K.label ∘ K.plainCoset

/-- The plaintext map selects at most one symbol from each right coset. -/
def SelectsDistinctRightCosets
    (H : Subgroup G)
    (plain : P → G) : Prop :=
  ∀ ⦃a b : P⦄,
    SameRightCoset H (plain a) (plain b) →
      a = b

/-- The plaintext map reaches every visible right coset. -/
def UsesEveryRightCoset
    (K : GAK P C G) : Prop :=
  Function.Surjective K.plainCoset

/-- Right multiplication transported to the ciphertext alphabet. -/
def ciphertextRightMulEquiv
    (K : GAK P C G)
    (k : G) :
    Equiv.Perm C :=
  (K.label.symm.trans (rightMulEquiv K.hidden k)).trans K.label

@[simp]
theorem ciphertextRightMulEquiv_apply
    (K : GAK P C G)
    (k x : G) :
    K.ciphertextRightMulEquiv k
        (K.label (rightCoset K.hidden x)) =
      K.label (rightCoset K.hidden (x * k)) := by
  simp [ciphertextRightMulEquiv]

/-- Changing the initial state by a right factor applies one fixed ciphertext
permutation to the entire encryption. -/
lemma encrypt_right_related
    (K : GAK P C G)
    (k : G) :
    ∀ (s : G) (w : List P),
      K.toCipher.encrypt (s * k) w =
        (K.toCipher.encrypt s w).map
          (K.ciphertextRightMulEquiv k) := by
  intro s w
  induction w generalizing s with
  | nil =>
      rfl
  | cons a w ih =>
      simp only [Cipher.encrypt_cons, List.map_cons]
      have hhead :
          K.label (rightCoset K.hidden (K.plain a * (s * k))) =
            K.ciphertextRightMulEquiv k
              (K.label (rightCoset K.hidden (K.plain a * s))) := by
        rw [ciphertextRightMulEquiv_apply]
        exact congrArg K.label <|
          (rightCoset_eq_iff K.hidden _ _).2 <| by
            simp [SameRightCoset, mul_assoc]
      have htail :
          K.toCipher.encrypt (K.plain a * (s * k)) w =
            (K.toCipher.encrypt (K.plain a * s) w).map
              (K.ciphertextRightMulEquiv k) := by
        simpa [mul_assoc] using ih (K.plain a * s)
      exact congrArg₂ (@List.cons C) hhead htail

/-- Every GAK cipher is coherently perfectly isomorphic. -/
theorem coherentlyPerfectlyIsomorphic
    (K : GAK P C G) :
    K.toCipher.CoherentlyPerfectlyIsomorphic := by
  intro s t
  let k := s⁻¹ * t
  refine ⟨K.ciphertextRightMulEquiv k, ?_⟩
  intro w
  simpa [k, mul_assoc] using K.encrypt_right_related k s w

/-- Every GAK cipher is perfectly isomorphic. -/
theorem perfectlyIsomorphic
    (K : GAK P C G) :
    K.toCipher.PerfectlyIsomorphic :=
  Cipher.coherent_implies_perfect K.coherentlyPerfectlyIsomorphic

/-- Distinct-coset selection is injectivity of `plainCoset`. -/
theorem selectsDistinctRightCosets_iff_injective_plainCoset
    (K : GAK P C G) :
    SelectsDistinctRightCosets K.hidden K.plain ↔
      Function.Injective K.plainCoset := by
  constructor
  · intro h a b hab
    apply h
    exact (rightCoset_eq_iff K.hidden _ _).1 hab
  · intro h a b hab
    apply h
    exact (rightCoset_eq_iff K.hidden _ _).2 hab

/-- Plaintext reversibility is exactly injectivity into visible right cosets. -/
theorem toCipher_plaintextReversible_iff
    (K : GAK P C G) :
    K.toCipher.PlaintextReversible ↔
      SelectsDistinctRightCosets K.hidden K.plain := by
  constructor
  · intro h a b hab
    apply h 1
    change
      K.label
          (rightCoset K.hidden (K.plain a * 1)) =
        K.label
          (rightCoset K.hidden (K.plain b * 1))

    exact congrArg K.label <|
      (rightCoset_eq_iff K.hidden _ _).2 <| by
        simpa using hab
  · intro h g a b hab
    apply h
    apply (sameRightCoset_mul_right_iff K.hidden _ _ g).1
    apply (rightCoset_eq_iff K.hidden _ _).1
    apply K.label.injective
    exact hab

/-- Equivalent injectivity formulation using the quotient-valued map. -/
theorem plaintextReversible_iff_injective_plainCoset
    (K : GAK P C G) :
    K.toCipher.PlaintextReversible ↔
      Function.Injective K.plainCoset := by
  rw [K.toCipher_plaintextReversible_iff]
  exact K.selectsDistinctRightCosets_iff_injective_plainCoset

/-- Equivalent injectivity formulation in the actual ciphertext alphabet. -/
theorem plaintextReversible_iff_injective_visiblePlain
    (K : GAK P C G) :
    K.toCipher.PlaintextReversible ↔
      Function.Injective K.visiblePlain := by
  constructor
  · intro hrev a b hab
    apply (K.plaintextReversible_iff_injective_plainCoset).1 hrev
    apply K.label.injective
    exact hab
  · intro hvis
    apply (K.plaintextReversible_iff_injective_plainCoset).2
    intro a b hab
    apply hvis
    exact congrArg K.label hab

/-- A plaintext-indexed partial right transversal. -/
structure RightCosetRepresentativeMap
    (H : Subgroup G)
    (P : Type uP) where
  rep : P → G
  distinct_cosets :
    SelectsDistinctRightCosets H rep

namespace RightCosetRepresentativeMap

variable {H : Subgroup G}

/-- Build a GAK from a partial transversal and a coset labeling. -/
def toGAK
    (R : RightCosetRepresentativeMap (G := G) H P)
    (label : RightCoset H ≃ C) :
    GAK P C G where
  hidden := H
  plain := R.rep
  label := label

/-- Every partial transversal produces a plaintext-reversible GAK. -/
theorem plaintextReversible
    (R : RightCosetRepresentativeMap (G := G) H P)
    (label : RightCoset H ≃ C) :
    (R.toGAK label).toCipher.PlaintextReversible :=
  ((R.toGAK label).toCipher_plaintextReversible_iff).2
    R.distinct_cosets

/-- The canonical coset-valued GAK. -/
def toCanonicalGAK
    (R : RightCosetRepresentativeMap (G := G) H P) :
    GAK P (RightCoset H) G :=
  R.toGAK (Equiv.refl _)

@[simp]
theorem canonical_plaintextReversible
    (R : RightCosetRepresentativeMap (G := G) H P) :
    R.toCanonicalGAK.toCipher.PlaintextReversible :=
  R.plaintextReversible (Equiv.refl _)

end RightCosetRepresentativeMap

/-- A collision between distinct plaintext symbols prevents reversibility. -/
theorem not_plaintextReversible_of_cosetCollision
    (K : GAK P C G)
    {a b : P}
    (hab : a ≠ b)
    (hcollision :
      SameRightCoset K.hidden (K.plain a) (K.plain b)) :
    ¬ K.toCipher.PlaintextReversible := by
  intro hrev
  exact hab ((K.toCipher_plaintextReversible_iff).1 hrev hcollision)

/-- A right-coset collision persists from every current state. -/
theorem cosetCollision_persists
    (K : GAK P C G)
    {a b : P}
    (hcollision :
      SameRightCoset K.hidden (K.plain a) (K.plain b))
    (g : G) :
    SameRightCoset K.hidden
      (K.plain a * g) (K.plain b * g) :=
  (sameRightCoset_mul_right_iff K.hidden _ _ g).2 hcollision

/-- The full GAK state group acts transitively on the visible right-coset
space. -/
theorem cosetAction_transitive
    (K : GAK P C G)
    (q₁ q₂ : RightCoset K.hidden) :
    ∃ g : G,
      rightMulEquiv K.hidden g q₁ =
        q₂ :=
  rightCoset_action_transitive
    K.hidden q₁ q₂

end GAK
end IsomorphicCipher
