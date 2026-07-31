import IsomorphicCipher.Beyond.TransformationXGAK

import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false

universe uP uC uX uA uB

namespace IsomorphicCipher

/-!
# Collision templates for transformation XGAK

Perfect isomorphism of a transformation XGAK can be described without
explicitly finding a ciphertext permutation for every plaintext word.

A ciphertext permutation preserves and reflects equality. Consequently, the
only information relevant to perfect isomorphism on one read trace is the
equality pattern of the ciphertext symbols appearing on that trace.
-/

/-! ## Equality patterns of finite lists -/

/-- Two lists have the same equality pattern when they have the same length
and two positions are equal in the first list exactly when the corresponding
positions are equal in the second. -/
def SameEqualityPattern
    {A : Type uA}
    {B : Type uB}
    (xs : List A)
    (ys : List B) : Prop :=
  ∃ hlen : xs.length = ys.length,
    ∀ i j : Fin xs.length,
      (xs.get i = xs.get j ↔
        ys.get (Fin.cast hlen i) =
          ys.get (Fin.cast hlen j))

/-- Mapping a list by an equivalence preserves its equality pattern. -/
theorem sameEqualityPattern_map_equiv
    {A : Type uA}
    {B : Type uB}
    (xs : List A)
    (e : A ≃ B) :
    SameEqualityPattern xs (xs.map e) := by
  refine ⟨by simp, ?_⟩
  intro i j
  simp

/-- Equality of mapped lists gives equality of the functions at every element
occurring in the original list. -/
private theorem eq_on_mem_of_map_eq_map
    {A : Type uA}
    {B : Type uB}
    (f g : A → B) :
    ∀ xs : List A,
      xs.map f = xs.map g →
      ∀ x, x ∈ xs → f x = g x
  | [], _, x, hx => by
      simp at hx
  | y :: ys, hmap, x, hx => by
      have hhead : f y = g y :=
        (List.cons.inj hmap).1
      have htail : ys.map f = ys.map g :=
        (List.cons.inj hmap).2
      rcases List.mem_cons.mp hx with hxy | hx
      · subst x
        exact hhead
      · exact eq_on_mem_of_map_eq_map f g ys htail x hx

/-- If two functions have the same equality relation on the elements of a
list, their mapped lists have the same equality pattern. -/
private theorem sameEqualityPattern_map_of_pairwise
    {A : Type uA}
    {B : Type uB}
    {C : Type uC}
    (xs : List A)
    (f : A → B)
    (g : A → C)
    (h :
      ∀ x, x ∈ xs →
        ∀ y, y ∈ xs →
          (f x = f y ↔ g x = g y)) :
    SameEqualityPattern (xs.map f) (xs.map g) := by
  refine ⟨by simp, ?_⟩
  intro i j
  let i' : Fin xs.length :=
    ⟨i.1, by simpa using i.2⟩
  let j' : Fin xs.length :=
    ⟨j.1, by simpa using j.2⟩
  have hij :=
    h
      (xs.get i')
      (List.get_mem xs i')
      (xs.get j')
      (List.get_mem xs j')
  simpa [i', j'] using hij

/-- Two ciphertext lists differ by a ciphertext permutation exactly when they
have the same equality pattern.

No finiteness assumption on the ciphertext alphabet is needed. The trace has
only finitely many equality classes, and the induced finite partial bijection
extends to a permutation of the whole alphabet. -/
theorem transformationSubstitutionEquivalent_iff_sameEqualityPattern
    {C : Type uC}
    (xs ys : List C) :
    TransformationSubstitutionEquivalent xs ys ↔
      SameEqualityPattern xs ys := by
  classical
  constructor
  · rintro ⟨σ, rfl⟩
    exact sameEqualityPattern_map_equiv xs σ
  · intro hpattern
    rcases hpattern with ⟨hlen, hpattern⟩

    let R : Setoid (Fin xs.length) :=
      { r := fun i j => xs.get i = xs.get j
        iseqv := by
          constructor
          · intro i
            rfl
          · intro i j hij
            exact hij.symm
          · intro i j k hij hjk
            exact hij.trans hjk }

    let f : Quotient R → C :=
      Quotient.lift
        (fun i => xs.get i)
        (by
          intro i j hij
          exact hij)

    let g : Quotient R → C :=
      Quotient.lift
        (fun i => ys.get (Fin.cast hlen i))
        (by
          intro i j hij
          exact (hpattern i j).1 hij)

    have hf : Function.Injective f := by
      intro q r hqr
      revert hqr
      refine Quotient.inductionOn₂ q r ?_
      intro i j hij
      apply Quotient.sound
      change xs.get i = xs.get j
      change xs.get i = xs.get j at hij
      exact hij

    have hg : Function.Injective g := by
      intro q r hqr
      revert hqr
      refine Quotient.inductionOn₂ q r ?_
      intro i j hij
      apply Quotient.sound
      change xs.get i = xs.get j
      change
        ys.get (Fin.cast hlen i) =
          ys.get (Fin.cast hlen j)
        at hij
      exact (hpattern i j).2 hij

    letI : Finite (Quotient R) := inferInstance

    rcases
        Equiv.Perm.exists_extending_pair f g hf hg
      with ⟨σ, hσ⟩

    refine ⟨σ, ?_⟩

    have hys :
        ys =
          List.ofFn
            (fun i : Fin xs.length =>
              ys.get (Fin.cast hlen i)) := by
      calc
        ys = List.ofFn ys.get :=
          (List.ofFn_get ys).symm

        _ =
            List.ofFn
              (fun i : Fin xs.length =>
                ys.get (Fin.cast hlen i)) := by
          simpa using
            (List.ofFn_congr hlen.symm ys.get)

    calc
      ys =
          List.ofFn
            (fun i : Fin xs.length =>
              ys.get (Fin.cast hlen i)) :=
        hys

      _ =
          List.ofFn
            (fun i : Fin xs.length =>
              σ (xs.get i)) := by
        apply congrArg List.ofFn
        funext i
        have hi := hσ (Quotient.mk R i)
        change
          σ (xs.get i) =
            ys.get (Fin.cast hlen i)
          at hi
        exact hi.symm

      _ = (List.ofFn xs.get).map σ :=
        List.ofFn_comp' xs.get σ

      _ = xs.map σ := by
        rw [List.ofFn_get]

/-- Pointwise agreement on every member of a list implies equality of the
mapped lists. -/
private theorem map_eq_map_of_forall_mem
    {A : Type uA}
    {B : Type uB}
    (f g : A → B) :
    ∀ xs : List A,
      (∀ x, x ∈ xs → f x = g x) →
      xs.map f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map_cons]
      congr 1
      · exact h x List.mem_cons_self
      · exact
          map_eq_map_of_forall_mem f g xs
            (by
              intro y hy
              exact h y (List.mem_cons_of_mem x hy))

namespace TransformationXGAK

variable
  {P : Type uP}
  {C : Type uC}
  {X : Type uX}

/-! ## Observable and co-observable positions -/

/-- A position is observable when it occurs in at least one read trace. -/
def Observable
    (K : TransformationXGAK P C X)
    (x : X) : Prop :=
  ∃ w : List P, x ∈ K.readTrace w

/-- Two positions are co-observable when they occur together in at least one
read trace. -/
def Coobservable
    (K : TransformationXGAK P C X)
    (x y : X) : Prop :=
  ∃ w : List P,
    x ∈ K.readTrace w ∧ y ∈ K.readTrace w

/-- Position transformations preserve co-observability. -/
theorem coobservable_transform
    (K : TransformationXGAK P C X)
    {x y : X}
    (h : K.Coobservable x y)
    (a : P) :
    K.Coobservable
      (K.transform a x)
      (K.transform a y) := by
  rcases h with ⟨w, hx, hy⟩
  refine ⟨a :: w, ?_, ?_⟩
  · simp only [readTrace_cons, List.mem_cons]
    exact Or.inr (List.mem_map_of_mem hx)
  · simp only [readTrace_cons, List.mem_cons]
    exact Or.inr (List.mem_map_of_mem hy)

/-! ## Observable collision patterns -/

/-- Two allowed labelings have the same collision pattern wherever two
positions can occur in one read trace. -/
def SameObservableCollisions
    (K : TransformationXGAK P C X)
    (D E : K.State) : Prop :=
  ∀ x y : X,
    K.Coobservable x y →
      (D.1 x = D.1 y ↔ E.1 x = E.1 y)

/-- Every pair of allowed labelings has the same observable collision
pattern. -/
def ObservableCollisionUniform
    (K : TransformationXGAK P C X) : Prop :=
  ∀ D E : K.State,
    K.SameObservableCollisions D E

/-- Perfect isomorphism forces all allowed states to have the same collision
pattern on co-observable positions. -/
theorem observableCollisionUniform_of_perfectlyIsomorphic
    (K : TransformationXGAK P C X)
    (hperfect : K.toCipher.PerfectlyIsomorphic) :
    K.ObservableCollisionUniform := by
  have htrace : K.TracewisePerfectlyIsomorphic :=
    (K.tracewisePerfectlyIsomorphic_iff).2 hperfect
  intro D E x y hxy
  rcases hxy with ⟨w, hx, hy⟩
  rcases htrace D E w with ⟨σ, hσ⟩

  have hmap :
      (K.readTrace w).map E.1 =
        (K.readTrace w).map (fun z => σ (D.1 z)) := by
    simpa [List.map_map, Function.comp_def] using hσ

  have hxrel : E.1 x = σ (D.1 x) :=
    eq_on_mem_of_map_eq_map
      E.1 (fun z => σ (D.1 z))
      (K.readTrace w) hmap x hx

  have hyrel : E.1 y = σ (D.1 y) :=
    eq_on_mem_of_map_eq_map
      E.1 (fun z => σ (D.1 z))
      (K.readTrace w) hmap y hy

  constructor
  · intro hD
    calc
      E.1 x = σ (D.1 x) := hxrel
      _ = σ (D.1 y) := congrArg σ hD
      _ = E.1 y := hyrel.symm
  · intro hE
    apply σ.injective
    calc
      σ (D.1 x) = E.1 x := hxrel.symm
      _ = E.1 y := hE
      _ = σ (D.1 y) := hyrel

/-- Uniform observable collision patterns imply the exact tracewise
perfect-isomorphism condition. -/
theorem tracewisePerfectlyIsomorphic_of_observableCollisionUniform
    (K : TransformationXGAK P C X)
    (huniform : K.ObservableCollisionUniform) :
    K.TracewisePerfectlyIsomorphic := by
  intro D E w
  apply
    (transformationSubstitutionEquivalent_iff_sameEqualityPattern
      ((K.readTrace w).map D.1)
      ((K.readTrace w).map E.1)).2
  apply
    sameEqualityPattern_map_of_pairwise
      (K.readTrace w) D.1 E.1
  intro x hx y hy
  exact huniform D E x y ⟨w, hx, hy⟩

/-- Exact constructive characterization of perfect isomorphism. -/
theorem observableCollisionUniform_iff_perfectlyIsomorphic
    (K : TransformationXGAK P C X) :
    K.ObservableCollisionUniform ↔
      K.toCipher.PerfectlyIsomorphic := by
  constructor
  · intro huniform
    exact
      (K.tracewisePerfectlyIsomorphic_iff).1
        (K.tracewisePerfectlyIsomorphic_of_observableCollisionUniform
          huniform)
  · exact K.observableCollisionUniform_of_perfectlyIsomorphic

/-! ## Collision templates -/

/-- A labeling is compatible with a template when it has exactly the same
collision relation on every co-observable pair. -/
def CompatibleWithTemplate
    (K : TransformationXGAK P C X)
    (template D : X → C) : Prop :=
  ∀ x y : X,
    K.Coobservable x y →
      (D x = D y ↔ template x = template y)

/-- A labeling is compatible with itself. -/
theorem compatibleWithTemplate_self
    (K : TransformationXGAK P C X)
    (template : X → C) :
    K.CompatibleWithTemplate template template := by
  intro x y hxy
  rfl

/-- The template collision pattern is invariant under the position dynamics. -/
def CollisionPatternInvariant
    (K : TransformationXGAK P C X)
    (template : X → C) : Prop :=
  ∀ (a : P) (x y : X),
    K.Coobservable x y →
      (template (K.transform a x) =
          template (K.transform a y) ↔
        template x = template y)

/-- Compatibility with an invariant template is preserved by one update. -/
theorem CompatibleWithTemplate.update
    (K : TransformationXGAK P C X)
    {template D : X → C}
    (hD : K.CompatibleWithTemplate template D)
    (hinvariant : K.CollisionPatternInvariant template)
    (a : P) :
    K.CompatibleWithTemplate template (K.update D a) := by
  intro x y hxy
  have htrans :
      K.Coobservable
        (K.transform a x)
        (K.transform a y) :=
    K.coobservable_transform hxy a
  calc
    K.update D a x = K.update D a y ↔
        D (K.transform a x) = D (K.transform a y) := Iff.rfl
    _ ↔ template (K.transform a x) =
          template (K.transform a y) :=
      hD (K.transform a x) (K.transform a y) htrans
    _ ↔ template x = template y :=
      hinvariant a x y hxy

/-- A uniform collision family is compatible with the labeling of any chosen
allowed state. -/
theorem compatibleWithTemplate_of_observableCollisionUniform
    (K : TransformationXGAK P C X)
    (huniform : K.ObservableCollisionUniform)
    (templateState D : K.State) :
    K.CompatibleWithTemplate templateState.1 D.1 := by
  intro x y hxy
  exact huniform D templateState x y hxy

/-- In a uniform collision family, the labeling of any allowed state has a
collision pattern invariant under every position transformation. -/
theorem collisionPatternInvariant_of_observableCollisionUniform
    (K : TransformationXGAK P C X)
    (huniform : K.ObservableCollisionUniform)
    (templateState : K.State) :
    K.CollisionPatternInvariant templateState.1 := by
  intro a x y hxy
  have hcollision :=
    huniform
      (K.toCipher.step templateState a)
      templateState x y hxy
  change
    (templateState.1 (K.transform a x) =
        templateState.1 (K.transform a y) ↔
      templateState.1 x = templateState.1 y)
    at hcollision
  exact hcollision

/-- Every perfectly isomorphic transformation XGAK admits a single collision
template. -/
theorem exists_collisionTemplate_of_perfectlyIsomorphic
    (K : TransformationXGAK P C X)
    (hperfect : K.toCipher.PerfectlyIsomorphic) :
    ∃ template : X → C,
      K.CollisionPatternInvariant template ∧
        ∀ D : K.State,
          K.CompatibleWithTemplate template D.1 := by
  classical
  let templateState : K.State :=
    Classical.choice (inferInstance : Nonempty K.State)
  have huniform : K.ObservableCollisionUniform :=
    (K.observableCollisionUniform_iff_perfectlyIsomorphic).2 hperfect
  refine
    ⟨templateState.1,
      K.collisionPatternInvariant_of_observableCollisionUniform
        huniform templateState,
      ?_⟩
  intro D
  exact
    K.compatibleWithTemplate_of_observableCollisionUniform
      huniform templateState D

/-! ## The maximal family generated by a template -/

/-- The maximal family of labelings compatible with an invariant collision
template. -/
def maximalCompatible
    (K : TransformationXGAK P C X)
    (template : X → C)
    (hinvariant : K.CollisionPatternInvariant template) :
    TransformationXGAK P C X where
  read := K.read
  transform := K.transform
  allowed := {D | K.CompatibleWithTemplate template D}
  allowed_nonempty := by
    exact ⟨template, K.compatibleWithTemplate_self template⟩
  step_closed := by
    intro D hD a
    exact hD.update K hinvariant a

/-- The maximal compatible construction preserves every read trace. -/
@[simp]
theorem maximalCompatible_readTrace
    (K : TransformationXGAK P C X)
    (template : X → C)
    (hinvariant : K.CollisionPatternInvariant template) :
    ∀ w : List P,
      (K.maximalCompatible template hinvariant).readTrace w =
        K.readTrace w := by
  intro w
  induction w with
  | nil =>
      rfl

  | cons a w ih =>
      simp only [readTrace_cons]
      change
        K.read a ::
            ((K.maximalCompatible template hinvariant).readTrace w).map
              (K.transform a) =
          K.read a ::
            (K.readTrace w).map
              (K.transform a)
      rw [ih]

/-- The template itself as a state of the maximal compatible family. -/
def maximalCompatibleTemplateState
    (K : TransformationXGAK P C X)
    (template : X → C)
    (hinvariant : K.CollisionPatternInvariant template) :
    (K.maximalCompatible template hinvariant).State :=
  ⟨template, K.compatibleWithTemplate_self template⟩

/-- All states in the maximal template family have the same observable
collision pattern. -/
theorem maximalCompatible_observableCollisionUniform
    (K : TransformationXGAK P C X)
    (template : X → C)
    (hinvariant : K.CollisionPatternInvariant template) :
    ObservableCollisionUniform
      (K.maximalCompatible template hinvariant) := by
  intro D E x y hxy

  have hxyK : K.Coobservable x y := by
    rcases hxy with ⟨w, hx, hy⟩
    refine ⟨w, ?_, ?_⟩

    · simpa only [maximalCompatible_readTrace] using hx

    · simpa only [maximalCompatible_readTrace] using hy

  have hD :
      K.CompatibleWithTemplate template D.1 :=
    D.2

  have hE :
      K.CompatibleWithTemplate template E.1 :=
    E.2

  exact
    (hD x y hxyK).trans
      (hE x y hxyK).symm

/-- The maximal family generated by an invariant collision template is
perfectly isomorphic. -/
theorem maximalCompatible_perfectlyIsomorphic
    (K : TransformationXGAK P C X)
    (template : X → C)
    (hinvariant : K.CollisionPatternInvariant template) :
    (K.maximalCompatible template hinvariant).toCipher.PerfectlyIsomorphic := by
  exact
    (observableCollisionUniform_iff_perfectlyIsomorphic
      (K.maximalCompatible template hinvariant)).1
      (maximalCompatible_observableCollisionUniform
        K template hinvariant)

/-! ## A bundled collision-template mechanism -/

/-- A transformation XGAK equipped with an explanatory collision template. -/
structure CollisionTemplateTransformationXGAK
    (P : Type uP)
    (C : Type uC)
    (X : Type uX) where
  setting : TransformationXGAK P C X
  template : X → C
  collision_invariant :
    setting.CollisionPatternInvariant template
  allowed_compatible :
    ∀ D : setting.State,
      setting.CompatibleWithTemplate template D.1

namespace CollisionTemplateTransformationXGAK

variable
  {P : Type uP}
  {C : Type uC}
  {X : Type uX}

/-- The underlying cipher. -/
def toCipher
    (K : CollisionTemplateTransformationXGAK P C X) :
    Cipher P C K.setting.State :=
  K.setting.toCipher

/-- The bundled template conditions imply observable collision uniformity. -/
theorem observableCollisionUniform
    (K : CollisionTemplateTransformationXGAK P C X) :
    K.setting.ObservableCollisionUniform := by
  intro D E x y hxy
  exact
    (K.allowed_compatible D x y hxy).trans
      (K.allowed_compatible E x y hxy).symm

/-- Every collision-template transformation XGAK is perfectly isomorphic. -/
theorem perfectlyIsomorphic
    (K : CollisionTemplateTransformationXGAK P C X) :
    K.toCipher.PerfectlyIsomorphic := by
  change K.setting.toCipher.PerfectlyIsomorphic
  exact
    (K.setting.observableCollisionUniform_iff_perfectlyIsomorphic).1
      K.observableCollisionUniform

/-- Convert the constructive presentation to the tracewise perfect bundle. -/
def toPerfectTransformationXGAK
    (K : CollisionTemplateTransformationXGAK P C X) :
    PerfectTransformationXGAK P C X where
  setting := K.setting
  tracewise_perfect :=
    (K.setting.tracewisePerfectlyIsomorphic_iff).2
      K.perfectlyIsomorphic

/-- Every perfectly isomorphic transformation XGAK can be equipped
noncomputably with a collision-template presentation. -/
noncomputable def ofPerfect
    (K : TransformationXGAK P C X)
    (hperfect : K.toCipher.PerfectlyIsomorphic) :
    CollisionTemplateTransformationXGAK P C X := by
  classical
  let templateState : K.State :=
    Classical.choice (inferInstance : Nonempty K.State)
  have huniform : K.ObservableCollisionUniform :=
    (K.observableCollisionUniform_iff_perfectlyIsomorphic).2 hperfect
  exact
    { setting := K
      template := templateState.1
      collision_invariant :=
        K.collisionPatternInvariant_of_observableCollisionUniform
          huniform templateState
      allowed_compatible := by
        intro D
        exact
          K.compatibleWithTemplate_of_observableCollisionUniform
            huniform templateState D }

/-! ## Plaintext reversibility from the template -/

/-- Every pair of positions read directly by plaintext symbols is
co-observable. -/
def ReadPositionsCoobservable
    (K : CollisionTemplateTransformationXGAK P C X) : Prop :=
  ∀ a b : P,
    K.setting.Coobservable
      (K.setting.read a)
      (K.setting.read b)

/-- If direct read positions are co-observable, injectivity of the template
readout implies plaintext reversibility. -/
theorem plaintextReversible_of_templateRead_injective
    (K : CollisionTemplateTransformationXGAK P C X)
    (hcoobservable : K.ReadPositionsCoobservable)
    (htemplate :
      Function.Injective
        (fun a => K.template (K.setting.read a))) :
    K.toCipher.PlaintextReversible := by
  change K.setting.toCipher.PlaintextReversible
  rw [K.setting.plaintextReversible_iff_pairwise]
  intro D a b hab hcollision
  have hcompat :=
    K.allowed_compatible D
      (K.setting.read a)
      (K.setting.read b)
      (hcoobservable a b)
  have htemplateCollision :
      K.template (K.setting.read a) =
        K.template (K.setting.read b) :=
    hcompat.1 hcollision
  exact hab (htemplate htemplateCollision)

end CollisionTemplateTransformationXGAK

/-! ## Exact plaintext reversibility for the maximal template family -/

/-- If direct read positions are co-observable, the maximal compatible family
is plaintext reversible exactly when the template readout is injective. -/
theorem maximalCompatible_plaintextReversible_iff
    (K : TransformationXGAK P C X)
    (template : X → C)
    (hinvariant : K.CollisionPatternInvariant template)
    (hcoobservable :
      ∀ a b : P,
        K.Coobservable (K.read a) (K.read b)) :
    (K.maximalCompatible template hinvariant).toCipher.PlaintextReversible ↔
      Function.Injective (fun a => template (K.read a)) := by
  constructor
  · intro hrev a b hab
    apply
      hrev
        (K.maximalCompatibleTemplateState
          template hinvariant)
    change template (K.read a) = template (K.read b)
    exact hab
  · intro htemplate
    rw [
      plaintextReversible_iff_pairwise
        (K.maximalCompatible template hinvariant)
    ]
    intro D a b hab hcollision
    have hD : K.CompatibleWithTemplate template D.1 := D.2
    have htemplateCollision :
        template (K.read a) = template (K.read b) :=
      (hD (K.read a) (K.read b) (hcoobservable a b)).1
        hcollision
    exact hab (htemplate htemplateCollision)

/-! ## Coherent gluing of local renamings -/

/-- One permutation relates two labelings at every observable position. -/
def ObservableRelated
    (K : TransformationXGAK P C X)
    (σ : Equiv.Perm C)
    (D E : X → C) : Prop :=
  ∀ x : X,
    K.Observable x → σ (D x) = E x

/-- Every pair of allowed states admits one global observable renaming. -/
def ObservableRenamingUniform
    (K : TransformationXGAK P C X) : Prop :=
  ∀ D E : K.State,
    ∃ σ : Equiv.Perm C,
      K.ObservableRelated σ D.1 E.1

/-- Exact gluing criterion for coherent perfect isomorphism. -/
theorem observableRenamingUniform_iff_coherentlyPerfectlyIsomorphic
    (K : TransformationXGAK P C X) :
    K.ObservableRenamingUniform ↔
      K.toCipher.CoherentlyPerfectlyIsomorphic := by
  constructor
  · intro h D E
    rcases h D E with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    intro w
    rw [
      K.encrypt_eq_readTrace E w,
      K.encrypt_eq_readTrace D w,
      List.map_map
    ]
    apply
      map_eq_map_of_forall_mem
        E.1 (fun x => σ (D.1 x))
        (K.readTrace w)
    intro x hx
    exact (hσ x ⟨w, hx⟩).symm
  · intro h D E
    rcases h D E with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    intro x hx
    rcases hx with ⟨w, hxw⟩
    have hw := hσ w
    rw [
      K.encrypt_eq_readTrace E w,
      K.encrypt_eq_readTrace D w,
      List.map_map
    ] at hw
    have hpoint : E.1 x = σ (D.1 x) :=
      eq_on_mem_of_map_eq_map
        E.1 (fun z => σ (D.1 z))
        (K.readTrace w) hw x hxw
    exact hpoint.symm

end TransformationXGAK

/-! ## Classification of the existing perfect bundle -/

namespace PerfectTransformationXGAK

variable
  {P : Type uP}
  {C : Type uC}
  {X : Type uX}

/-- The underlying setting of every perfect bundle has a uniform observable
collision pattern. -/
theorem observableCollisionUniform
    (K : PerfectTransformationXGAK P C X) :
    K.setting.ObservableCollisionUniform := by
  exact
    (K.setting.observableCollisionUniform_iff_perfectlyIsomorphic).2
      K.perfectlyIsomorphic

/-- Convert a tracewise perfect bundle into the constructive template bundle. -/
noncomputable def toCollisionTemplateTransformationXGAK
    (K : PerfectTransformationXGAK P C X) :
    TransformationXGAK.CollisionTemplateTransformationXGAK P C X :=
  TransformationXGAK.CollisionTemplateTransformationXGAK.ofPerfect
    K.setting K.perfectlyIsomorphic

end PerfectTransformationXGAK

end IsomorphicCipher
