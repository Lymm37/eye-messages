import IsomorphicCipher.Core
import IsomorphicCipher.XGAK.XGAK
import IsomorphicCipher.GAK.GAK
import IsomorphicCipher.GCTAK.GCTAK
import IsomorphicCipher.CTAK.CTAK

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Action.Pretransitive

set_option autoImplicit false

universe uV uA uL uP uC uS uX uG

namespace IsomorphicCipher

/-!
# Chaining graphs

A chaining graph is the complete edge-labelled deterministic transition graph
of a cipher system. Vertices are internal states or observable positions,
edge colours are plaintext symbols (or recovered combined transitions), and
edge labels are the corresponding visible outputs.

The practical graph reconstructed from repeated ciphertext is generally only a
partial observation of this complete graph. `ChainingObservation` records
which edges have been recovered without changing their targets or labels.
-/

/-- A deterministic directed graph with an edge colour and an output label. -/
structure ChainingGraph
    (V : Type uV)
    (A : Type uA)
    (L : Type uL) where
  target : V → A → V
  label : V → A → L

namespace ChainingGraph

variable
  {V : Type uV}
  {A : Type uA}
  {L : Type uL}

/-- Follow a sequence of edge colours. -/
def run
    (Γ : ChainingGraph V A L) :
    V → List A → V
  | v, [] => v
  | v, a :: w => Γ.run (Γ.target v a) w

/-- Read the edge labels along a path. -/
def trace
    (Γ : ChainingGraph V A L) :
    V → List A → List L
  | _, [] => []
  | v, a :: w =>
      Γ.label v a ::
        Γ.trace (Γ.target v a) w

@[simp] theorem run_nil
    (Γ : ChainingGraph V A L) (v : V) :
    Γ.run v [] = v := rfl

@[simp] theorem run_cons
    (Γ : ChainingGraph V A L)
    (v : V) (a : A) (w : List A) :
    Γ.run v (a :: w) =
      Γ.run (Γ.target v a) w := rfl

@[simp] theorem trace_nil
    (Γ : ChainingGraph V A L) (v : V) :
    Γ.trace v [] = [] := rfl

@[simp] theorem trace_cons
    (Γ : ChainingGraph V A L)
    (v : V) (a : A) (w : List A) :
    Γ.trace v (a :: w) =
      Γ.label v a ::
        Γ.trace (Γ.target v a) w := rfl

theorem run_append
    (Γ : ChainingGraph V A L)
    (v : V) (u w : List A) :
    Γ.run v (u ++ w) =
      Γ.run (Γ.run v u) w := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih =>
      exact ih (Γ.target v a)

theorem trace_append
    (Γ : ChainingGraph V A L)
    (v : V) (u w : List A) :
    Γ.trace v (u ++ w) =
      Γ.trace v u ++
        Γ.trace (Γ.run v u) w := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih =>
      simp only [
        List.cons_append,
        trace_cons,
        run_cons
      ]
      rw [ih]

/-- An incomplete reconstruction of a complete chaining graph. -/
structure Observation
    (Γ : ChainingGraph V A L) where
  known : Set (V × A)

/-- An edge is missing from a partial chaining-graph observation. -/
def Observation.Missing
    {Γ : ChainingGraph V A L}
    (O : Observation Γ)
    (v : V) (a : A) : Prop :=
  (v, a) ∉ O.known

/-- Every edge of the complete graph has been recovered. -/
def Observation.Complete
    {Γ : ChainingGraph V A L}
    (O : Observation Γ) : Prop :=
  ∀ v a, (v, a) ∈ O.known

end ChainingGraph

namespace Cipher

variable
  {P : Type uP}
  {C : Type uC}
  {S : Type uS}

/-- The complete chaining graph of an arbitrary deterministic cipher. -/
def toChainingGraph
    (M : Cipher P C S) :
    ChainingGraph S P C where
  target := M.step
  label := M.output

@[simp] theorem toChainingGraph_target
    (M : Cipher P C S) (s : S) (a : P) :
    M.toChainingGraph.target s a = M.step s a := rfl

@[simp] theorem toChainingGraph_label
    (M : Cipher P C S) (s : S) (a : P) :
    M.toChainingGraph.label s a = M.output s a := rfl

/-- Following graph edges is exactly `Cipher.runState`. -/
theorem toChainingGraph_run
    (M : Cipher P C S)
    (s : S) :
    ∀ w : List P,
      M.toChainingGraph.run s w =
        M.runState s w := by
  intro w
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      exact ih (M.step s a)

/-- Reading graph labels is exactly cipher encryption. -/
theorem toChainingGraph_trace
    (M : Cipher P C S)
    (s : S) :
    ∀ w : List P,
      M.toChainingGraph.trace s w =
        M.encrypt s w := by
  intro w
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      simp only [
        ChainingGraph.trace_cons,
        toChainingGraph_label,
        toChainingGraph_target,
        Cipher.encrypt_cons
      ]
      rw [ih]

end Cipher

/-! ## Cayley chaining graphs for GCTAK and CTAK -/

namespace GCTAK

variable
  {P : Type uP}
  {C : Type uC}
  {G : Type uG}
  [Group G]

/-- The left Cayley graph selected by the plaintext map. -/
def cayleyChainingGraph
    (K : GCTAK P C G) :
    ChainingGraph G P C where
  target s a := K.plain a * s
  label s a := K.encode (K.plain a * s)

/-- The direct GCTAK graph is definitionally its Cayley graph. -/
theorem toChainingGraph_eq_cayley
    (K : GCTAK P C G) :
    K.toCipher.toChainingGraph =
      K.cayleyChainingGraph := rfl

/-- The cumulative group element represented by a plaintext word. -/
def wordElement
    (K : GCTAK P C G) :
    List P → G
  | [] => 1
  | a :: w => K.wordElement w * K.plain a

@[simp] theorem wordElement_nil
    (K : GCTAK P C G) :
    K.wordElement [] = 1 := rfl

@[simp] theorem wordElement_cons
    (K : GCTAK P C G)
    (a : P) (w : List P) :
    K.wordElement (a :: w) =
      K.wordElement w * K.plain a := rfl

/-- A combined plaintext sequence acts by one group element. -/
theorem run_eq_wordElement_mul
    (K : GCTAK P C G)
    (s : G) :
    ∀ w : List P,
      K.toCipher.runState s w =
        K.wordElement w * s := by
  intro w
  induction w generalizing s with
  | nil =>
      simp [wordElement]
  | cons a w ih =>
      change
        K.toCipher.runState
            (K.plain a * s) w =
          (K.wordElement w * K.plain a) * s

      calc
        K.toCipher.runState
            (K.plain a * s) w =
          K.wordElement w *
            (K.plain a * s) :=
          ih (K.plain a * s)

        _ =
          (K.wordElement w * K.plain a) * s := by
            rw [mul_assoc]

/-- The subgroup generated by available plaintext state changes. -/
def generatedPlainSubgroup
    (K : GCTAK P C G) :
    Subgroup G :=
  Subgroup.closure (Set.range K.plain)

/-- Every combined plaintext change lies in the generated subgroup. -/
theorem wordElement_mem_generatedPlainSubgroup
    (K : GCTAK P C G) :
    ∀ w : List P,
      K.wordElement w ∈
        K.generatedPlainSubgroup := by
  intro w
  induction w with
  | nil =>
      exact Subgroup.one_mem _
  | cons a w ih =>
      apply Subgroup.mul_mem _ ih
      apply Subgroup.subset_closure
      exact ⟨a, rfl⟩

end GCTAK

namespace CTAK

variable
  {P : Type uP}
  {C : Type uC}
  {G : Type uG}
  [Group G]
  [IsCyclic G]

/-- CTAK has the Cayley graph of its underlying cyclic GCTAK. -/
theorem toChainingGraph_eq_cayley
    (K : CTAK P C G) :
    K.toCipher.toChainingGraph =
      K.toGCTAK.cayleyChainingGraph := rfl

end CTAK

/-! ## Schreier chaining graphs for GAK -/

namespace GAK

variable
  {P : Type uP}
  {C : Type uC}
  {G : Type uG}
  [Group G]

/-- The chaining graph on visible right cosets. -/
def schreierChainingGraph
    (K : GAK P C G) :
    ChainingGraph
      (RightCoset K.hidden) P C where
  target q a :=
    rightMulEquiv K.hidden (K.plain a) q
  label q a :=
    K.label
      (rightMulEquiv K.hidden (K.plain a) q)

@[simp] theorem schreierChainingGraph_target_rightCoset
    (K : GAK P C G)
    (x : G) (a : P) :
    K.schreierChainingGraph.target
        (rightCoset K.hidden x) a =
      rightCoset K.hidden
        (x * K.plain a) := rfl

@[simp] theorem schreierChainingGraph_label_rightCoset
    (K : GAK P C G)
    (x : G) (a : P) :
    K.schreierChainingGraph.label
        (rightCoset K.hidden x) a =
      K.label
        (rightCoset K.hidden
          (x * K.plain a)) := rfl

/-- The complete Schreier graph has one colour per group element. -/
def completeSchreierChainingGraph
    (H : Subgroup G) :
    ChainingGraph
      (RightCoset H) G (RightCoset H) where
  target q g := rightMulEquiv H g q
  label q g := rightMulEquiv H g q

/-- The complete right-coset Schreier graph is transitive. -/
theorem completeSchreierChainingGraph_transitive
    (H : Subgroup G)
    (q r : RightCoset H) :
    ∃ g : G,
      (completeSchreierChainingGraph H).target q g = r :=
  rightCoset_action_transitive H q r

/-- For the trivial hidden subgroup, the Schreier target is the right Cayley
target under the canonical coset/group equivalence. -/
theorem trivialSchreier_target_equiv
    (x g : G) :
    GCTAK.trivialRightCosetEquiv
        (G := G)
        ((completeSchreierChainingGraph
          (⊥ : Subgroup G)).target
            (rightCoset (⊥ : Subgroup G) x) g) =
      x * g := rfl

end GAK

/-! ## Components of the XGAK position chaining graph -/

namespace XGAK

variable
  {P : Type uP}
  {C : Type uC}
  {X : Type uX}

/-- The subgroup generated by all plaintext position permutations. -/
def chainingGroup
    (K : XGAK P C X) :
    Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range K.perm)

/-- Two positions lie in the same generated-action component. -/
def SameChainingComponent
    (K : XGAK P C X)
    (x y : X) : Prop :=
  ∃ g : K.chainingGroup,
    g.1 x = y

@[refl] theorem sameChainingComponent_refl
    (K : XGAK P C X)
    (x : X) :
    K.SameChainingComponent x x := by
  refine ⟨⟨1, Subgroup.one_mem _⟩, ?_⟩
  rfl

@[symm] theorem sameChainingComponent_symm
    (K : XGAK P C X)
    {x y : X}
    (hxy : K.SameChainingComponent x y) :
    K.SameChainingComponent y x := by
  rcases hxy with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  apply g.1.injective
  simpa using hg.symm

@[trans] theorem sameChainingComponent_trans
    (K : XGAK P C X)
    {x y z : X}
    (hxy : K.SameChainingComponent x y)
    (hyz : K.SameChainingComponent y z) :
    K.SameChainingComponent x z := by
  rcases hxy with ⟨g, hg⟩
  rcases hyz with ⟨h, hh⟩
  refine ⟨h * g, ?_⟩
  change h.1 (g.1 x) = z
  rw [hg, hh]

/-- The generated XGAK position action is transitive. -/
def ChainingConnected
    (K : XGAK P C X) : Prop :=
  ∀ x y : X,
    K.SameChainingComponent x y

/-- Nontransitivity is witnessed by positions in distinct components. -/
def ChainingDisconnected
    (K : XGAK P C X) : Prop :=
  ∃ x y : X,
    ¬ K.SameChainingComponent x y

theorem chainingDisconnected_iff_not_connected
    (K : XGAK P C X) :
    K.ChainingDisconnected ↔
      ¬ K.ChainingConnected := by
  classical
  constructor
  · rintro ⟨x, y, hxy⟩ hconnected
    exact hxy (hconnected x y)
  · intro hnot
    by_contra hdisconnected

    apply hnot
    intro x y
    by_contra hxy

    exact
      hdisconnected
        ⟨x, y, hxy⟩

/-- The XGAK chaining graph is connected exactly when the subgroup generated
by the plaintext permutations acts transitively on the position space.

Mathlib calls the group-action property `IsPretransitive`; for a nonempty
position type this is the usual notion of a transitive action. -/
theorem chainingConnected_iff_isPretransitive
    (K : XGAK P C X) :
    K.ChainingConnected ↔
      MulAction.IsPretransitive
        K.chainingGroup X := by
  rw [
    MulAction.isPretransitive_iff
  ]

  constructor

  · intro hconnected x y

    rcases
        hconnected x y
      with ⟨g, hg⟩

    refine ⟨g, ?_⟩

    change g.1 x = y

    exact hg

  · intro htransitive x y

    rcases
        htransitive x y
      with ⟨g, hg⟩

    refine ⟨g, ?_⟩

    change g.1 x = y
      at hg

    exact hg

end XGAK

end IsomorphicCipher
