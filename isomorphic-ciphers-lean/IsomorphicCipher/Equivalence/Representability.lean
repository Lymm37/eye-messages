import IsomorphicCipher.XGAK.Representation
import IsomorphicCipher.XGAK.FixedReadoutXGAK
import IsomorphicCipher.GAK.GAK
import IsomorphicCipher.Conventions.GAKOutputConventions
import IsomorphicCipher.GCTAK.GCTAK
import IsomorphicCipher.CTAK.CTAK

set_option autoImplicit false

universe uP uC uS uT uU uX uG

namespace IsomorphicCipher

/-!
# Behavioral representability

`M.RealizedBy N` means that every initial-state behavior of `M` is reproduced
exactly by some initial state of `N`.

This is intentionally weaker than an isomorphism of raw state spaces:
behaviorally duplicate states may be identified, and the realizing cipher may
contain additional states.
-/

namespace Cipher

variable
  {P : Type uP}
  {C : Type uC}
  {S : Type uS}
  {T : Type uT}
  {U : Type uU}

/-- Every state behavior of `M` occurs as a state behavior of `N`.

The map need not be injective: behaviorally duplicate states of `M` may be
represented by the same state of `N`.
-/
def RealizedBy
    (M : Cipher P C S)
    (N : Cipher P C T) : Prop :=
  ∃ stateMap : S → T,
    ∀ (s : S) (w : List P),
      N.encrypt (stateMap s) w =
        M.encrypt s w

theorem RealizedBy.refl
    (M : Cipher P C S) :
    M.RealizedBy M :=
  ⟨id, by
    intro s w
    rfl⟩

theorem RealizedBy.trans
    {M : Cipher P C S}
    {N : Cipher P C T}
    {L : Cipher P C U}
    (hMN : M.RealizedBy N)
    (hNL : N.RealizedBy L) :
    M.RealizedBy L := by
  rcases hMN with ⟨f, hf⟩
  rcases hNL with ⟨g, hg⟩
  refine ⟨g ∘ f, ?_⟩
  intro s w
  rw [Function.comp_apply, hg, hf]

/-- Stronger notion of behavioral equivalence than `RealizedBy`. -/
structure StateSimulation
    (M : Cipher P C S)
    (N : Cipher P C T) where
  stateMap : S → T
  output_commutes :
    ∀ s a,
      N.output (stateMap s) a =
        M.output s a
  step_commutes :
    ∀ s a,
      N.step (stateMap s) a =
        stateMap (M.step s a)

theorem StateSimulation.realizedBy
    {M : Cipher P C S}
    {N : Cipher P C T}
    (h : StateSimulation M N) :
    M.RealizedBy N := by
  refine ⟨h.stateMap, ?_⟩
  intro s w
  induction w generalizing s with
  | nil =>
      rfl
  | cons a w ih =>
      simp only [Cipher.encrypt_cons]
      rw [h.output_commutes, h.step_commutes, ih]

/-- The cipher has an output-first XGAK realization whose position type lies
in universe `uX`. -/
def HasXGAKRepresentation
    (M : Cipher P C S) : Prop :=
  ∃ (X : Type uX) (K : XGAK P C X),
    M.RealizedBy K.toCipher

/-- The cipher has a fixed-readout XGAK realization whose position type lies
in universe `uX`. -/
def HasFixedReadoutXGAKRepresentation
    (M : Cipher P C S) : Prop :=
  ∃ (X : Type uX) (K : FixedReadoutXGAK P C X),
    M.RealizedBy K.toCipher

/-- The cipher has an algebraic GAK realization whose group lies in universe
`uG`.

The `Group G` instance is stored explicitly inside the existential.
-/
def HasGAKRepresentation
    (M : Cipher P C S) : Prop :=
  ∃ (G : Type uG) (instG : Group G),
    @Exists (@GAK P C G instG) fun K =>
      M.RealizedBy (@GAK.toCipher P C G instG K)

/-- The cipher has a GCTAK realization whose group lies in universe `uG`. -/
def HasGCTAKRepresentation
    (M : Cipher P C S) : Prop :=
  ∃ (G : Type uG) (instG : Group G),
    @Exists (@GCTAK P C G instG) fun K =>
      M.RealizedBy (@GCTAK.toCipher P C G instG K)

/-- The cipher has a CTAK realization in witness universe `uG`. -/
def HasCTAKRepresentation
    (M : Cipher P C S) : Prop :=
  ∃ (G : Type uG)
      (instG : Group G)
      (instCyclic : IsCyclic G),
    @Exists (@CTAK P C G instG instCyclic) fun K =>
      M.RealizedBy
        (@CTAK.toCipher P C G instG instCyclic K)

end Cipher

/-!
## Fixed-readout XGAK as an algebraic GAK

For a fixed readout point `x₀ : X`, use the full symmetric group
`Equiv.Perm X`. The hidden subgroup consists of permutations fixing `x₀`.

The right coset of a permutation `g` is identified with the point
`g⁻¹ x₀`. This is the convention needed for the algebraic GAK left update to
reproduce the XGAK deck update.
-/

namespace FixedReadoutXGAK

variable
  {P : Type uP}
  {C : Type uC}
  {X : Type uX}

/-- The stabilizer of the distinguished fixed-readout position. -/
def readStabilizer
    (x₀ : X) :
    Subgroup (Equiv.Perm X) where
  carrier := {g | g x₀ = x₀}

  one_mem' := by
    simp

  mul_mem' := by
    intro g h hg hh
    change (g * h) x₀ = x₀
    rw [Equiv.Perm.mul_apply, hh, hg]

  inv_mem' := by
    intro g hg
    have hg' : g x₀ = x₀ := hg
    change g⁻¹ x₀ = x₀
    apply g.injective
    simpa using hg'.symm

/-- Send the right coset of `g` to the point `g⁻¹ x₀`. -/
def rightCosetReadPoint
    (x₀ : X) :
    GAK.RightCoset (readStabilizer x₀) → X :=
  Quotient.lift
    (fun g : Equiv.Perm X => g⁻¹ x₀)
    (by
      intro g h hgh

      have hgh' :
          (g * h⁻¹) x₀ = x₀ :=
        hgh

      rw [Equiv.Perm.mul_apply] at hgh'

      apply g.injective
      simpa using hgh'.symm)

/-- Right cosets of the readout stabilizer are canonically equivalent to the
position set. -/
noncomputable def rightCosetReadEquiv
    (x₀ : X) :
    GAK.RightCoset (readStabilizer x₀) ≃ X := by
  classical

  refine Equiv.ofBijective
    (rightCosetReadPoint x₀)
    ⟨?_, ?_⟩

  · intro q
    refine Quotient.inductionOn q ?_
    intro g r
    refine Quotient.inductionOn r ?_
    intro h hpoint

    have hpoint' :
        g⁻¹ x₀ = h⁻¹ x₀ := by
      simpa [rightCosetReadPoint] using hpoint

    apply
      (GAK.rightCoset_eq_iff
        (readStabilizer x₀) g h).2

    change (g * h⁻¹) x₀ = x₀
    rw [Equiv.Perm.mul_apply, ← hpoint']
    simp

  · intro x
    refine
      ⟨GAK.rightCoset
          (readStabilizer x₀)
          (Equiv.swap x x₀),
        ?_⟩

    change (Equiv.swap x x₀)⁻¹ x₀ = x
    simp

@[simp]
theorem rightCosetReadEquiv_apply_rightCoset
    (x₀ : X)
    (g : Equiv.Perm X) :
    rightCosetReadEquiv x₀
        (GAK.rightCoset (readStabilizer x₀) g) =
      g⁻¹ x₀ :=
  rfl

/-- The algebraic group state corresponding to deck `D`, relative to a
reference deck `D₀`. -/
def stateCoordinate
    (D₀ D : X ≃ C) :
    Equiv.Perm X :=
  D₀.trans D.symm

@[simp]
theorem stateCoordinate_afterPerm
    (D₀ D : X ≃ C)
    (π : Equiv.Perm X) :
    stateCoordinate D₀ (π.trans D) =
      π⁻¹ * stateCoordinate D₀ D := by
  ext x
  simp [
    stateCoordinate,
    Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def
  ]

def deckFromCoordinate
    (D₀ : X ≃ C)
    (g : Equiv.Perm X) :
    X ≃ C :=
  g.symm.trans D₀

@[simp]
theorem deckFromCoordinate_stateCoordinate
    (D₀ D : X ≃ C) :
    deckFromCoordinate D₀
      (stateCoordinate D₀ D) =
      D := by
  ext x
  simp [deckFromCoordinate, stateCoordinate]

@[simp]
theorem stateCoordinate_deckFromCoordinate
    (D₀ : X ≃ C)
    (g : Equiv.Perm X) :
    stateCoordinate D₀
      (deckFromCoordinate D₀ g) =
      g := by
  ext x
  simp [deckFromCoordinate, stateCoordinate]

/-- Convert a fixed-readout XGAK setting to an algebraic GAK setting on the
full symmetric group of its position set. -/
noncomputable def toGAK
    (K : FixedReadoutXGAK P C X)
    (D₀ : X ≃ C) :
    GAK P C (Equiv.Perm X) where
  hidden :=
    readStabilizer K.readAfter

  plain a :=
    (K.perm a)⁻¹

  label :=
    (rightCosetReadEquiv K.readAfter).trans D₀

/-- The GAK label assigned to the coset of a position permutation. -/
@[simp]
theorem toGAK_label_rightCoset
    (K : FixedReadoutXGAK P C X)
    (D₀ : X ≃ C)
    (g : Equiv.Perm X) :
    (K.toGAK D₀).label
        (GAK.rightCoset
          (readStabilizer K.readAfter) g) =
      D₀ (g⁻¹ K.readAfter) := by
  change
    D₀
        (rightCosetReadEquiv K.readAfter
          (GAK.rightCoset
            (readStabilizer K.readAfter) g)) =
      D₀ (g⁻¹ K.readAfter)

  rw [rightCosetReadEquiv_apply_rightCoset]

@[simp]
theorem toGAK_output_stateCoordinate
    (K : FixedReadoutXGAK P C X)
    (D₀ D : X ≃ C)
    (a : P) :
    (K.toGAK D₀).toCipher.output
        (stateCoordinate D₀ D) a =
      K.toCipher.output D a := by
  change
    (K.toGAK D₀).label
        (GAK.rightCoset
          (readStabilizer K.readAfter)
          ((K.perm a)⁻¹ *
            stateCoordinate D₀ D)) =
      D (K.perm a K.readAfter)

  rw [toGAK_label_rightCoset]

  simp [
    stateCoordinate,
    Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def
  ]

@[simp]
theorem toGAK_step_stateCoordinate
    (K : FixedReadoutXGAK P C X)
    (D₀ D : X ≃ C)
    (a : P) :
    (K.toGAK D₀).toCipher.step
        (stateCoordinate D₀ D) a =
      stateCoordinate D₀
        (K.toCipher.step D a) := by
  change
    (K.perm a)⁻¹ *
        stateCoordinate D₀ D =
      stateCoordinate D₀
        ((K.perm a).trans D)

  exact
    (stateCoordinate_afterPerm
      D₀ D (K.perm a)).symm

/-- The algebraic GAK constructed from a reference deck reproduces every deck
behavior of the fixed-readout XGAK setting. -/
theorem encrypt_toGAK
    (K : FixedReadoutXGAK P C X)
    (D₀ D : X ≃ C) :
    ∀ w : List P,
      (K.toGAK D₀).toCipher.encrypt
          (stateCoordinate D₀ D) w =
        K.toCipher.encrypt D w := by
  intro w

  induction w generalizing D with
  | nil =>
      rfl

  | cons a w ih =>
      simp only [Cipher.encrypt_cons]

      rw [
        toGAK_output_stateCoordinate,
        toGAK_step_stateCoordinate,
        ih
      ]

/-- Every fixed-readout XGAK setting with a chosen reference deck is realized
by its algebraic GAK presentation. -/
theorem realizedBy_GAK
    (K : FixedReadoutXGAK P C X)
    (D₀ : X ≃ C) :
    K.toCipher.RealizedBy
      (K.toGAK D₀).toCipher := by
  refine ⟨stateCoordinate D₀, ?_⟩
  intro D w
  exact encrypt_toGAK K D₀ D w

/-- Forgetting the common-readout restriction gives an ordinary XGAK
realization without changing the deterministic cipher. -/
theorem realizedBy_XGAK
    (K : FixedReadoutXGAK P C X) :
    K.toCipher.RealizedBy
      K.toOutputFirst.toCipher := by
  refine ⟨id, ?_⟩
  intro D w
  rfl

end FixedReadoutXGAK

/-! ## Existing mechanism conversions as behavioral realizations -/

namespace GAK

variable
  {P : Type uP}
  {C : Type uC}
  {G : Type uG}
  [Group G]

/-- Every algebraic GAK behavior is realized by its fixed-readout XGAK
presentation. -/
theorem realizedBy_fixedReadoutXGAK
    (K : GAK P C G) :
    K.toCipher.RealizedBy
      K.toFixedReadoutXGAK.toCipher := by
  refine ⟨K.deckOfState, ?_⟩
  intro g w
  exact encrypt_toFixedReadoutXGAK K g w

end GAK

namespace GCTAK

variable
  {P : Type uP}
  {C : Type uC}
  {G : Type uG}
  [Group G]

/-- Every GCTAK behavior is realized by its trivial-hidden-subgroup GAK
presentation. -/
theorem realizedBy_GAK
    (K : GCTAK P C G) :
    K.toCipher.RealizedBy
      K.toGAK.toCipher := by
  refine ⟨id, ?_⟩
  intro s w
  exact encrypt_toGAK K s w

end GCTAK

/-! ## Equality and inclusion results for representation classes -/

namespace Cipher

variable
  {P : Type uP}
  {C : Type uC}
  {S : Type uS}

/-- A GCTAK representation induces a GAK representation in the same witness
universe. -/
theorem HasGCTAKRepresentation.toHasGAKRepresentation
    {M : Cipher P C S}
    (h :
      HasGCTAKRepresentation.{uP, uC, uS, uG} M) :
    HasGAKRepresentation.{uP, uC, uS, uG} M := by
  rcases h with ⟨G, instG, K, hMK⟩
  letI : Group G := instG

  refine ⟨G, instG, K.toGAK, ?_⟩
  exact hMK.trans K.realizedBy_GAK

/-- A GAK representation induces a fixed-readout XGAK representation in the
same witness universe. -/
theorem HasGAKRepresentation.toHasFixedReadoutXGAKRepresentation
    {M : Cipher P C S}
    (h :
      HasGAKRepresentation.{uP, uC, uS, uG} M) :
    HasFixedReadoutXGAKRepresentation.{uP, uC, uS, uG} M := by
  rcases h with ⟨G, instG, K, hMK⟩
  letI : Group G := instG

  refine
    ⟨GAK.RightCoset K.hidden,
      K.toFixedReadoutXGAK,
      ?_⟩

  exact
    hMK.trans
      K.realizedBy_fixedReadoutXGAK

/-- For a nonempty original state space, every fixed-readout XGAK
representation induces a GAK representation in the same witness universe.

Nonemptiness supplies one realized deck to use as the reference deck `D₀`.
-/
theorem HasFixedReadoutXGAKRepresentation.toHasGAKRepresentation
    {M : Cipher P C S}
    [Nonempty S]
    (h :
      HasFixedReadoutXGAKRepresentation.{uP, uC, uS, uX} M) :
    HasGAKRepresentation.{uP, uC, uS, uX} M := by
  classical

  rcases h with ⟨X, K, f, hf⟩

  let s₀ : S :=
    Classical.choice (inferInstance : Nonempty S)

  let D₀ : X ≃ C :=
    f s₀

  refine
    ⟨Equiv.Perm X,
      inferInstance,
      K.toGAK D₀,
      ?_⟩

  refine
    ⟨fun s =>
        FixedReadoutXGAK.stateCoordinate
          D₀ (f s),
      ?_⟩

  intro s w

  calc
    (K.toGAK D₀).toCipher.encrypt
        (FixedReadoutXGAK.stateCoordinate
          D₀ (f s)) w
        =
      K.toCipher.encrypt (f s) w :=
        FixedReadoutXGAK.encrypt_toGAK
          K D₀ (f s) w

    _ = M.encrypt s w :=
      hf s w

/-- Algebraic GAK and fixed-readout XGAK define the same behavioral
representation class, for ciphers with a nonempty state space. -/
theorem hasGAKRepresentation_iff_hasFixedReadoutXGAKRepresentation
    (M : Cipher P C S)
    [Nonempty S] :
    HasGAKRepresentation.{uP, uC, uS, uG} M ↔
      HasFixedReadoutXGAKRepresentation.{uP, uC, uS, uG} M := by
  constructor

  · exact
      HasGAKRepresentation.toHasFixedReadoutXGAKRepresentation

  · exact
      HasFixedReadoutXGAKRepresentation.toHasGAKRepresentation

/-- A fixed-readout XGAK representation induces an ordinary XGAK
representation in the same witness universe. -/
theorem HasFixedReadoutXGAKRepresentation.toHasXGAKRepresentation
    {M : Cipher P C S}
    (h :
      HasFixedReadoutXGAKRepresentation.{uP, uC, uS, uX} M) :
    HasXGAKRepresentation.{uP, uC, uS, uX} M := by
  rcases h with ⟨X, K, hMK⟩

  refine
    ⟨X,
      K.toOutputFirst,
      ?_⟩

  exact
    hMK.trans
      K.realizedBy_XGAK

/-- A GAK representation induces an XGAK representation in the same witness
universe. -/
theorem HasGAKRepresentation.toHasXGAKRepresentation
    {M : Cipher P C S}
    (h :
      HasGAKRepresentation.{uP, uC, uS, uG} M) :
    HasXGAKRepresentation.{uP, uC, uS, uG} M :=
  HasFixedReadoutXGAKRepresentation.toHasXGAKRepresentation
    (HasGAKRepresentation.toHasFixedReadoutXGAKRepresentation h)

/-- Any cipher realized by an XGAK cipher is coherently perfectly
isomorphic. -/
theorem coherentlyPerfectlyIsomorphic_of_realizedBy_XGAK
    {X : Type uX}
    {M : Cipher P C S}
    (K : XGAK P C X)
    (hrealize : M.RealizedBy K.toCipher) :
    M.CoherentlyPerfectlyIsomorphic := by
  rcases hrealize with ⟨f, hf⟩
  intro s t

  rcases
      XGAK.coherentlyPerfectlyIsomorphic
        K (f s) (f t)
    with ⟨σ, hσ⟩

  refine ⟨σ, ?_⟩
  intro w

  rw [← hf t w, ← hf s w]
  exact hσ w

/-- Every XGAK-representable cipher is coherently perfectly isomorphic. -/
theorem HasXGAKRepresentation.coherentlyPerfectlyIsomorphic
    {M : Cipher P C S}
    (h :
      HasXGAKRepresentation.{uP, uC, uS, uX} M) :
    M.CoherentlyPerfectlyIsomorphic := by
  rcases h with ⟨X, K, hMK⟩
  exact
    coherentlyPerfectlyIsomorphic_of_realizedBy_XGAK
      K hMK

/-- Every coherently perfectly isomorphic cipher with a nonempty state space
has an XGAK realization whose position type is the ciphertext alphabet `C`.
-/
theorem hasXGAKRepresentation_of_coherentlyPerfectlyIsomorphic
    (M : Cipher P C S)
    [Nonempty S]
    (h : M.CoherentlyPerfectlyIsomorphic) :
    HasXGAKRepresentation.{uP, uC, uS, uC} M := by
  classical

  let s₀ : S :=
    Classical.choice (inferInstance : Nonempty S)

  rcases
      coherent_has_XGAK_realization
        M s₀ h
    with ⟨K, initialDeck, hrealize⟩

  exact
    ⟨C,
      K,
      ⟨initialDeck, hrealize⟩⟩

/-- XGAK representability with position universe `uC` is exactly coherent
perfect isomorphism, for ciphers with a nonempty state space. -/
theorem hasXGAKRepresentation_iff_coherentlyPerfectlyIsomorphic
    (M : Cipher P C S)
    [Nonempty S] :
    HasXGAKRepresentation.{uP, uC, uS, uC} M ↔
      M.CoherentlyPerfectlyIsomorphic := by
  constructor

  · exact
      HasXGAKRepresentation.coherentlyPerfectlyIsomorphic

  · exact
      hasXGAKRepresentation_of_coherentlyPerfectlyIsomorphic
        M

/-- Every XGAK-representable cipher is perfectly isomorphic. -/
theorem HasXGAKRepresentation.perfectlyIsomorphic
    {M : Cipher P C S}
    (h :
      HasXGAKRepresentation.{uP, uC, uS, uX} M) :
    M.PerfectlyIsomorphic :=
  Cipher.coherent_implies_perfect
    h.coherentlyPerfectlyIsomorphic

end Cipher

end IsomorphicCipher
