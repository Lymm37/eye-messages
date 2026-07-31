# IsomorphicCipher

A Lean 4 formalization of deterministic symbol-by-symbol state-based ciphers whose outputs from different internal states are related by ciphertext-alphabet permutations (in other words, ciphers which produce isomorphs).

The project develops three connected themes:

1. **Isomorphism properties of deterministic state-based ciphers.**
2. **Concrete autokey mechanisms which produce isomorphs,** defining the hierarchy of CTAK ⊂ GCTAK ⊂ GAK ⊂ XGAK, and translations between their presentations.
3. **Representation and obstruction results**, including when a cipher can be represented as XGAK or GAK, how reversibility upgrades perfect isomorphism to coherent perfect isomorphism, and why certain nonassociative constructions fail.

## Core model

For plaintext alphabet `P`, ciphertext alphabet `C`, and state set `S`,
define a deterministic state-based cipher as:

```lean
structure Cipher (P C S) where
  output : S → P → C
  step   : S → P → S
```

A cipher processes one plaintext symbol at a time. `Cipher.runState` computes the final state after a plaintext word, and `Cipher.encrypt` computes the emitted ciphertext word.

Two basic reversibility notions are used throughout:

- `Cipher.PlaintextReversible`: at every known state, the next ciphertext symbol determines the next plaintext symbol. This is the common practical notion of reversible that is necessary for unique decryption to be possible.
- `Cipher.StateTransitionReversible`: each plaintext symbol acts bijectively on the state space. This allows you to undo state changes and compute the states at previous steps in the text, if you know the current state and plaintext.

## Isomorphism notions

The project distinguishes two levels of isomorphism. Originally there was just perfect isomorphism, but the definition was slightly ambiguous based on the order of the quantifiers, so it was split into two slightly different conditions, and the more fine-grained definition ended up being exactly what was needed to demonstrate equivalence with XGAK. On the other hand, the more general definition does include some ciphers outside of XGAK, and some of the theory was worked out for those as well.

### Perfect isomorphism

```lean
M.PerfectlyIsomorphic
```

For every two initial states and every plaintext word, there is a ciphertext permutation relating the two resulting ciphertexts. The permutation may depend on the plaintext word.

### Coherent perfect isomorphism

```lean
M.CoherentlyPerfectlyIsomorphic
```

For every two initial states, one ciphertext permutation works simultaneously for **all** plaintext words.

Coherent perfect isomorphism is a stricter condition:

```text
Coherently Perfectly Isomorphic ⊂ Perfectly Isomorphic
```

For finite state and ciphertext spaces, state-transition reversibility supplies a converse:

```text
PerfectlyIsomorphic + StateTransitionReversible
    ⇒ CoherentlyPerfectlyIsomorphic
```

This converse is proved constructively at the level of finite permutation groups by building plaintext words that undo state transitions. As a result, all XGAK ciphers are coherently perfectly isomorphic, as are all the classes of ciphers below them in the hierarchy.

## Mechanism hierarchy

The intended hierarchy is best understood as a hierarchy of **behavioral representation classes**, not literal equality of Lean structures or state spaces.

For ciphers with a nonempty state space, the proved hierarchy is:

```text
CTAK ⊂ GCTAK ⊂ GAK = Fixed Readout XGAK 
⊂ XGAK = CoherentlyPerfectlyIsomorphic
⊂ PerfectlyIsomorphic
```

The two equality signs have precise meanings:

- A cipher has a GAK realization iff it has a fixed-readout XGAK realization.
- A cipher has an XGAK realization iff it is coherently perfectly isomorphic.

These statements use `Cipher.RealizedBy`: every state behavior of the source cipher is reproduced exactly by some state of the realizing cipher. The realizing cipher may contain additional states, and behaviorally duplicate source states need not map injectively.

The remaining inclusions are proved to be proper subsets by the existence of example ciphers in one class of the hierarchy but not in the class below.

## Concrete mechanism families

### XGAK

An output-first XGAK setting consists of:

```lean
structure XGAK (P C X) where
  read : P → X
  perm : P → Equiv.Perm X
```

A state is a deck `D : X ≃ C` (positions `X` and card ciphertext labels `C`). On plaintext symbol `a`, the cipher reads `D (read a)` and updates the deck by precomposition with `perm a`.

Every XGAK cipher is coherently perfectly isomorphic. No transitivity assumption on the action on positions is required.

### FixedReadoutXGAK

A fixed-readout XGAK uses one distinguished post-permutation readout position:

```lean
structure FixedReadoutXGAK (P C X) where
  readAfter : X
  perm : P → Equiv.Perm X
```

Its effective output-first read position is `perm a readAfter`. It is converted directly to ordinary XGAK and inherits the XGAK isomorphism results, but is shown to be exactly equivalent to GAK, so it offers a nice bridge between the deck-based XGAK ciphers and the group-based ciphers lower in the hierarchy. (Though of course the deck still uses a permutation group.)

### GAK

An algebraic GAK setting consists of:

```lean
structure GAK (P C G) [Group G] where
  hidden : Subgroup G
  plain  : P → G
  label  : RightCoset hidden ≃ C
```

The state is `g : G`. Plaintext symbol `a` updates the state to

```text
plain(a) * g
```

and emits the label of its right coset modulo the hidden subgroup `hidden`.

Every GAK cipher is coherently perfectly isomorphic. Unique plaintext reversibility is equivalent to assigning distinct plaintext symbols to distinct right cosets of the hidden subgroup.

### GCTAK

GCTAK is the trivial-hidden-subgroup case of GAK:

```lean
structure GCTAK (P C G) [Group G] where
  plain  : P → G
  encode : G ≃ C
```

The ciphertext alphabet is in bijection with the entire state group. The direct GCTAK cipher is definitionally equal to its bundled GAK presentation. Plaintext reversibility is exactly injectivity of `plain`.

### CTAK

CTAK extends GCTAK with a cyclicity assumption:

```lean
structure CTAK (P C G) [Group G] [IsCyclic G]
    extends GCTAK P C G
```

All GCTAK results are inherited through `toGCTAK`. In particular, every CTAK cipher is coherently perfectly isomorphic, and plaintext reversibility is equivalent to injectivity of its plaintext map.

## Main representation theorems

### Coherent perfectly isomorphic ciphers are exactly XGAK-representable

Given a reference state `s₀`, coherent perfect isomorphism provides one ciphertext permutation for every state relative to `s₀`. These permutations become deck states in a canonical XGAK with position type `C`.

The construction proves:

```lean
Cipher.coherent_has_XGAK_realization
```

and, in behavioral-class form for nonempty state spaces:

```lean
Cipher.hasXGAKRepresentation_iff_coherentlyPerfectlyIsomorphic
```

### GAK and fixed-readout XGAK are behaviorally equivalent

A GAK acts on the right cosets of its hidden subgroup. Its fixed-readout XGAK representation uses:

- positions: right cosets of `hidden`;
- readout: the identity coset;
- plaintext position permutation: right multiplication by `plain a`;
- deck for state `g`: `H x ↦ label (H x g)`.

Conversely, a fixed-readout XGAK is represented as a GAK over the full symmetric group `Equiv.Perm X`, with hidden subgroup equal to the stabilizer of the fixed readout position.

For nonempty source state spaces, this yields:

```lean
Cipher.hasGAKRepresentation_iff_hasFixedReadoutXGAKRepresentation
```

## Reversibility and coherence

The reversible-state argument is split into two reusable layers.

1. `Cipher.UndoSystem` packages a continuation that returns every state after any plaintext word.
2. A "master word" concatenates finitely many tests, resetting the state between tests.

If perfect isomorphism holds on the master word, one ciphertext permutation works for every embedded test word. Since the ciphertext permutation group is finite when `C` is finite, this contradicts failure of coherence.

For finite `S`, bijective one-symbol transitions provide explicit undo words using the exponent of `Equiv.Perm S`. Therefore:

```lean
Cipher.perfect_implies_coherent_of_stateTransitionReversible
```

and consequently such a cipher has an XGAK realization.


## Nontransitive XGAK

XGAK's property of coherent perfect isomorphism does not depend on transitivity of the generated position action.

For any set of positions invariant under every plaintext permutation and its inverse, the set of ciphertext labels occupying that component is preserved by every step. This formalizes the independent-component or "multiple deck" variant of nontransitive XGAK.


## Irreducibility and reduction

For a group action on observable positions, the elements that act trivially form the kernel of the permutation representation. Quotienting the state group by that kernel gives exactly the induced permutation group.

For the canonical GAK coset action, this kernel is the normal core of the hidden subgroup:

```text
ker(coset action) = normalCore(H)
```

Thus the action is faithful exactly when `normalCore(H) = ⊥`, and

```text
G / normalCore(H) ≃ induced permutation group on cosets.
```

The current file proves this algebraic reduction and its generic observable-action analogue. It does **not yet** construct a fully reduced `GAK` object and prove exact encryption equivalence with the original cipher. (TODO, though this should be easy)

## Nonassociative obstruction

The nonassociative module studies a left-inverse loop-like structure in which every left multiplication is a permutation and a global left inverse property holds.

It proves that a fixed-point uniformity consequence of perfect isomorphism forces selected elements `q₁` and `q₂` to associate with every tested state. Therefore, if the plaintext mapping contains `q₁`, `q₂`, and the left inverse of `q₁ * q₂`, an explicit nonassociating triple gives a four-symbol plaintext witness showing that the resulting loop cipher is not perfectly isomorphic.

This is a conditional obstruction theorem, and does not prove that every nonassociative cipher fails perfect isomorphism, but it is conjectured that this is the case.

## Coalescing states

Perfect isomorphism restricts how non-injective state transitions may merge states.

If two states take the same transition under plaintext `a`, and an output emitted on that transition remains observable later from the common successor state, then the two transition outputs must be equal.

Therefore, if a transition merges two states while emitting different symbols, both differing symbols must be permanently inactive in the common future.

This does not prove that every perfectly isomorphic cipher has reversible transitions (in fact, there is a provided example which does not). However, it identifies the only way a visible non-injective merge can avoid contradiction.

Based on this, some additional work has been done showing an idea of "collision templates" which should fully cover perfect isomorphism, but hasn't been fully verified yet. 

There is also a strong notion that incoherent perfectly isomorphic ciphers are generally eventually coherent, in the sense that after some prefix, they eventually behave like an XGAK cipher, but the permutations may not be compatible with messages that had a different prefix.


## Module guide

### Foundation

#### `IsomorphicCipher/Core.lean`

Defines `Cipher`, `runState`, `encrypt`, list-composition lemmas, ciphertext-length preservation, plaintext reversibility, and state-transition reversibility.

#### `IsomorphicCipher.Decryptability.lean`

Defines decryptability of ciphers and offers a general program for decryption assuming known cipher settings and initial state, which deterministically returns failure (as `none`) if the ciphertext could not have been produced by the cipher. Does not make any claims about decryptability without knowing the settings... Good luck with that.

### Isomorphism

#### `IsomorphicCipher/Isomorphism/Perfect.lean`

Defines the more general form of perfect isomorphism, where the ciphertext permutation may depend on the plaintext word. Also defines other isomorphism scales, for word/phrase isomorphism, but these are not currently used.

#### `IsomorphicCipher/Isomorphism/Coherent.lean`

Defines coherent perfect isomorphism, where for each pair of states, a single permutation describes the transformation between two ciphertexts for all words, and proves that coherent perfect isomorphism implies perfect isomorphism.

### XGAK

#### `IsomorphicCipher/XGAK/XGAK.lean`

Defines output-first XGAK, its deterministic cipher, pointwise deck relations, preservation of those relations under steps, coherent and ordinary perfect isomorphism, and the plaintext-reversibility criterion `Injective read`.

#### `IsomorphicCipher/XGAK/FixedReadoutXGAK.lean`

Defines the fixed post-permutation readout specialization, converts it to output-first XGAK, and transfers coherent/perfect isomorphism and plaintext-reversibility results.

#### `IsomorphicCipher/XGAK/Nontransitive.lean`

Defines invariant position sets, proves preservation of the labels occupying an invariant component, and records explicitly that XGAK coherence requires no transitivity assumption.

#### `IsomorphicCipher/XGAK/Representation.lean`

Builds coherent deck coordinates relative to a reference state and constructs a canonical XGAK realization of every coherently perfectly isomorphic cipher. Also proves that plaintext reversibility makes the canonical readout map injective.

#### `IsomorphicCipher/XGAK/TransitionReversible.lean`

Defines symbol-level and word-level undo systems, derives coherence from perfect isomorphism plus undo words, constructs undo words from finite reversible state transitions, and obtains an XGAK realization in the finite reversible-state case. Therefore every XGAK cipher is state transition reversible. (All GAK, GCTAK, and CTAK ciphers are also state transition reversible.)

#### `IsomorphicCipher/XGAK/StateTransitionFacts.lean`

Defines uniform-reset and pair-return conditions, proves their equivalence with state-transition reversibility on finite state spaces, and proves that every XGAK step is bijective on the complete deck-state space.

#### `IsomorphicCipher/XGAK/LabeledXGAK.lean`

What if we allow duplicate labels on cards? Turns out that assuming reversibility, this doesn't actually get us any new perfectly isomorphic cipher methods.

#### `IsomorphicCipher/XGAK/RestrictedXGAK.lean`

Restriction to a subset (really subgroup) instead of the full symmetric group. Should be pretty much the same, but this file hasn't been added to, and might not really be necessary.


### GAK

#### `IsomorphicCipher/GAK/Cosets.lean`

Defines right-coset equality as a relation, proves its equivalence-relation laws, cancellation under common right multiplication, transitivity of the right action, the quotient `RightCoset H`, and right multiplication as a permutation of that quotient.

#### `IsomorphicCipher/GAK/GAK.lean`

Defines algebraic GAK and its canonical cipher (with cosets as the ciphertext symbols directly). Proves coherent/perfect isomorphism using right multiplication on cosets, characterizes plaintext reversibility by distinct right-coset representatives, defines partial right-transversal data, and proves collision persistence and failure of reversibility under a coset collision.

#### `IsomorphicCipher/GAK/GAKConditions.lean`

Proves that doubles happen in GAK ciphers exactly when a plaintext element is selected from the hidden subgroup (identity coset), and that doubles can be consistently avoided by not choosing an element from this coset.

### `IsomorphicCipher/GAK/GAKPlaintextCardinality.lean`

Proves some results about the sizes of the plaintext and ciphertext alphabets for GAK. For a plaintext reversible cipher, the maximal size of the plaintext alphabet is the size of the ciphertext alphabet, and if doubles are avoided, the plaintext alphabet must be strictly smaller than the ciphertext alphabet.

#### `IsomorphicCipher/GAK/SemidirectGAK.lean`

Studies fixed-hidden-coordinate representatives in a semidirect product. Constructs the induced permutation on visible coordinates, proves the normalization identity, and shows that the visible subgroup acts faithfully by left multiplication.

This is an algebraic supporting module rather than a complete `GAK` conversion theorem.

### GCTAK and CTAK

#### `IsomorphicCipher/GCTAK/GCTAK.lean`

Defines GCTAK, constructs its trivial-subgroup GAK presentation, proves exact equality of the direct and GAK ciphers, transfers coherent/perfect isomorphism, and characterizes plaintext reversibility by injectivity of `plain`.

#### `IsomorphicCipher/CTAK/CTAK.lean`

Defines CTAK as GCTAK over a cyclic group and delegates the GAK conversion, isomorphism, and reversibility results to the underlying GCTAK structure.

### Conventions

#### `IsomorphicCipher/Conventions/OutputConventions.lean`

Defines output-last and output-medial XGAK conventions, proves exact equivalence with output-first XGAK, constructs arbitrary medial factorizations of output-first settings, and proves invariance under global renaming of positions.

#### `IsomorphicCipher/Conventions/GAKOutputConventions.lean`

Realizes algebraic GAK as fixed-readout, output-last, and output-first XGAK on its right-coset position space. Defines the deck corresponding to a group state and proves exact ciphertext preservation for every plaintext word.

#### `IsomorphicCipher/Conventions/MultiplicationConventions.lean`

Relates left- and right-multiplication group-cipher conventions through inversion of states and plaintext elements. Also proves that inversion exchanges exact right-coset and left-coset labeling conventions.

### Behavioral equivalence

#### `IsomorphicCipher/Equivalence/Representability.lean`

Defines `Cipher.RealizedBy` and representation predicates for XGAK, fixed-readout XGAK, GAK, GCTAK, and CTAK. Proves the mechanism hierarchy inclusions, behavioral equality of GAK and fixed-readout XGAK, and behavioral equality of XGAK representability with coherent perfect isomorphism.

#### `IsomorphicCipher/Equivalence/Irreducibility.lean`

Proves generic action-kernel reduction, identifies the GAK coset-action kernel with the normal core, and states the corresponding observable-action criterion for XGAK.

### Analysis

#### `IsomorphicCipher/Analysis/ChainingGraph.lean`

Defines the chaining graph and shows that it is equivalent to the Cayley graph in GCTAK and the Schreier coset graph in GAK.

#### `IsomorphicCipher/Analysis/CiphertextChaining.lean`

Attempts to formalize subgraphs of the chaining graph observed from ciphertext containing candidate isomorphs. Work in progress.

### Examples

#### `IsomorphicCipher/Examples/StrictnessInfrastructure.lean`

Helper theorems for examples used to demonstrate the hierarchy of isomorphic ciphers.

#### `IsomorphicCipher/Examples/KleinFourStrictness.lean`

Proves that a GCTAK cipher with state group as the Klein four-group (C2 x C2) cannot be represented as CTAK, demonstrating CTAK ⊂ GCTAK.

#### `IsomorphicCipher/Examples/S3GAKStrictness.lean`

Proves that a GAK cipher with state group S3 and hidden subgroup C2 cannot be represented as GCTAK, demonstrating GCTAK ⊂ GAK.

#### `IsomorphicCipher/Examples/ProgressiveAlphabetStrictness.lean`

Proves that a progressive alphabet cipher (a particular instance of an XGAK cipher) cannot be represented as GAK, demonstrating GAK ⊂ XGAK.

#### `IsomorphicCipher/Examples/PerfectNotCoherent.lean`

An unusual example of a cipher with non-injective state transitions which is still perfectly isomorphic but not coherently perfectly isomorphic and cannot be expressed as XGAK, demonstrating XGAK ⊂ PerfectlyIsomorphic (under the more general definition of perfect isomorphism that the permutation can vary with the word being encrypted).

#### `IsomorphicCipher/Examples/ChainingGraphExamples.lean`

Examples for the chaining graph. Work in progress.

### Other results

#### `IsomorphicCipher/Nonassociative/NonAssociativity.lean`

Defines the loop data needed by the nonassociativity argument and proves that a suitable nonassociating triple contradicts perfect isomorphism.


#### `IsomorphicCipher/Beyond/Coalescence.lean`

Only applies to ciphers with non-injective state transitions (so beyond XGAK). Defines future-active ciphertext symbols and proves restrictions on state mergers in perfectly isomorphic ciphers. A visible merge with unequal outputs can occur only if both outputs become permanently inactive afterward.

#### `IsomorphicCipher/Beyond/EventualCoherence.lean`

Gives conditions for when a cipher which isn't coherently perfectly isomorphic can still eventually be coherent after some set of prefixes. Attempts to formalize the idea that non-coherent perfectly isomorphic ciphers are eventually coherent, so they can eventually be described as XGAK, but the permutations may not be compatible with other messages using different prefixes.

#### `IsomorphicCipher/Beyond/TransformationXGAK.lean`

An extension of XGAK that allows for non-injective state transformations. Work in progress, and not a very good name, but perfectly isomorphic ciphers that are not coherently perfectly isomorphic should lie within this class.

#### `IsomorphicCipher/Beyond/CollisionTemplateTransformationXGAK.lean`

Very bad name, but this should be the full class of perfectly isomorphic ciphers. Work in progress, and it remains to be seen whether this definition of them is useful.

#### `IsomorphicCipher/Beyond/PerfectCollisionTemplateEquivalence.lean`

Proofs showing that collision templates end up being equivalent to perfect isomorphism.

#### `IsomorphicCipher/Beyond/PrefixCyclesAndXGAK.lean`

Some more results about the idea that perfectly isomorphic ciphers should behave like XGAK after some prefix essentially determining which of several mutually incompatible XGAK ciphers will be used. Work in progress.

#### `IsomorphicCipher/Beyond/PrefixConeGraph.lean`

Attempts to define a graph which shows the relations between prefixes, where "good" vertices define coherent future outputs ("cones" of future words) and "bad" vertices define incoherence, with some amount of incompatibility between permutations for different words. Work in progress.

### Validation

#### `IsomorphicCipher/CheckAll.lean`

Imports the project modules and prints info on the theorems as a compilation smoke test.

## Current maintenance notes

Some of these could be cleaned up, there might still be some duplicate theorems.
Some of the explanations could also be made clearer. Double-checking the proofs would be good.
However, `sorry` is not used, and everything in the project right now compiles.
