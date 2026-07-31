import IsomorphicCipher.Core
import IsomorphicCipher.Decryptability

/- Isomorphism definitions and checks -/
import IsomorphicCipher.Isomorphism.Perfect
import IsomorphicCipher.Isomorphism.Coherent

/- XGAK -/
import IsomorphicCipher.XGAK.XGAK
import IsomorphicCipher.XGAK.Nontransitive
import IsomorphicCipher.XGAK.Representation
import IsomorphicCipher.XGAK.TransitionReversible
import IsomorphicCipher.XGAK.StateTransitionFacts
import IsomorphicCipher.XGAK.FixedReadoutXGAK
import IsomorphicCipher.XGAK.RestrictedXGAK
import IsomorphicCipher.XGAK.LabeledXGAK

/- GAK -/
import IsomorphicCipher.GAK.Cosets
import IsomorphicCipher.GAK.GAK
import IsomorphicCipher.GAK.GAKConditions
import IsomorphicCipher.GAK.SemidirectGAK
import IsomorphicCipher.GAK.GAKPlaintextCardinality

/- GCTAK -/
import IsomorphicCipher.GCTAK.GCTAK

/- CTAK -/
import IsomorphicCipher.CTAK.CTAK

/- Conventions -/
import IsomorphicCipher.Conventions.MultiplicationConventions
import IsomorphicCipher.Conventions.GAKOutputConventions
import IsomorphicCipher.Conventions.OutputConventions

/- Equivalence -/
import IsomorphicCipher.Equivalence.Representability
import IsomorphicCipher.Equivalence.Irreducibility

/- Examples -/
import IsomorphicCipher.Examples.StrictnessInfrastructure
import IsomorphicCipher.Examples.KleinFourStrictness
import IsomorphicCipher.Examples.S3GAKStrictness
import IsomorphicCipher.Examples.ProgressiveAlphabetStrictness
import IsomorphicCipher.Examples.PerfectNotCoherent

/- Chaining Graph -/
import IsomorphicCipher.Analysis.ChainingGraph
import IsomorphicCipher.Analysis.CiphertextChaining
import IsomorphicCipher.Examples.ChainingGraphExamples

/- Nonassociative -/
import IsomorphicCipher.Beyond.NonAssociativity

/- New stuff that could use some more work -/
import IsomorphicCipher.Beyond.Coalescence
import IsomorphicCipher.Beyond.EventualCoherence
import IsomorphicCipher.Beyond.TransformationXGAK
import IsomorphicCipher.Beyond.CollisionTemplateTransformationXGAK
import IsomorphicCipher.Beyond.PerfectCollisionTemplateEquivalence
import IsomorphicCipher.Beyond.PrefixCyclesAndXGAK
import IsomorphicCipher.Beyond.PrefixConeGraph


/- Validate axioms required for theorems -/
/- Most require propext and Quot.sound, a few require Classical.choice -/

namespace IsomorphicCipher
namespace Cipher
/- Basic State Cipher definitions and properties -/
#print axioms runState_nil
#check runState_nil
#print axioms runState_cons
#check runState_cons
#print axioms encrypt_nil
#check encrypt_nil
#print axioms encrypt_cons
#check encrypt_cons
#print axioms runState_append
#check runState_append
#print axioms encrypt_append
#check encrypt_append
#print axioms length_encrypt
#check length_encrypt
#print axioms encrypt_injective_of_plaintextReversible
#check encrypt_injective_of_plaintextReversible
#print axioms previousStateComputable_of_stateTransitionReversible
#check previousStateComputable_of_stateTransitionReversible
#print axioms previousStateComputableForWord_of_stateTransitionReversible
#check previousStateComputableForWord_of_stateTransitionReversible

/- Decryptability -/
#print axioms decryptable_of_plaintextReversible
#check decryptable_of_plaintextReversible
#print axioms plaintextReversible_of_decryptable
#check plaintextReversible_of_decryptable
#print axioms decryptable_iff_plaintextReversible
#check decryptable_iff_plaintextReversible
#print axioms decryptable_iff_unique_valid_plaintext
#check decryptable_iff_unique_valid_plaintext
#print axioms decryptable_iff_existsUnique_of_valid
#check decryptable_iff_existsUnique_of_valid
#print axioms existsUnique_plaintextSymbol_of_valid
#check existsUnique_plaintextSymbol_of_valid
#print axioms output_eq_of_searchOutput_eq_some
#check output_eq_of_searchOutput_eq_some
#print axioms searchOutput_eq_some_of_mem
#check searchOutput_eq_some_of_mem

#print axioms decryptSymbol?_eq_some_iff
#check decryptSymbol?_eq_some_iff
#print axioms decryptSymbol?_eq_none_iff
#check decryptSymbol?_eq_none_iff
#print axioms decryptSymbol?_eq_none_iff
#check decryptSymbol?_eq_none_iff
#print axioms decrypt?_nil
#check decrypt?_nil
#print axioms decrypt?_encrypt
#check decrypt?_encrypt
#print axioms encrypt_eq_of_decrypt?_eq_some
#check encrypt_eq_of_decrypt?_eq_some
#print axioms decrypt?_eq_some_iff
#check decrypt?_eq_some_iff
#print axioms decrypt?_eq_none_iff_not_valid
#check decrypt?_eq_none_iff_not_valid
#print axioms decryptFinalState?_encrypt
#check decryptFinalState?_encrypt


/- Coherent Perfect Isomorphism -/
#print axioms coherent_implies_perfect
#check coherent_implies_perfect

/- Isomorphism Scales -/
#print axioms IsomorphicOn.mono
#check IsomorphicOn.mono
#print axioms PerfectlyIsomorphic.isomorphicOn
#check PerfectlyIsomorphic.isomorphicOn
#print axioms perfectlyIsomorphic_iff_isomorphicOn_univ
#check perfectlyIsomorphic_iff_isomorphicOn_univ
namespace IsomorphismScales
#print axioms perfect_implies_phrase
#check perfect_implies_phrase
#print axioms phrase_implies_word
#check phrase_implies_word
#print axioms word_implies_observed
#check word_implies_observed
#print axioms upper_hierarchy
#check upper_hierarchy
end IsomorphismScales
end Cipher

/- Multiplication conventions -/

namespace LeftGroupCipher
#print axioms toRight_output_inv
#check toRight_output_inv
#print axioms toRight_step_inv
#check toRight_step_inv
#print axioms encrypt_toRight
#check encrypt_toRight
end LeftGroupCipher

namespace RightGroupCipher
#print axioms toLeft_output_inv
#check toLeft_output_inv
#print axioms toLeft_step_inv
#check toLeft_step_inv
#print axioms encrypt_toLeft
#check encrypt_toLeft
end RightGroupCipher

namespace CosetConvention
#print axioms right_iff_left_inverse
#check right_iff_left_inverse
#print axioms exactRight_to_exactLeft
#check exactRight_to_exactLeft
#print axioms exactLeft_to_exactRight
#check exactLeft_to_exactRight
end CosetConvention

/- XGAK -/

namespace XGAK
#print axioms deckRelated_step
#check deckRelated_step
#print axioms encrypt_related
#check encrypt_related
#print axioms coherentlyPerfectlyIsomorphic
#check coherentlyPerfectlyIsomorphic
#print axioms perfectlyIsomorphic
#check perfectlyIsomorphic
#print axioms plaintextReversible_iff /- Requires Classical.choice -/
#check plaintextReversible_iff
#print axioms image_invariantPositions_step
#check image_invariantPositions_step
end XGAK

/- Output conventions for XGAK -/

namespace OutputLastXGAK
#print axioms encrypt_toOutputFirst
#check encrypt_toOutputFirst
#print axioms plaintextReversible_iff /- Requires Classical.choice -/
#check plaintextReversible_iff
end OutputLastXGAK

namespace XGAK
#print axioms encrypt_toOutputLast
#check encrypt_toOutputLast
end XGAK

namespace MedialXGAK
#print axioms encrypt_toOutputFirst
#check encrypt_toOutputFirst
#print axioms encrypt_toOutputLast
#check encrypt_toOutputLast
#print axioms ofOutputFirstWithBefore_output
#check ofOutputFirstWithBefore_output
#print axioms ofOutputFirstWithBefore_step
#check ofOutputFirstWithBefore_step
#print axioms encrypt_ofOutputFirstWithBefore
#check encrypt_ofOutputFirstWithBefore
end MedialXGAK

namespace XGAK
#print axioms renamePositions_output
#check renamePositions_output
#print axioms renamePositions_step
#check renamePositions_step
#print axioms encrypt_renamePositions
#check encrypt_renamePositions
end XGAK

/- Fixed Readout XGAK -/

namespace FixedReadoutXGAK
#print axioms coherentlyPerfectlyIsomorphic
#check coherentlyPerfectlyIsomorphic
#print axioms perfectlyIsomorphic
#check perfectlyIsomorphic
#print axioms plaintextReversible_iff /- Requires Classical.choice -/
#check plaintextReversible_iff
end FixedReadoutXGAK

/- Representation of XGAK with Coherent Coordinates -/

namespace Cipher
namespace CoherentCoordinates
#print axioms output_eq
#check output_eq
#print axioms step_represents
#check step_represents
#print axioms encrypt_eq_of_represents
#check encrypt_eq_of_represents
end CoherentCoordinates
#print axioms coherent_has_XGAK_realization /- Requires Classical.choice -/
#check coherent_has_XGAK_realization
#print axioms coherent_realization_read_injective /- Requires Classical.choice -/
#check coherent_realization_read_injective

/- Reversibility of XGAK -/

namespace SymbolUndoSystem
#print axioms cancelsWord
#check cancelsWord
end SymbolUndoSystem
namespace UndoSystem
#print axioms masterWord_cons
#check masterWord_cons
#print axioms relation_on_prefix
#check relation_on_prefix
#print axioms relation_after_reset
#check relation_after_reset
#print axioms relation_of_mem_masterWord
#check relation_of_mem_masterWord
end UndoSystem
#print axioms perfect_implies_coherent_of_undo /- Requires Classical.choice -/
#check perfect_implies_coherent_of_undo
#print axioms runState_replicate /- Requires Classical.choice -/
#check runState_replicate
#print axioms perfect_implies_coherent_of_stateTransitionReversible /- Requires Classical.choice -/
#check perfect_implies_coherent_of_stateTransitionReversible
#print axioms perfect_stateTransitionReversible_has_XGAK_realization /- Requires Classical.choice -/
#check perfect_stateTransitionReversible_has_XGAK_realization
#print axioms stateTransitionReversible_implies_uniformReset /- Requires Classical.choice -/
#check stateTransitionReversible_implies_uniformReset
#print axioms uniformReset_implies_pairReturn
#check uniformReset_implies_pairReturn
#print axioms step_injective_of_pairReturn
#check step_injective_of_pairReturn
#print axioms pairReturn_iff_stateTransitionReversible /- Requires Classical.choice -/
#check pairReturn_iff_stateTransitionReversible
#print axioms uniformReset_iff_stateTransitionReversible /- Requires Classical.choice -/
#check uniformReset_iff_stateTransitionReversible
end Cipher

namespace XGAK
#print axioms stateTransitionReversible
#check stateTransitionReversible
end XGAK

namespace GAK
/- Cosets -/

#print axioms sameRightCoset_refl
#check sameRightCoset_refl
#print axioms sameRightCoset_symm
#check sameRightCoset_symm
#print axioms sameRightCoset_trans
#check sameRightCoset_trans
#print axioms sameRightCoset_mul_right_iff
#check sameRightCoset_mul_right_iff
#print axioms sameRightCoset_trivialSubgroup_iff_eq
#check sameRightCoset_trivialSubgroup_iff_eq
#print axioms rightCoset_eq_iff
#check rightCoset_eq_iff
#print axioms rightMul_rightCoset
#check rightMul_rightCoset
#print axioms rightMulEquiv_rightCoset
#check rightMulEquiv_rightCoset
#print axioms rightMulEquiv_trans
#check rightMulEquiv_trans
#print axioms rightCoset_action_transitive
#check rightCoset_action_transitive

/- GAK -/
#print axioms ciphertextRightMulEquiv_apply
#check ciphertextRightMulEquiv_apply
#print axioms rightMulEquiv_trans
#check rightMulEquiv_trans
#print axioms encrypt_right_related
#check encrypt_right_related
#print axioms coherentlyPerfectlyIsomorphic
#check coherentlyPerfectlyIsomorphic
#print axioms perfectlyIsomorphic
#check perfectlyIsomorphic
#print axioms selectsDistinctRightCosets_iff_injective_plainCoset
#check selectsDistinctRightCosets_iff_injective_plainCoset
#print axioms toCipher_plaintextReversible_iff
#check toCipher_plaintextReversible_iff
#print axioms not_plaintextReversible_of_cosetCollision
#check not_plaintextReversible_of_cosetCollision
#print axioms cosetCollision_persists
#check cosetCollision_persists

namespace RightCosetRepresentativeMap
#print axioms plaintextReversible
#check plaintextReversible
#print axioms canonical_plaintextReversible
#check canonical_plaintextReversible
#print axioms not_plaintextReversible_of_cosetCollision
#check not_plaintextReversible_of_cosetCollision
#print axioms cosetCollision_persists
#check cosetCollision_persists
#print axioms cosetAction_transitive
#check cosetAction_transitive
end RightCosetRepresentativeMap

/- GAK Conditions -/

#print axioms next_output_eq_current_iff_mem
#check next_output_eq_current_iff_mem
#print axioms noDoubledCiphertext_iff
#check noDoubledCiphertext_iff
#print axioms exists_plain_mem_hidden_of_usesEveryRightCoset
#check exists_plain_mem_hidden_of_usesEveryRightCoset
#print axioms not_noDoubled_of_usesEveryRightCoset
#check not_noDoubled_of_usesEveryRightCoset
end GAK

/- Semidirect GAK -/

namespace SemidirectGAK
#print axioms leftMulPerm_apply
#check leftMulPerm_apply
#print axioms correction_mul_right
#check correction_mul_right
#print axioms inducedPerm_apply
#check inducedPerm_apply
#print axioms normalize_left_mul
#check normalize_left_mul
#print axioms induced_is_bijective
#check induced_is_bijective
#print axioms visibleAction_apply /- Requires Classical.choice -/
#check visibleAction_apply
#print axioms induced_visible /- Requires Classical.choice -/
#check induced_visible
#print axioms visibleAction_mul /- Requires Classical.choice -/
#check visibleAction_mul
#print axioms visibleAction_injective /- Requires Classical.choice -/
#check visibleAction_injective
#print axioms induced_visible_injective /- Requires Classical.choice -/
#check induced_visible_injective
end SemidirectGAK

/- GAK Plaintext Cardinality -/
namespace GAK
#print axioms selectsDistinctRightCosets_iff_injective_plainCoset
#check selectsDistinctRightCosets_iff_injective_plainCoset
#print axioms plaintextReversible_iff_injective_plainCoset
#check plaintextReversible_iff_injective_plainCoset
#print axioms plaintextReversible_iff_injective_visiblePlain
#check plaintextReversible_iff_injective_visiblePlain
#print axioms card_plaintext_le_card_ciphertext
#check card_plaintext_le_card_ciphertext
#print axioms card_plaintext_le_card_rightCosets
#check card_plaintext_le_card_rightCosets
#print axioms card_rightCosets_eq_card_ciphertext
#check card_rightCosets_eq_card_ciphertext
#print axioms card_plaintext_eq_card_rightCosets
#check card_plaintext_eq_card_rightCosets
#print axioms card_plaintext_eq_card_ciphertext
#check card_plaintext_eq_card_ciphertext
#print axioms card_plaintext_lt_card_ciphertext
#check card_plaintext_lt_card_ciphertext
end GAK

/- Representability / Equivalence -/
namespace Cipher
#print axioms RealizedBy.refl
#check RealizedBy.refl
#print axioms RealizedBy.trans
#check RealizedBy.trans
#print axioms StateSimulation.realizedBy
#check StateSimulation.realizedBy
end Cipher
namespace FixedReadoutXGAK
#print axioms rightCosetReadEquiv_apply_rightCoset /- Requires Classical.choice -/
#check rightCosetReadEquiv_apply_rightCoset
#print axioms stateCoordinate_afterPerm
#check stateCoordinate_afterPerm
#print axioms deckFromCoordinate_stateCoordinate
#check deckFromCoordinate_stateCoordinate
#print axioms stateCoordinate_deckFromCoordinate
#check stateCoordinate_deckFromCoordinate
#print axioms toGAK_label_rightCoset /- Requires Classical.choice -/
#check toGAK_label_rightCoset
#print axioms toGAK_output_stateCoordinate /- Requires Classical.choice -/
#check toGAK_output_stateCoordinate
#print axioms toGAK_step_stateCoordinate /- Requires Classical.choice -/
#check toGAK_step_stateCoordinate
#print axioms encrypt_toGAK /- Requires Classical.choice -/
#check encrypt_toGAK
#print axioms realizedBy_GAK /- Requires Classical.choice -/
#check realizedBy_GAK
#print axioms realizedBy_XGAK
#check realizedBy_XGAK
end FixedReadoutXGAK
namespace GAK
#print axioms realizedBy_fixedReadoutXGAK /- Requires Classical.choice -/
#check realizedBy_fixedReadoutXGAK
end GAK
namespace GCTAK
#print axioms realizedBy_GAK
#check realizedBy_GAK
end GCTAK
namespace Cipher
#print axioms HasGCTAKRepresentation.toHasGAKRepresentation
#check HasGCTAKRepresentation.toHasGAKRepresentation
#print axioms HasGAKRepresentation.toHasFixedReadoutXGAKRepresentation /- Requires Classical.choice -/
#check HasGAKRepresentation.toHasFixedReadoutXGAKRepresentation
#print axioms HasFixedReadoutXGAKRepresentation.toHasGAKRepresentation /- Requires Classical.choice -/
#check HasFixedReadoutXGAKRepresentation.toHasGAKRepresentation
#print axioms hasGAKRepresentation_iff_hasFixedReadoutXGAKRepresentation /- Requires Classical.choice -/
#check hasGAKRepresentation_iff_hasFixedReadoutXGAKRepresentation
#print axioms HasFixedReadoutXGAKRepresentation.toHasXGAKRepresentation
#check HasFixedReadoutXGAKRepresentation.toHasXGAKRepresentation
#print axioms HasGAKRepresentation.toHasXGAKRepresentation /- Requires Classical.choice -/
#check HasGAKRepresentation.toHasXGAKRepresentation
#print axioms coherentlyPerfectlyIsomorphic_of_realizedBy_XGAK
#check coherentlyPerfectlyIsomorphic_of_realizedBy_XGAK
#print axioms HasXGAKRepresentation.coherentlyPerfectlyIsomorphic
#check HasXGAKRepresentation.coherentlyPerfectlyIsomorphic
#print axioms hasXGAKRepresentation_of_coherentlyPerfectlyIsomorphic /- Requires Classical.choice -/
#check hasXGAKRepresentation_of_coherentlyPerfectlyIsomorphic
#print axioms hasXGAKRepresentation_iff_coherentlyPerfectlyIsomorphic /- Requires Classical.choice -/
#check hasXGAKRepresentation_iff_coherentlyPerfectlyIsomorphic
#print axioms HasXGAKRepresentation.perfectlyIsomorphic
#check HasXGAKRepresentation.perfectlyIsomorphic
end Cipher

/- Irreducibility -/
namespace ActionReduction
#print axioms kernel_eq_bot_iff_injective /- Requires Classical.choice -/
#check kernel_eq_bot_iff_injective
#print axioms quotient_update /- Requires Classical.choice -/
#check quotient_update
end ActionReduction
namespace GAKIrreducibility
#print axioms kernel_eq_normalCore /- Requires Classical.choice -/
#check kernel_eq_normalCore
#print axioms normalCore_eq_kernel /- Requires Classical.choice -/
#check normalCore_eq_kernel
#print axioms normalCore_eq_bot_iff_injective /- Requires Classical.choice -/
#check normalCore_eq_bot_iff_injective
#print axioms reduced_update /- Requires Classical.choice -/
#check reduced_update
end GAKIrreducibility
namespace XGAKIrreducibility
#print axioms observable_irreducible_iff /- Requires Classical.choice -/
#check observable_irreducible_iff
end XGAKIrreducibility

/- Hierarchy Strictness Examples -/
namespace Cipher
#print axioms behaviorDistinct_of_output_injective
#check behaviorDistinct_of_output_injective
#print axioms RealizedBy.stateMap_injective
#check RealizedBy.stateMap_injective
#print axioms RealizedBy.step_intertwines
#check RealizedBy.step_intertwines
#print axioms card_state_le_of_realizedBy
#check card_state_le_of_realizedBy
#print axioms not_hasGCTAKRepresentation_of_card_ciphertext_lt_state
#check not_hasGCTAKRepresentation_of_card_ciphertext_lt_state
end Cipher
namespace GCTAK
#print axioms regular_output
#check regular_output
#print axioms regular_step
#check regular_step
#print axioms regular_behaviorDistinct
#check regular_behaviorDistinct
#print axioms regular_plaintextReversible
#check regular_plaintextReversible
#print axioms isCyclic_of_regular_realizedBy_CTAK
#check isCyclic_of_regular_realizedBy_CTAK
#print axioms regular_not_hasCTAKRepresentation
#check regular_not_hasCTAKRepresentation
end GCTAK
namespace KleinFourStrictness
#print axioms hasGCTAKRepresentation
#check hasGCTAKRepresentation
#print axioms not_hasCTAKRepresentation
#check not_hasCTAKRepresentation
#print axioms witness
#check witness
end KleinFourStrictness
namespace S3GAKStrictness
#print axioms cipher_output
#check cipher_output
#print axioms plaintextReversible
#check plaintextReversible
#print axioms behaviorDistinct
#check behaviorDistinct
#print axioms card_ciphertext_lt_state
#check card_ciphertext_lt_state
#print axioms hasGAKRepresentation
#check hasGAKRepresentation
#print axioms not_hasGCTAKRepresentation
#check not_hasGCTAKRepresentation
#print axioms witness
#check witness
end S3GAKStrictness
namespace XGAK
#print axioms progressiveAlphabet_output
#check progressiveAlphabet_output
#print axioms progressiveAlphabet_step
#check progressiveAlphabet_step
#print axioms progressiveAlphabet_plaintextReversible
#check progressiveAlphabet_plaintextReversible
#print axioms progressiveAlphabet_not_hasGAKRepresentation
#check progressiveAlphabet_not_hasGAKRepresentation
end XGAK
namespace ProgressiveAlphabetStrictness
#print axioms hasXGAKRepresentation
#check hasXGAKRepresentation
#print axioms not_hasGAKRepresentation
#check not_hasGAKRepresentation
#print axioms witness
#check witness
end ProgressiveAlphabetStrictness
namespace PerfectNotCoherent
#print axioms swapXY_x
#check swapXY_x
#print axioms swapXY_y
#check swapXY_y
#print axioms swapXY_z
#check swapXY_z
#print axioms runState_bPath
#check runState_bPath
#print axioms stronglyConnected
#check stronglyConnected
#print axioms visible_merge
#check visible_merge
#print axioms not_stateTransitionReversible
#check not_stateTransitionReversible
#print axioms Opposite.step
#check Opposite.step
#print axioms output_eq_swapXY_of_opposite
#check output_eq_swapXY_of_opposite
#print axioms encrypt_eq_map_swapXY_of_opposite
#check encrypt_eq_map_swapXY_of_opposite
#print axioms step_a_eq_of_output_a_eq
#check step_a_eq_of_output_a_eq
#print axioms step_a_opposite_of_output_a_ne
#check step_a_opposite_of_output_a_ne
#print axioms output_a_eq_swapXY_of_ne
#check output_a_eq_swapXY_of_ne
#print axioms encrypt_eq_or_map_swapXY
#check encrypt_eq_or_map_swapXY
#print axioms perfectlyIsomorphic
#check perfectlyIsomorphic
#print axioms no_coherent_permutation_s0_s3
#check no_coherent_permutation_s0_s3
#print axioms not_coherentlyPerfectlyIsomorphic
#check not_coherentlyPerfectlyIsomorphic
#print axioms witness
#check witness
end PerfectNotCoherent

/- GCTAK -/

namespace GCTAK
#print axioms trivialRightCosetEquiv_apply
#check trivialRightCosetEquiv_apply
#print axioms toGAK_output
#check toGAK_output
#print axioms toGAK_step
#check toGAK_step
#print axioms toGAK_toCipher
#check toGAK_toCipher
#print axioms encrypt_toGAK
#check encrypt_toGAK
#print axioms coherentlyPerfectlyIsomorphic
#check coherentlyPerfectlyIsomorphic
#print axioms perfectlyIsomorphic
#check perfectlyIsomorphic
#print axioms selectsDistinctRightCosets_trivialSubgroup_iff_injective
#check selectsDistinctRightCosets_trivialSubgroup_iff_injective
#print axioms plaintextReversible_iff
#check plaintextReversible_iff
end GCTAK

/- CTAK -/

namespace CTAK
#print axioms toGAK_toCipher
#check toGAK_toCipher
#print axioms encrypt_toGAK
#check encrypt_toGAK
#print axioms coherentlyPerfectlyIsomorphic
#check coherentlyPerfectlyIsomorphic
#print axioms perfectlyIsomorphic
#check perfectlyIsomorphic
#print axioms plaintextReversible_iff
#check plaintextReversible_iff
end CTAK

/- Labeled XGAK (needs a new name...) -/

namespace LabeledXGAK
#print axioms readTrace_nil
#check readTrace_nil
#print axioms readTrace_cons
#check readTrace_cons
#print axioms encrypt_eq_readTrace
#check encrypt_eq_readTrace
#print axioms stateTransitionReversible
#check stateTransitionReversible
#print axioms deckRelated_step
#check deckRelated_step
#print axioms encrypt_related
#check encrypt_related
#print axioms coherentlyPerfectlyIsomorphic_of_pairwise_deckRelated
#check coherentlyPerfectlyIsomorphic_of_pairwise_deckRelated
#print axioms perfectlyIsomorphic_of_pairwise_deckRelated
#check perfectlyIsomorphic_of_pairwise_deckRelated
#print axioms tracewisePerfectlyIsomorphic_iff
#check tracewisePerfectlyIsomorphic_iff
#print axioms tracewiseCoherentlyPerfectlyIsomorphic_iff
#check tracewiseCoherentlyPerfectlyIsomorphic_iff
#print axioms encrypt_related_of_observableDeckRelated
#check encrypt_related_of_observableDeckRelated
#print axioms coherentlyPerfectlyIsomorphic_of_pairwise_observableDeckRelated
#check coherentlyPerfectlyIsomorphic_of_pairwise_observableDeckRelated
#print axioms coherentlyPerfectlyIsomorphic_iff_pairwise_observableDeckRelated
#check coherentlyPerfectlyIsomorphic_iff_pairwise_observableDeckRelated
#print axioms plaintextReversible_iff_pairwise /- Requires Classical.choice -/
#check plaintextReversible_iff_pairwise
#print axioms plaintextReversible_of_injective_read_of_injective_label
#check plaintextReversible_of_injective_read_of_injective_label
#print axioms read_injective_of_plaintextReversible
#check read_injective_of_plaintextReversible
#print axioms label_injective_of_plaintextReversible_of_surjective_read
#check label_injective_of_plaintextReversible_of_surjective_read
#print axioms plaintextReversible_iff_of_surjective_read
#check plaintextReversible_iff_of_surjective_read
end LabeledXGAK

namespace XGAK
#print axioms toLabeledXGAK_toCipher
#check toLabeledXGAK_toCipher
#print axioms toLabeledXGAK_coherentlyPerfectlyIsomorphic
#check toLabeledXGAK_coherentlyPerfectlyIsomorphic
#print axioms toLabeledXGAK_perfectlyIsomorphic
#check toLabeledXGAK_perfectlyIsomorphic
end XGAK

namespace RestrictedLabeledXGAK
#print axioms toCipher_output
#check toCipher_output
#print axioms toCipher_step_val
#check toCipher_step_val
#print axioms encrypt_eq_setting
#check encrypt_eq_setting
#print axioms tracewisePerfectlyIsomorphic_iff
#check tracewisePerfectlyIsomorphic_iff
#print axioms tracewiseCoherentlyPerfectlyIsomorphic_iff
#check tracewiseCoherentlyPerfectlyIsomorphic_iff
#print axioms coherentlyPerfectlyIsomorphic_of_pairwise_observableDeckRelated
#check coherentlyPerfectlyIsomorphic_of_pairwise_observableDeckRelated
#print axioms plaintextReversible_iff_pairwise /- Requires Classical.choice -/
#check plaintextReversible_iff_pairwise
end RestrictedLabeledXGAK



/- Chaining Graph -/

namespace ChainingGraph
#print axioms run_nil
#check run_nil
#print axioms run_cons
#check run_cons
#print axioms trace_nil
#check trace_nil
#print axioms trace_cons
#check trace_cons
#print axioms run_append
#check run_append
#print axioms trace_append
#check trace_append
end ChainingGraph
namespace Cipher
#print axioms toChainingGraph_target
#check toChainingGraph_target
#print axioms toChainingGraph_label
#check toChainingGraph_label
#print axioms toChainingGraph_run
#check toChainingGraph_run
#print axioms toChainingGraph_trace
#check toChainingGraph_trace
end Cipher
namespace GCTAK
#print axioms toChainingGraph_eq_cayley
#check toChainingGraph_eq_cayley
#print axioms wordElement_nil
#check wordElement_nil
#print axioms wordElement_cons
#check wordElement_cons
#print axioms run_eq_wordElement_mul
#check run_eq_wordElement_mul
#print axioms wordElement_mem_generatedPlainSubgroup
#check wordElement_mem_generatedPlainSubgroup
end GCTAK
namespace CTAK
#print axioms toChainingGraph_eq_cayley
#check toChainingGraph_eq_cayley
end CTAK
namespace GAK
#print axioms schreierChainingGraph_target_rightCoset
#check schreierChainingGraph_target_rightCoset
#print axioms schreierChainingGraph_label_rightCoset
#check schreierChainingGraph_label_rightCoset
#print axioms completeSchreierChainingGraph_transitive
#check completeSchreierChainingGraph_transitive
#print axioms trivialSchreier_target_equiv
#check trivialSchreier_target_equiv
end GAK
namespace XGAK
#print axioms sameChainingComponent_refl
#check sameChainingComponent_refl
#print axioms sameChainingComponent_symm
#check sameChainingComponent_symm
#print axioms sameChainingComponent_trans
#check sameChainingComponent_trans
#print axioms chainingDisconnected_iff_not_connected
#check chainingDisconnected_iff_not_connected
#print axioms chainingConnected_iff_isPretransitive
#check chainingConnected_iff_isPretransitive
end XGAK

/- Ciphertext Chaining -/

#print axioms candidateIsomorph_iff_exists_perm
#check candidateIsomorph_iff_exists_perm
#print axioms isomorphWitness_refl
#check isomorphWitness_refl
#print axioms IsomorphWitness.symm
#check IsomorphWitness.symm
#print axioms IsomorphWitness.trans
#check IsomorphWitness.trans
namespace PermutationChainingEdge
#print axioms validFor_refl
#check validFor_refl
#print axioms ValidFor.reverse
#check ValidFor.reverse
#print axioms ValidFor.comp
#check ValidFor.comp
#print axioms candidateIsomorph_of_validFor
#check candidateIsomorph_of_validFor
#print axioms exists_validEdge_of_candidateIsomorph
#check exists_validEdge_of_candidateIsomorph
end PermutationChainingEdge

/- Chaining Graph Examples -/
namespace RootedLeftCayleyEquiv
#print axioms vertexEquiv_eq_colourEquiv
#check vertexEquiv_eq_colourEquiv
end RootedLeftCayleyEquiv
#print axioms isCyclic_of_mulEquiv
#check isCyclic_of_mulEquiv
#print axioms no_rootedLeftCayleyEquiv_kleinFour_cyclic
#check no_rootedLeftCayleyEquiv_kleinFour_cyclic
#print axioms kleinFour_colour_twice_returns
#check kleinFour_colour_twice_returns


/- Nonassociative -/
namespace LeftInverseLoopData
#print axioms mul_leftMul_symm
#check mul_leftMul_symm
#print axioms product_fixed
#check product_fixed
#print axioms fixedPointUniform_implies_associates
#check fixedPointUniform_implies_associates
#print axioms nonassociative_breaks_fixedPointUniform
#check nonassociative_breaks_fixedPointUniform
#print axioms endpoints_eq_iff_of_map_eq
#check endpoints_eq_iff_of_map_eq
#print axioms perfectlyIsomorphic_implies_fixedPointUniform
#check perfectlyIsomorphic_implies_fixedPointUniform
#print axioms nonassociative_breaks_perfectIsomorphism
#check nonassociative_breaks_perfectIsomorphism
end LeftInverseLoopData

namespace Cipher
/- Coalescence -/
#print axioms perm_fixes_of_list_eq_map
#check perm_fixes_of_list_eq_map
#print axioms output_eq_of_step_eq_of_futureActive_left
#check output_eq_of_step_eq_of_futureActive_left
#print axioms output_eq_of_step_eq_of_futureActive_right
#check output_eq_of_step_eq_of_futureActive_right
#print axioms outputs_inactive_of_visible_merge
#check outputs_inactive_of_visible_merge
#print axioms map_swap_eq_self_of_not_mem
#check map_swap_eq_self_of_not_mem
#print axioms encrypt_cons_equiv_of_step_eq_perfectlyIsomorphic
#check encrypt_cons_equiv_of_step_eq_perfectlyIsomorphic

/- Eventual Coherence -/
#print axioms determinesPerm_of_forall_mem
#check determinesPerm_of_forall_mem
#print axioms CoherentPair.step
#check CoherentPair.step
#print axioms CoherentPair.runState
#check CoherentPair.runState
#print axioms coherentPair_after_determiningPrefix
#check coherentPair_after_determiningPrefix
#print axioms coherentPair_of_repeated_prefixes
#check coherentPair_of_repeated_prefixes
#print axioms eventuallyCoherent_of_perfect_of_pairCyclesAreDetermining
#check eventuallyCoherent_of_perfect_of_pairCyclesAreDetermining
end Cipher

/- TransformationXGAK -/
namespace TransformationXGAK
#print axioms update_apply
#check update_apply
#print axioms toCipher_output
#check toCipher_output
#print axioms toCipher_step_val
#check toCipher_step_val
#print axioms readTrace_nil
#check readTrace_nil
#print axioms readTrace_cons
#check readTrace_cons
#print axioms encrypt_eq_readTrace
#check encrypt_eq_readTrace
#print axioms tracewisePerfectlyIsomorphic_iff
#check tracewisePerfectlyIsomorphic_iff
#print axioms tracewiseCoherentlyPerfectlyIsomorphic_iff
#check tracewiseCoherentlyPerfectlyIsomorphic_iff
#print axioms plaintextReversible_iff
#check plaintextReversible_iff
#print axioms plaintextReversible_iff_pairwise /- Requires Classical.choice -/
#check plaintextReversible_iff_pairwise
#print axioms plaintextReversible_of_injective_read_of_injective_states
#check plaintextReversible_of_injective_read_of_injective_states
#print axioms read_injective_of_plaintextReversible /- Requires Classical.choice -/
#check read_injective_of_plaintextReversible
end TransformationXGAK

namespace PerfectTransformationXGAK
#print axioms perfectlyIsomorphic
#check perfectlyIsomorphic
#print axioms plaintextReversible_iff
#check plaintextReversible_iff
end PerfectTransformationXGAK

namespace Cipher
#print axioms canonicalTransformation_output /- Requires Classical.choice -/
#check canonicalTransformation_output
#print axioms canonicalTransformation_step /- Requires Classical.choice -/
#check canonicalTransformation_step
#print axioms canonicalTransformation_encrypt /- Requires Classical.choice -/
#check canonicalTransformation_encrypt
#print axioms canonicalTransformation_perfectlyIsomorphic_iff /- Requires Classical.choice -/
#check canonicalTransformation_perfectlyIsomorphic_iff
#print axioms canonicalTransformation_plaintextReversible_iff /- Requires Classical.choice -/
#check canonicalTransformation_plaintextReversible_iff
#print axioms canonicalPerfectTransformation_encrypt /- Requires Classical.choice -/
#check canonicalPerfectTransformation_encrypt
#print axioms canonicalPerfectTransformation_plaintextReversible_iff /- Requires Classical.choice -/
#check canonicalPerfectTransformation_plaintextReversible_iff
end Cipher

/- CollisionTemplateTransformationXGAK -/

#print axioms sameEqualityPattern_map_equiv
#check sameEqualityPattern_map_equiv
#print axioms transformationSubstitutionEquivalent_iff_sameEqualityPattern
#check transformationSubstitutionEquivalent_iff_sameEqualityPattern

namespace TransformationXGAK
#print axioms coobservable_transform
#check coobservable_transform
#print axioms observableCollisionUniform_of_perfectlyIsomorphic
#check observableCollisionUniform_of_perfectlyIsomorphic
#print axioms tracewisePerfectlyIsomorphic_of_observableCollisionUniform /- Requires Classical.choice -/
#check tracewisePerfectlyIsomorphic_of_observableCollisionUniform
#print axioms observableCollisionUniform_iff_perfectlyIsomorphic /- Requires Classical.choice -/
#check observableCollisionUniform_iff_perfectlyIsomorphic
#print axioms compatibleWithTemplate_self
#check compatibleWithTemplate_self
#print axioms CompatibleWithTemplate.update
#check CompatibleWithTemplate.update
#print axioms compatibleWithTemplate_of_observableCollisionUniform
#check compatibleWithTemplate_of_observableCollisionUniform
#print axioms collisionPatternInvariant_of_observableCollisionUniform
#check collisionPatternInvariant_of_observableCollisionUniform
#print axioms exists_collisionTemplate_of_perfectlyIsomorphic /- Requires Classical.choice -/
#check exists_collisionTemplate_of_perfectlyIsomorphic
#print axioms maximalCompatible_readTrace
#check maximalCompatible_readTrace
#print axioms maximalCompatible_observableCollisionUniform
#check maximalCompatible_observableCollisionUniform
#print axioms maximalCompatible_perfectlyIsomorphic /- Requires Classical.choice -/
#check maximalCompatible_perfectlyIsomorphic

namespace CollisionTemplateTransformationXGAK
#print axioms observableCollisionUniform
#check observableCollisionUniform
#print axioms perfectlyIsomorphic /- Requires Classical.choice -/
#check perfectlyIsomorphic
#print axioms plaintextReversible_of_templateRead_injective /- Requires Classical.choice -/
#check plaintextReversible_of_templateRead_injective
end CollisionTemplateTransformationXGAK

#print axioms maximalCompatible_plaintextReversible_iff /- Requires Classical.choice -/
#check maximalCompatible_plaintextReversible_iff
#print axioms observableRenamingUniform_iff_coherentlyPerfectlyIsomorphic
#check observableRenamingUniform_iff_coherentlyPerfectlyIsomorphic
end TransformationXGAK

namespace PerfectTransformationXGAK
#print axioms observableCollisionUniform /- Requires Classical.choice -/
#check observableCollisionUniform
end PerfectTransformationXGAK

/- Perfect Collision Template Equivalence -/
namespace TransformationXGAK
#print axioms hasCollisionTemplate_iff_perfectlyIsomorphic /- Requires Classical.choice -/
#check hasCollisionTemplate_iff_perfectlyIsomorphic
#print axioms hasCollisionTemplate_iff_tracewisePerfectlyIsomorphic /- Requires Classical.choice -/
#check hasCollisionTemplate_iff_tracewisePerfectlyIsomorphic
namespace CollisionTemplateTransformationXGAK
#print axioms toPerfectTransformationXGAK_setting /- Requires Classical.choice -/
#check toPerfectTransformationXGAK_setting
#print axioms toPerfectTransformationXGAK_toCipher /- Requires Classical.choice -/
#check toPerfectTransformationXGAK_toCipher
end CollisionTemplateTransformationXGAK
end TransformationXGAK
namespace PerfectTransformationXGAK
#print axioms ext_setting
#check ext_setting
#print axioms toCollisionTemplateTransformationXGAK_setting /- Requires Classical.choice -/
#check toCollisionTemplateTransformationXGAK_setting
#print axioms toCollisionTemplateTransformationXGAK_toCipher /- Requires Classical.choice -/
#check toCollisionTemplateTransformationXGAK_toCipher
#print axioms toPerfect_toCollisionTemplate /- Requires Classical.choice -/
#check toPerfect_toCollisionTemplate
end PerfectTransformationXGAK
namespace TransformationXGAK
namespace CollisionTemplateTransformationXGAK
#print axioms sameSetting_refl
#check sameSetting_refl
#print axioms sameSetting_symm
#check sameSetting_symm
#print axioms sameSetting_trans
#check sameSetting_trans
#print axioms quotientToPerfect_perfectToQuotient /- Requires Classical.choice -/
#check quotientToPerfect_perfectToQuotient
#print axioms perfectToQuotient_quotientToPerfect /- Requires Classical.choice -/
#check perfectToQuotient_quotientToPerfect
#print axioms toPerfectTransformationXGAK_surjective /- Requires Classical.choice -/
#check toPerfectTransformationXGAK_surjective
#print axioms nonempty_collisionTemplate_iff_nonempty_perfect /- Requires Classical.choice -/
#check nonempty_collisionTemplate_iff_nonempty_perfect
end CollisionTemplateTransformationXGAK
end TransformationXGAK

/- Prefix Cycles -/

namespace Cipher
#print axioms wordPower_zero
#check wordPower_zero
#print axioms wordPower_succ
#check wordPower_succ
#print axioms runState_wordPower_of_return
#check runState_wordPower_of_return
#print axioms le_length_wordPower
#check le_length_wordPower
#print axioms noNoncoherentPairCycles_iff /- Requires Classical.choice -/
#check noNoncoherentPairCycles_iff
#print axioms noNoncoherentPairCycles_of_eventuallyCoherent
#check noNoncoherentPairCycles_of_eventuallyCoherent
#print axioms eventuallyCoherent_of_noNoncoherentPairCycles /- Requires Classical.choice -/
#check eventuallyCoherent_of_noNoncoherentPairCycles
#print axioms eventuallyCoherent_iff_noNoncoherentPairCycles /- Requires Classical.choice -/
#check eventuallyCoherent_iff_noNoncoherentPairCycles
#print axioms incoherenceConfinedToFinitePrefix_iff_noNoncoherentPairCycles /- Requires Classical.choice -/
#check incoherenceConfinedToFinitePrefix_iff_noNoncoherentPairCycles
#print axioms eventuallyCoherent_iff_prefixFiberCoherent
#check eventuallyCoherent_iff_prefixFiberCoherent
#print axioms prefixFibersCoherent_of_noNoncoherentPairCycles /- Requires Classical.choice -/
#check prefixFibersCoherent_of_noNoncoherentPairCycles
#print axioms prefixConeState_step
#check prefixConeState_step
#print axioms prefixConeCipher_encrypt
#check prefixConeCipher_encrypt
#print axioms prefixConeCoherent_iff
#check prefixConeCoherent_iff
#print axioms prefixCone_hasXGAKRepresentation_iff /- Requires Classical.choice -/
#check prefixCone_hasXGAKRepresentation_iff
#print axioms prefixIndexedXGAKAfter_iff_prefixConesCoherent /- Requires Classical.choice -/
#check prefixIndexedXGAKAfter_iff_prefixConesCoherent
#print axioms exists_prefixIndexedXGAKAfter_iff /- Requires Classical.choice -/
#check exists_prefixIndexedXGAKAfter_iff
#print axioms PairPrefixEquivalent.append_right
#check PairPrefixEquivalent.append_right
#print axioms pairPrefixEquivalent_append_reset
#check pairPrefixEquivalent_append_reset
#print axioms pairPrefixEquivalent_append_resetPower
#check pairPrefixEquivalent_append_resetPower
#print axioms pairPrefixQuotient_mk_append_resetPower
#check pairPrefixQuotient_mk_append_resetPower
#print axioms noncoherentPairCycle_gives_reset_modulus
#check noncoherentPairCycle_gives_reset_modulus
#print axioms coherentPair_of_pairJointlyRealizedByXGAK
#check coherentPair_of_pairJointlyRealizedByXGAK
#print axioms not_pairJointlyRealizedByXGAK_of_not_coherentPair
#check not_pairJointlyRealizedByXGAK_of_not_coherentPair
#print axioms prefixConeState_append_reset
#check prefixConeState_append_reset
#print axioms prefixConeCipher_encrypt_append_reset
#check prefixConeCipher_encrypt_append_reset
#print axioms prefixConeCoherent_append_reset_iff
#check prefixConeCoherent_append_reset_iff
#print axioms prefixCone_hasXGAK_append_reset_iff /- Requires Classical.choice -/
#check prefixCone_hasXGAK_append_reset_iff
end Cipher

/- Prefix Cone Graph -/

namespace Cipher
#print axioms fiberCode_injective
#check fiberCode_injective
#print axioms mem_prefixFiberStates /- Requires Classical.choice -/
#check mem_prefixFiberStates
#print axioms mem_advanceFiber /- Requires Classical.choice -/
#check mem_advanceFiber
#print axioms advanceFiber_append /- Requires Classical.choice -/
#check advanceFiber_append
#print axioms prefixFiberStates_append /- Requires Classical.choice -/
#check prefixFiberStates_append
#print axioms prefixFiberStates_append_singleton /- Requires Classical.choice -/
#check prefixFiberStates_append_singleton
#print axioms reachablePrefixFibers_finite /- Requires Classical.choice -/
#check reachablePrefixFibers_finite
#print axioms PrefixFiberEquivalent.append_right /- Requires Classical.choice -/
#check PrefixFiberEquivalent.append_right
#print axioms prefixFiberClassMap_injective /- Requires Classical.choice -/
#check prefixFiberClassMap_injective
#print axioms range_prefixFiberClassMap /- Requires Classical.choice -/
#check range_prefixFiberClassMap
#print axioms fiberFutureClosure_advance_subset /- Requires Classical.choice -/
#check fiberFutureClosure_advance_subset
#print axioms GoodConeFiber.mono
#check GoodConeFiber.mono
#print axioms GoodConeFiber.advance /- Requires Classical.choice -/
#check GoodConeFiber.advance
#print axioms prefixConeCoherent_iff_goodConeFiber /- Requires Classical.choice -/
#check prefixConeCoherent_iff_goodConeFiber
#print axioms prefixCone_hasXGAKRepresentation_iff_goodConeFiber /- Requires Classical.choice -/
#check prefixCone_hasXGAKRepresentation_iff_goodConeFiber
#print axioms prefixConeCoherent_append /- Requires Classical.choice -/
#check prefixConeCoherent_append
#print axioms PrefixFiberEquivalent.toPrefixConeEquivalent /- Requires Classical.choice -/
#check PrefixFiberEquivalent.toPrefixConeEquivalent
#print axioms prefixConeCoherent_iff_of_prefixConeEquivalent /- Requires Classical.choice -/
#check prefixConeCoherent_iff_of_prefixConeEquivalent
#print axioms noBadConeCycles_iff /- Requires Classical.choice -/
#check noBadConeCycles_iff
#print axioms advanceFiber_wordPower_of_reset /- Requires Classical.choice -/
#check advanceFiber_wordPower_of_reset
#print axioms prefixFiberEquivalent_append_resetPower /- Requires Classical.choice -/
#check prefixFiberEquivalent_append_resetPower
#print axioms badConeCycle_gives_recurrentPrefixClass /- Requires Classical.choice -/
#check badConeCycle_gives_recurrentPrefixClass
#print axioms prefixConesEventuallyCoherent_of_noBadConeCycles /- Requires Classical.choice -/
#check prefixConesEventuallyCoherent_of_noBadConeCycles
#print axioms noBadConeCycles_of_prefixConesEventuallyCoherent /- Requires Classical.choice -/
#check noBadConeCycles_of_prefixConesEventuallyCoherent
#print axioms prefixConesEventuallyCoherent_iff_noBadConeCycles /- Requires Classical.choice -/
#check prefixConesEventuallyCoherent_iff_noBadConeCycles
#print axioms eventuallyPrefixIndexedXGAK_iff_noBadConeCycles /- Requires Classical.choice -/
#check eventuallyPrefixIndexedXGAK_iff_noBadConeCycles
end Cipher



end IsomorphicCipher
