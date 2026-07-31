import IsomorphicCipher.XGAK.XGAK

set_option autoImplicit false

universe uP uC uS

namespace IsomorphicCipher
namespace Cipher

variable {P : Type uP} {C : Type uC} {S : Type uS}

/-- A deck permutation `D` represents state `s` relative to reference state
`s₀` when applying `D` symbolwise to every reference ciphertext gives exactly
the ciphertext from `s`. -/
def Represents (M : Cipher P C S) (s₀ : S)
    (D : Equiv.Perm C) (s : S) : Prop :=
  ∀ w, M.encrypt s w = (M.encrypt s₀ w).map D

/-- Chosen coherent deck coordinates relative to a reference state. -/
structure CoherentCoordinates (M : Cipher P C S) (s₀ : S) where
  deck : S → Equiv.Perm C
  deck_ref : deck s₀ = Equiv.refl C
  represents : ∀ s, M.Represents s₀ (deck s) s

/-- Coherent perfect isomorphism supplies deck coordinates for every state. -/
noncomputable def coherentCoordinates
    (M : Cipher P C S) (s₀ : S)
    (h : M.CoherentlyPerfectlyIsomorphic) :
    CoherentCoordinates M s₀ := by
  classical
  let deck : S → Equiv.Perm C := fun s =>
    if s = s₀ then Equiv.refl C
    else Classical.choose (h s₀ s)
  refine
    { deck := deck
      deck_ref := ?_
      represents := ?_ }
  · simp [deck]
  · intro s
    by_cases hs : s = s₀
    · subst s
      intro w
      simp [deck]
    · have hspec := Classical.choose_spec (h s₀ s)
      simpa [Represents, deck, hs] using hspec

namespace CoherentCoordinates

variable {M : Cipher P C S} {s₀ : S}

/-- The canonical output-first XGAK obtained from coherent coordinates. -/
def toXGAK (R : CoherentCoordinates M s₀) : XGAK P C C where
  read a := M.output s₀ a
  perm a := R.deck (M.step s₀ a)

/-- A representing deck emits the same next symbol as its represented state. -/
lemma output_eq
    (R : CoherentCoordinates M s₀)
    {D : Equiv.Perm C} {s : S}
    (hD : M.Represents s₀ D s) (a : P) :
    D ((R.toXGAK).read a) = M.output s a := by
  have h := hD [a]
  simpa [toXGAK] using h.symm

/-- After one plaintext symbol, the XGAK-updated deck represents the original
cipher's updated state. -/
lemma step_represents
    (R : CoherentCoordinates M s₀)
    {D : Equiv.Perm C} {s : S}
    (hD : M.Represents s₀ D s) (a : P) :
    M.Represents s₀ (((R.toXGAK).perm a).trans D) (M.step s a) := by
  intro w
  have hfull := hD (a :: w)
  have htail := congrArg List.tail hfull
  simp only [Cipher.encrypt_cons, List.map_cons, List.tail_cons] at htail
  rw [R.represents (M.step s₀ a) w] at htail
  simpa [toXGAK, List.map_map, Function.comp_def] using htail

/-- Simulation from any deck that represents an original state. -/
theorem encrypt_eq_of_represents
    (R : CoherentCoordinates M s₀)
    {D : Equiv.Perm C} {s : S}
    (hD : M.Represents s₀ D s) :
    ∀ w, (R.toXGAK).toCipher.encrypt D w = M.encrypt s w := by
  intro w
  induction w generalizing D s with
  | nil => rfl
  | cons a w ih =>
      simp only [Cipher.encrypt_cons, XGAK.toCipher]
      rw [R.output_eq hD a]
      congr 1
      exact ih (R.step_represents hD a)

end CoherentCoordinates

/-- Every state of a coherently perfectly isomorphic cipher has a behaviorally
identical initial deck in one common XGAK setting. -/
theorem coherent_has_XGAK_realization
    (M : Cipher P C S) (s₀ : S)
    (h : M.CoherentlyPerfectlyIsomorphic) :
    ∃ K : XGAK P C C, ∃ initialDeck : S → Equiv.Perm C,
      ∀ s w, K.toCipher.encrypt (initialDeck s) w = M.encrypt s w := by
  let R := coherentCoordinates M s₀ h
  refine ⟨R.toXGAK, R.deck, ?_⟩
  intro s w
  exact R.encrypt_eq_of_represents (R.represents s) w

/-- If the original cipher is plaintext reversible, the readout map in the
canonical XGAK realization is injective. -/
theorem coherent_realization_read_injective
    (M : Cipher P C S) (s₀ : S)
    (hrev : M.PlaintextReversible)
    (hcoh : M.CoherentlyPerfectlyIsomorphic) :
    Function.Injective (coherentCoordinates M s₀ hcoh).toXGAK.read := by
  exact hrev s₀

end Cipher
end IsomorphicCipher
