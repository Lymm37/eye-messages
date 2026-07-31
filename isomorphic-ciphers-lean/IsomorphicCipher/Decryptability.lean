import IsomorphicCipher.Core
import Mathlib.Data.FinEnum

set_option autoImplicit false

universe uP uC uS

namespace IsomorphicCipher
namespace Cipher

variable
  {P : Type uP}
  {C : Type uC}
  {S : Type uS}

/-!
# Finite stepwise decryption

A ciphertext word need not be valid from every initial state. Decryption
therefore returns `none` as soon as the current ciphertext symbol cannot be
produced by any plaintext symbol at the current state.

For executable decryption, the alphabets use `FinEnum`. This is the
computational counterpart of finiteness: it provides an explicit enumeration
of every symbol and decidable equality.
-/

/-- A ciphertext symbol is valid at state `s` when some plaintext symbol
produces it there. -/
def ValidCipherSymbolAt
    (M : Cipher P C S)
    (s : S)
    (c : C) : Prop :=
  ∃ a : P,
    M.output s a = c

/-- A ciphertext word is valid from initial state `s` when it is the
encryption of some plaintext word. -/
def ValidCiphertextFrom
    (M : Cipher P C S)
    (s : S)
    (c : List C) : Prop :=
  ∃ w : List P,
    M.encrypt s w = c

/-- For every initial state, encryption is injective on plaintext
words. Equivalently, every valid ciphertext has at most one plaintext
preimage. -/
def Decryptable
    (M : Cipher P C S) : Prop :=
  ∀ s : S,
    Function.Injective (M.encrypt s)

/-! ## Decryptability and plaintext reversibility -/

/-- Plaintext reversibility makes encryption injective on words. -/
theorem decryptable_of_plaintextReversible
    (M : Cipher P C S)
    (h : M.PlaintextReversible) :
    M.Decryptable := by
  intro s u v huv

  induction u generalizing s v with
  | nil =>
      cases v with
      | nil =>
          rfl

      | cons b v =>
          change
            [] =
              M.output s b ::
                M.encrypt (M.step s b) v
            at huv

          cases huv

  | cons a u ih =>
      cases v with
      | nil =>
          change
            M.output s a ::
                M.encrypt (M.step s a) u =
              []
            at huv

          cases huv

      | cons b v =>
          change
            M.output s a ::
                M.encrypt (M.step s a) u =
              M.output s b ::
                M.encrypt (M.step s b) v
            at huv

          have hab :
              a = b :=
            h s
              (List.cons.inj huv).1

          subst b

          have htail :
              M.encrypt (M.step s a) u =
                M.encrypt (M.step s a) v :=
            (List.cons.inj huv).2

          have huvPlain :
              u = v :=
            ih
              (s := M.step s a)
              (v := v)
              htail

          rw [huvPlain]

/-- Word-level decryptability implies injectivity of each one-symbol output
map. -/
theorem plaintextReversible_of_decryptable
    (M : Cipher P C S)
    (h : M.Decryptable) :
    M.PlaintextReversible := by
  intro s a b hab

  have hwords :
      M.encrypt s [a] =
        M.encrypt s [b] := by
    change
      M.output s a :: [] =
        M.output s b :: []

    rw [hab]

  have hlists :
      [a] = [b] :=
    h s hwords

  exact
    (List.cons.inj hlists).1

/-- Known-state decryptability is exactly plaintext reversibility. -/
theorem decryptable_iff_plaintextReversible
    (M : Cipher P C S) :
    M.Decryptable ↔
      M.PlaintextReversible := by
  constructor

  · exact
      plaintextReversible_of_decryptable M

  · exact
      decryptable_of_plaintextReversible M

/-- Injectivity stated as uniqueness conditional on ciphertext validity. -/
theorem decryptable_iff_unique_valid_plaintext
    (M : Cipher P C S) :
    M.Decryptable ↔
      ∀ (s : S) (c : List C)
        (u v : List P),
        M.encrypt s u = c →
        M.encrypt s v = c →
        u = v := by
  constructor

  · intro h s c u v hu hv

    exact
      h s
        (hu.trans hv.symm)

  · intro h s u v huv

    exact
      h s
        (M.encrypt s u)
        u v
        rfl
        huv.symm

/-- Every valid ciphertext has exactly one plaintext precisely when encryption
is injective. -/
theorem decryptable_iff_existsUnique_of_valid
    (M : Cipher P C S) :
    M.Decryptable ↔
      ∀ (s : S) (c : List C),
        M.ValidCiphertextFrom s c →
          ∃! w : List P,
            M.encrypt s w = c := by
  constructor

  · intro h s c hc

    rcases hc with
      ⟨w, hw⟩

    refine
      ⟨w, hw, ?_⟩

    intro v hv

    exact
      h s
        (hv.trans hw.symm)

  · intro h s u v huv

    have hc :
        M.ValidCiphertextFrom s
          (M.encrypt s u) :=
      ⟨u, rfl⟩

    rcases
        h s (M.encrypt s u) hc
      with
      ⟨w, hw, hwUnique⟩

    have hu :
        u = w :=
      hwUnique u rfl

    have hv :
        v = w :=
      hwUnique v huv.symm

    exact
      hu.trans hv.symm

/-- At a plaintext-reversible state, every valid ciphertext symbol has a
unique plaintext preimage. -/
theorem existsUnique_plaintextSymbol_of_valid
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S)
    (c : C)
    (hc : M.ValidCipherSymbolAt s c) :
    ∃! a : P,
      M.output s a = c := by
  rcases hc with
    ⟨a, ha⟩

  refine
    ⟨a, ha, ?_⟩

  intro b hb

  apply h s

  exact
    hb.trans ha.symm

/-! ## Searching a finite plaintext alphabet -/

/-- Search an explicit plaintext-symbol list for the first symbol whose
current output is `c`. -/
def searchOutput
    [DecidableEq C]
    (M : Cipher P C S)
    (s : S)
    (c : C) :
    List P → Option P
  | [] =>
      none

  | a :: rest =>
      if M.output s a = c
      then
        some a
      else
        M.searchOutput s c rest

/-- Every successful finite search result really produces the requested
ciphertext symbol. -/
theorem output_eq_of_searchOutput_eq_some
    [DecidableEq C]
    (M : Cipher P C S)
    (s : S)
    (c : C) :
    ∀ (symbols : List P) (a : P),
      M.searchOutput s c symbols = some a →
        M.output s a = c := by
  intro symbols

  induction symbols with
  | nil =>
      intro a hresult

      change
        none = some a
        at hresult

      cases hresult

  | cons b rest ih =>
      intro a hresult

      by_cases hb :
          M.output s b = c

      · have hba :
            b = a := by
          simpa [
            searchOutput,
            hb
          ] using hresult

        simpa [← hba] using hb

      · have htail :
            M.searchOutput s c rest =
              some a := by
          simpa [
            searchOutput,
            hb
          ] using hresult

        exact
          ih a htail

/-- If the output map is injective and a matching symbol occurs in the search
list, the search returns that unique symbol. -/
theorem searchOutput_eq_some_of_mem
    [DecidableEq C]
    (M : Cipher P C S)
    (s : S)
    (c : C)
    (hinjective :
      Function.Injective (M.output s)) :
    ∀ (symbols : List P) (a : P),
      a ∈ symbols →
        M.output s a = c →
          M.searchOutput s c symbols =
            some a := by
  intro symbols

  induction symbols with
  | nil =>
      intro a ha _

      simp at ha

  | cons b rest ih =>
      intro a ha haOutput

      by_cases hb :
          M.output s b = c

      · have hba :
            b = a :=
          hinjective
            (hb.trans haOutput.symm)

        subst b

        simp [
          searchOutput,
          haOutput
        ]

      · have hne :
            a ≠ b := by
          intro hab
          subst b
          exact hb haOutput

        have haRest :
            a ∈ rest := by
          simpa [hne] using ha

        simp [
          searchOutput,
          hb,
          ih a haRest haOutput
        ]

/-! ## Executable one-symbol decryption -/

section FiniteAlphabets

variable
  [FinEnum P]
  [FinEnum C]

/-- Test every plaintext symbol in the finite enumeration and return the first
one that produces the requested ciphertext symbol. -/
def decryptSymbol?
    (M : Cipher P C S)
    (s : S)
    (c : C) :
    Option P :=
  letI : DecidableEq C :=
    (inferInstance : FinEnum C).decEq

  M.searchOutput s c
    (FinEnum.toList P)

/-- Under plaintext reversibility, finite symbol search returns `some a`
exactly when `a` produces the requested ciphertext. -/
theorem decryptSymbol?_eq_some_iff
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S)
    (c : C)
    (a : P) :
    M.decryptSymbol? s c = some a ↔
      M.output s a = c := by
  letI : DecidableEq C :=
    (inferInstance : FinEnum C).decEq

  change
    M.searchOutput s c
        (FinEnum.toList P) =
      some a ↔
        M.output s a = c

  constructor

  · exact
      M.output_eq_of_searchOutput_eq_some
        s c
        (FinEnum.toList P)
        a

  · intro ha

    apply
      M.searchOutput_eq_some_of_mem
        s c (h s)
        (FinEnum.toList P)
        a

    · exact
        FinEnum.mem_toList a

    · exact
        ha

/-- Finite symbol search returns `none` exactly when no plaintext symbol is
valid at the current state. -/
theorem decryptSymbol?_eq_none_iff
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S)
    (c : C) :
    M.decryptSymbol? s c = none ↔
      ¬ M.ValidCipherSymbolAt s c := by
  constructor

  · intro hnone hc

    rcases hc with
      ⟨a, ha⟩

    have hsome :
        M.decryptSymbol? s c =
          some a :=
      (M.decryptSymbol?_eq_some_iff
        h s c a).2 ha

    rw [hnone] at hsome

    cases hsome

  · intro hinvalid

    cases hresult :
        M.decryptSymbol? s c with
    | none =>
        rfl

    | some a =>
        exfalso

        apply hinvalid

        exact
          ⟨a,
            (M.decryptSymbol?_eq_some_iff
              h s c a).1 hresult⟩

/-! ## Stepwise finite decryption -/

/-- Decrypt a finite ciphertext word step by step.

At each state, every plaintext symbol is tested. If no symbol produces the
current ciphertext symbol, decryption returns `none`. Otherwise the unique
matching plaintext symbol is used to advance the state. -/
def decrypt?
    (M : Cipher P C S)
    (h : M.PlaintextReversible) :
    S → List C → Option (List P)
  | _, [] =>
      some []

  | s, c :: rest =>
      match M.decryptSymbol? s c with
      | none =>
          none

      | some a =>
          match
              M.decrypt? h
                (M.step s a) rest
          with
          | none =>
              none

          | some w =>
              some (a :: w)

@[simp]
theorem decrypt?_nil
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S) :
    M.decrypt? h s [] =
      some [] :=
  rfl

/-- Every actual encryption decrypts successfully to its original
plaintext. -/
@[simp]
theorem decrypt?_encrypt
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S) :
    ∀ w : List P,
      M.decrypt? h s
          (M.encrypt s w) =
        some w := by
  intro w

  induction w generalizing s with
  | nil =>
      rfl

  | cons a w ih =>
      have hsymbol :
          M.decryptSymbol? s
              (M.output s a) =
            some a :=
        (M.decryptSymbol?_eq_some_iff
          h s (M.output s a) a).2 rfl

      change
        M.decrypt? h s
            (M.output s a ::
              M.encrypt (M.step s a) w) =
          some (a :: w)

      simp [
        decrypt?,
        hsymbol,
        ih
      ]

/-- Whenever finite stepwise decryption succeeds, re-encryption gives exactly
the input ciphertext. -/
theorem encrypt_eq_of_decrypt?_eq_some
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S) :
    ∀ (c : List C) (w : List P),
      M.decrypt? h s c = some w →
        M.encrypt s w = c := by
  intro c

  induction c generalizing s with
  | nil =>
      intro w hdecrypt

      change
        some [] = some w
        at hdecrypt

      have hw :
          [] = w :=
        Option.some.inj hdecrypt

      subst w

      rfl

  | cons c rest ih =>
      intro w hdecrypt

      cases hsymbol :
          M.decryptSymbol? s c with
      | none =>
          simp [
            decrypt?,
            hsymbol
          ] at hdecrypt

      | some a =>
          cases htail :
              M.decrypt? h
                (M.step s a) rest
            with
          | none =>
              simp [
                decrypt?,
                hsymbol,
                htail
              ] at hdecrypt

          | some u =>
              have hw :
                  a :: u = w := by
                simpa [
                  decrypt?,
                  hsymbol,
                  htail
                ] using hdecrypt

              subst w

              have hhead :
                  M.output s a = c :=
                (M.decryptSymbol?_eq_some_iff
                  h s c a).1 hsymbol

              have hrest :
                  M.encrypt
                      (M.step s a) u =
                    rest :=
                ih
                  (s := M.step s a)
                  u htail

              change
                M.output s a ::
                    M.encrypt
                      (M.step s a) u =
                  c :: rest

              rw [
                hhead,
                hrest
              ]

/-- Successful finite decryption is equivalent to being the encryption of the
returned plaintext. -/
theorem decrypt?_eq_some_iff
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S)
    (c : List C)
    (w : List P) :
    M.decrypt? h s c = some w ↔
      M.encrypt s w = c := by
  constructor

  · exact
      M.encrypt_eq_of_decrypt?_eq_some
        h s c w

  · intro hencrypt

    rw [← hencrypt]

    exact
      M.decrypt?_encrypt h s w

/-- Finite stepwise decryption fails exactly when the ciphertext cannot have
been encrypted from the supplied initial state. -/
theorem decrypt?_eq_none_iff_not_valid
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S)
    (c : List C) :
    M.decrypt? h s c = none ↔
      ¬ M.ValidCiphertextFrom s c := by
  constructor

  · intro hnone hvalid

    rcases hvalid with
      ⟨w, hw⟩

    have hsuccess :
        M.decrypt? h s c =
          some w := by
      rw [← hw]

      exact
        M.decrypt?_encrypt h s w

    rw [hnone] at hsuccess

    cases hsuccess

  · intro hinvalid

    cases hresult :
        M.decrypt? h s c with
    | none =>
        rfl

    | some w =>
        exfalso

        apply hinvalid

        exact
          ⟨w,
            M.encrypt_eq_of_decrypt?_eq_some
              h s c w hresult⟩

/-- The final state reached by a successful finite decryption. -/
def decryptFinalState?
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S)
    (c : List C) :
    Option S :=
  (M.decrypt? h s c).map
    (M.runState s)

@[simp]
theorem decryptFinalState?_encrypt
    (M : Cipher P C S)
    (h : M.PlaintextReversible)
    (s : S)
    (w : List P) :
    M.decryptFinalState? h s
        (M.encrypt s w) =
      some (M.runState s w) := by
  simp [
    decryptFinalState?
  ]

end FiniteAlphabets

/-!
State-transition reversibility is not required for forward decryption from a
known initial state. After the next plaintext symbol has been recovered, the
next state is computed directly using `M.step`.

State-transition reversibility is instead used to recover an earlier state
from a later state and known plaintext.
-/

end Cipher
end IsomorphicCipher
