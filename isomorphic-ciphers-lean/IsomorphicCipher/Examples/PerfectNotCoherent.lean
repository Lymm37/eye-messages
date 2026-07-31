import IsomorphicCipher.Isomorphism.Coherent
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace IsomorphicCipher
namespace PerfectNotCoherent

/-!
# A finite perfectly isomorphic cipher that is not coherently perfectly isomorphic

This file formalizes a four-state counterexample separating
`Cipher.PerfectlyIsomorphic` from
`Cipher.CoherentlyPerfectlyIsomorphic`.

The plaintext alphabet consists of `a` and `b`; the ciphertext alphabet
consists of `x`, `y`, and `z`.

The transition/output table is:

| state | output on `a` | step on `a` | output on `b` | step on `b` |
|------:|:-------------:|:-----------:|:-------------:|:-----------:|
| `s0`  | `x`           | `s1`        | `z`           | `s2`        |
| `s1`  | `y`           | `s0`        | `z`           | `s3`        |
| `s2`  | `y`           | `s0`        | `z`           | `s1`        |
| `s3`  | `x`           | `s1`        | `z`           | `s0`        |

The `b` transition is the four-cycle

    s0 → s2 → s1 → s3 → s0,

so every state reaches every other state.  The `a` transition is
non-injective: in particular, `s0` and `s3` merge at `s1`.

For every fixed plaintext word, ciphertexts from any two initial states are
either identical or related by the transposition `x ↔ y`.  Which of those two
permutations is needed can depend on the word, so the cipher is perfectly but
not coherently perfectly isomorphic.
-/

inductive Plaintext where
  | a
  | b
  deriving DecidableEq

inductive Ciphertext where
  | x
  | y
  | z
  deriving DecidableEq

inductive State where
  | s0
  | s1
  | s2
  | s3
  deriving DecidableEq

open Plaintext Ciphertext State

/-- Visible output of the counterexample. -/
def output : State → Plaintext → Ciphertext
  | s0, a => x
  | s1, a => y
  | s2, a => y
  | s3, a => x
  | _,  b => z

/-- State transition of the counterexample. -/
def step : State → Plaintext → State
  | s0, a => s1
  | s1, a => s0
  | s2, a => s0
  | s3, a => s1
  | s0, b => s2
  | s1, b => s3
  | s2, b => s1
  | s3, b => s0

/-- The concrete four-state cipher. -/
def machine : Cipher Plaintext Ciphertext State where
  output := output
  step := step

/-- The fixed visible substitution used throughout the perfect-isomorphism
proof. -/
def swapXY : Equiv.Perm Ciphertext :=
  Equiv.swap x y

@[simp]
theorem swapXY_x : swapXY x = y := by
  simp [swapXY]

@[simp]
theorem swapXY_y : swapXY y = x := by
  simp [swapXY]

@[simp]
theorem swapXY_z : swapXY z = z := by
  change Equiv.swap x y z = z
  exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

/-! ## Recurrence and non-invertibility -/

/-- A word consisting only of `b` symbols that carries `s` to `t`. -/
def bPath : State → State → List Plaintext
  | s0, s0 => []
  | s0, s2 => [b]
  | s0, s1 => [b, b]
  | s0, s3 => [b, b, b]

  | s1, s1 => []
  | s1, s3 => [b]
  | s1, s0 => [b, b]
  | s1, s2 => [b, b, b]

  | s2, s2 => []
  | s2, s1 => [b]
  | s2, s3 => [b, b]
  | s2, s0 => [b, b, b]

  | s3, s3 => []
  | s3, s0 => [b]
  | s3, s2 => [b, b]
  | s3, s1 => [b, b, b]

@[simp]
theorem runState_bPath
    (s t : State) :
    machine.runState s (bPath s t) = t := by
  cases s <;> cases t <;> rfl

/-- The transition graph is strongly connected. -/
theorem stronglyConnected
    (s t : State) :
    ∃ w : List Plaintext,
      machine.runState s w = t :=
  ⟨bPath s t, runState_bPath s t⟩

/-- States `s0` and `s3` merge after processing `a`. -/
@[simp]
theorem visible_merge :
    machine.step s0 a = machine.step s3 a :=
  rfl

/-- The `a` transition is not injective, so the machine is not
state-transition reversible. -/
theorem not_stateTransitionReversible :
    ¬ machine.StateTransitionReversible := by
  intro hrev
  have hinj := (hrev a).1
  have h03 : s0 = s3 :=
    hinj visible_merge
  cases h03

/-! ## A stable opposite-state relation -/

/-- Pairs of states whose `a` outputs are exchanged by `swapXY` and which
remain in that relation after either plaintext input. -/
inductive Opposite : State → State → Prop where
  | s0_s1 : Opposite s0 s1
  | s1_s0 : Opposite s1 s0
  | s2_s3 : Opposite s2 s3
  | s3_s2 : Opposite s3 s2

/-- Opposite state pairs remain opposite after either transition. -/
theorem Opposite.step
    {s t : State}
    (h : Opposite s t)
    (p : Plaintext) :
    Opposite (machine.step s p) (machine.step t p) := by
  cases h <;> cases p <;> constructor

/-- Opposite state pairs emit symbols related by `swapXY`. -/
theorem output_eq_swapXY_of_opposite
    {s t : State}
    (h : Opposite s t)
    (p : Plaintext) :
    machine.output t p =
      swapXY (machine.output s p) := by
  cases h <;> cases p <;>
    simp [machine, output]

/-- Complete ciphertexts from opposite states are related by the one fixed
substitution `swapXY`. -/
theorem encrypt_eq_map_swapXY_of_opposite
    {s t : State}
    (h : Opposite s t) :
    ∀ w : List Plaintext,
      machine.encrypt t w =
        (machine.encrypt s w).map swapXY := by
  intro w
  induction w generalizing s t with
  | nil =>
      rfl

  | cons p w ih =>
      simp only [Cipher.encrypt_cons, List.map_cons]

      exact
        congrArg₂ (@List.cons Ciphertext)
          (output_eq_swapXY_of_opposite h p)
          (ih (Opposite.step h p))

/-! ## Pathwise perfect isomorphism -/

/-- Equal `a` outputs force equal successors. -/
theorem step_a_eq_of_output_a_eq
    {s t : State}
    (h : machine.output s a = machine.output t a) :
    machine.step s a = machine.step t a := by
  cases s <;> cases t <;>
    simp [machine, output, step] at h ⊢

/-- Unequal `a` outputs force the two successors to be opposite. -/
theorem step_a_opposite_of_output_a_ne
    {s t : State}
    (h : machine.output s a ≠ machine.output t a) :
    Opposite (machine.step s a) (machine.step t a) := by
  cases s <;> cases t <;>
    simp [machine, output] at h

  all_goals first
    | exact Opposite.s0_s1
    | exact Opposite.s1_s0

/-- When two `a` outputs differ, they are exchanged by `swapXY`. -/
theorem output_a_eq_swapXY_of_ne
    {s t : State}
    (h : machine.output s a ≠ machine.output t a) :
    machine.output t a =
      swapXY (machine.output s a) := by
  cases s <;> cases t <;>
    simp [machine, output, swapXY] at h ⊢

/-- For every pair of states and every fixed word, the two ciphertexts are
 either identical or related by `swapXY`.

This is stronger than merely exhibiting some word-dependent permutation: it
shows that only two permutations are ever needed.
-/
theorem encrypt_eq_or_map_swapXY
    (s t : State) :
    ∀ w : List Plaintext,
      machine.encrypt t w = machine.encrypt s w ∨
      machine.encrypt t w =
        (machine.encrypt s w).map swapXY := by
  intro w
  induction w generalizing s t with
  | nil =>
      exact Or.inl rfl

  | cons p w ih =>
      cases p with
      | a =>
          by_cases hout :
              machine.output s a = machine.output t a

          · left

            have hstep :
                machine.step s a = machine.step t a :=
              step_a_eq_of_output_a_eq hout

            simp only [Cipher.encrypt_cons]

            exact
              congrArg₂ (@List.cons Ciphertext)
                hout.symm
                (congrArg
                  (fun q => machine.encrypt q w)
                  hstep.symm)

          · right

            have hopp :
                Opposite
                  (machine.step s a)
                  (machine.step t a) :=
              step_a_opposite_of_output_a_ne hout

            simp only [Cipher.encrypt_cons, List.map_cons]

            exact
              congrArg₂ (@List.cons Ciphertext)
                (output_a_eq_swapXY_of_ne hout)
                (encrypt_eq_map_swapXY_of_opposite hopp w)

      | b =>
          rcases
              ih (machine.step s b) (machine.step t b)
            with htail | htail

          · left
            simp only [Cipher.encrypt_cons]

            have hhead :
                machine.output t b =
                  machine.output s b := by
              simp [machine, output]

            exact
              congrArg₂ (@List.cons Ciphertext)
                hhead
                htail

          · right
            simp only [Cipher.encrypt_cons, List.map_cons]

            have hhead :
                machine.output t b =
                  swapXY (machine.output s b) := by
              simp [machine, output]

            exact
              congrArg₂ (@List.cons Ciphertext)
                hhead
                htail

/-- The counterexample is perfectly isomorphic. -/
theorem perfectlyIsomorphic :
    machine.PerfectlyIsomorphic := by
  intro s t w

  rcases encrypt_eq_or_map_swapXY s t w with hsame | hswap

  · refine ⟨Equiv.refl Ciphertext, ?_⟩
    simpa using hsame

  · exact ⟨swapXY, hswap⟩

/-! ## Failure of coherent perfect isomorphism -/

/-- Concrete ciphertexts used to refute coherence. -/
example : machine.encrypt s0 [a] = [x] := rfl
example : machine.encrypt s3 [a] = [x] := rfl

example : machine.encrypt s0 [b] = [z] := rfl
example : machine.encrypt s3 [b] = [z] := rfl

example : machine.encrypt s0 [b, b, a] = [z, z, y] := rfl
example : machine.encrypt s3 [b, b, a] = [z, z, y] := rfl

example : machine.encrypt s0 [b, a] = [z, y] := rfl
example : machine.encrypt s3 [b, a] = [z, x] := rfl

/-- No single ciphertext permutation relates the complete behaviors of `s0`
and `s3`. -/
theorem no_coherent_permutation_s0_s3 :
    ¬ ∃ σ : Equiv.Perm Ciphertext,
        ∀ w : List Plaintext,
          machine.encrypt s3 w =
            (machine.encrypt s0 w).map σ := by
  rintro ⟨σ, hσ⟩

  have hz : σ z = z := by
    simpa [machine, output, step] using
      (hσ [b]).symm

  have hy : σ y = y := by
    simpa [machine, output, step, hz] using
      (hσ [b, b, a]).symm

  have hbad := hσ [b, a]
  simp [machine, output, step, hz, hy] at hbad

/-- The counterexample is not coherently perfectly isomorphic. -/
theorem not_coherentlyPerfectlyIsomorphic :
    ¬ machine.CoherentlyPerfectlyIsomorphic := by
  intro hcoherent

  exact
    no_coherent_permutation_s0_s3
      (hcoherent s0 s3)

/-- Final separation theorem. -/
theorem witness :
    machine.PerfectlyIsomorphic ∧
      ¬ machine.CoherentlyPerfectlyIsomorphic :=
  ⟨perfectlyIsomorphic,
   not_coherentlyPerfectlyIsomorphic⟩

end PerfectNotCoherent
end IsomorphicCipher
