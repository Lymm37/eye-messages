import IsomorphicCipher.Isomorphism.Perfect

set_option autoImplicit false

universe uP uC uS

namespace IsomorphicCipher
namespace Cipher

variable {P : Type uP} {C : Type uC} {S : Type uS}

/- This describes a few facts about merging of symbols when state transitions are not injective. -/

/-- A ciphertext symbol is future-active at state `s` if it occurs in the
ciphertext of some continuation from `s`. -/
def FutureActive (M : Cipher P C S) (s : S) (c : C) : Prop :=
  ∃ w : List P, c ∈ M.encrypt s w

/-- If a list is unchanged by symbolwise application of a permutation, every
symbol occurring in the list is fixed by that permutation. -/
lemma perm_fixes_of_list_eq_map
    (σ : Equiv.Perm C) :
    ∀ {ct : List C} {c : C},
      ct = ct.map σ → c ∈ ct → σ c = c := by
  intro ct
  induction ct with
  | nil =>
      intro c hEq hmem
      simp at hmem
  | cons x ct ih =>
      intro c hEq hmem
      simp only [List.map_cons, List.cons.injEq] at hEq
      rcases hEq with ⟨hx, hct⟩
      rcases List.mem_cons.mp hmem with rfl | hmemTail
      · exact hx.symm
      · exact ih hct hmemTail

/-- If two states merge after plaintext `a`, and the output emitted by the
first state remains observable in the common future, perfect isomorphism forces
both states to emit the same symbol on that merging transition. -/
theorem output_eq_of_step_eq_of_futureActive_left
    (M : Cipher P C S)
    (hperfect : M.PerfectlyIsomorphic)
    {s t : S} {a : P}
    (hstep : M.step s a = M.step t a)
    (hactive : M.FutureActive (M.step s a) (M.output s a)) :
    M.output s a = M.output t a := by
  obtain ⟨w, hmem⟩ := hactive
  obtain ⟨σ, hσ⟩ := hperfect s t (a :: w)
  simp only [Cipher.encrypt_cons, List.map_cons, List.cons.injEq] at hσ
  rcases hσ with ⟨hhead, htail⟩
  rw [← hstep] at htail
  have hfix : σ (M.output s a) = M.output s a :=
    perm_fixes_of_list_eq_map σ htail hmem
  exact (hhead.trans hfix).symm

/-- Symmetric form using future activity of the second output. -/
theorem output_eq_of_step_eq_of_futureActive_right
    (M : Cipher P C S)
    (hperfect : M.PerfectlyIsomorphic)
    {s t : S} {a : P}
    (hstep : M.step s a = M.step t a)
    (hactive : M.FutureActive (M.step t a) (M.output t a)) :
    M.output s a = M.output t a := by
  exact (output_eq_of_step_eq_of_futureActive_left M hperfect
    hstep.symm hactive).symm

/-- If a non-injective transition merges two states while emitting
different symbols, both differing symbols are permanently inactive
going forward. -/
theorem outputs_inactive_of_visible_merge
    (M : Cipher P C S)
    (hperfect : M.PerfectlyIsomorphic)
    {s t : S} {a : P}
    (hstep : M.step s a = M.step t a)
    (hne : M.output s a ≠ M.output t a) :
    ¬ M.FutureActive (M.step s a) (M.output s a) ∧
    ¬ M.FutureActive (M.step t a) (M.output t a) := by
  constructor
  · intro hactive
    exact hne (output_eq_of_step_eq_of_futureActive_left
      M hperfect hstep hactive)
  · intro hactive
    exact hne (output_eq_of_step_eq_of_futureActive_right
      M hperfect hstep hactive)

/-- Swapping two symbols that do not occur in a list leaves the list
unchanged. -/
lemma map_swap_eq_self_of_not_mem
    [DecidableEq C]
    {x y : C} :
    ∀ xs : List C,
      x ∉ xs →
      y ∉ xs →
      xs.map (Equiv.swap x y) = xs := by
  intro xs
  induction xs with
  | nil =>
      intro _ _
      rfl

  | cons z zs ih =>
      intro hx hy

      have hzx : z ≠ x := by
        intro h
        subst z
        exact hx (by simp)

      have hzy : z ≠ y := by
        intro h
        subst z
        exact hy (by simp)

      have hxTail : x ∉ zs := by
        intro hmem
        exact hx (List.mem_cons_of_mem z hmem)

      have hyTail : y ∉ zs := by
        intro hmem
        exact hy (List.mem_cons_of_mem z hmem)

      simp only [List.map_cons]

      rw [
        Equiv.swap_apply_of_ne_of_ne hzx hzy,
        ih hxTail hyTail
      ]

/-- For a perfectly isomorphic cipher, if two states merge after processing
`a`, then their ciphertexts on every word beginning with `a` differ by
one fixed ciphertext permutation.

If the two states emit the same symbol, the identity permutation suffices.
Otherwise, swapping the two emitted symbols suffices, because perfect
isomorphism forces both symbols to be absent from the common future.
-/
theorem encrypt_cons_equiv_of_step_eq_perfectlyIsomorphic
    (M : Cipher P C S)
    (hperfect : M.PerfectlyIsomorphic)
    {s t : S}
    {a : P}
    (hstep : M.step s a = M.step t a) :
    ∃ σ : Equiv.Perm C, ∀ w : List P,
      M.encrypt t (a :: w) =
        (M.encrypt s (a :: w)).map σ := by
  classical

  by_cases hout :
      M.output s a = M.output t a

  · refine ⟨Equiv.refl C, ?_⟩
    intro w

    simp [
      Cipher.encrypt_cons,
      hout,
      hstep
    ]

  · obtain ⟨hinactiveS, hinactiveT⟩ :=
      outputs_inactive_of_visible_merge
        M hperfect hstep hout

    let σ : Equiv.Perm C :=
      Equiv.swap
        (M.output s a)
        (M.output t a)

    refine ⟨σ, ?_⟩
    intro w

    have hx :
        M.output s a ∉
          M.encrypt (M.step s a) w := by
      intro hmem
      exact hinactiveS ⟨w, hmem⟩

    have hy :
        M.output t a ∉
          M.encrypt (M.step s a) w := by
      intro hmem
      apply hinactiveT
      refine ⟨w, ?_⟩
      simpa [hstep] using hmem

    have hfixed :
        (M.encrypt (M.step s a) w).map σ =
          M.encrypt (M.step s a) w := by
      exact
        map_swap_eq_self_of_not_mem
          (x := M.output s a)
          (y := M.output t a)
          (M.encrypt (M.step s a) w)
          hx
          hy

    have hhead :
        M.output t a =
          σ (M.output s a) := by
      simp [σ]

    have htail :
        M.encrypt (M.step t a) w =
          (M.encrypt (M.step s a) w).map σ := by
      calc
        M.encrypt (M.step t a) w
            =
          M.encrypt (M.step s a) w := by
            rw [hstep]

        _ =
          (M.encrypt (M.step s a) w).map σ :=
            hfixed.symm

    simp only [
      Cipher.encrypt_cons,
      List.map_cons
    ]

    exact
      congrArg₂ (@List.cons C)
        hhead
        htail

end Cipher
end IsomorphicCipher
