import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Mordell–Weil Finite Generation vs. Implicit Typeclass Preconditions

Remediates the second structural issue in `openai/math` PR #11 (`FCStrongBSD.lean`):
assuming `[Module.Finite ℤ E.Point]` as an implicit typeclass hypothesis makes a BSD
statement vacuously true on any group that is not finitely generated over `ℤ`.

We formulate the hardened BSD statement with `Module.Finite ℤ G` as an explicit
existential conjunct (`Hardened_BSD_ExplicitMW`), prove that it logically entails
`Module.Finite ℤ G`, and exhibit `G = ℚ` as a concrete additive abelian group on which
`OpenAI_BSD_WithHiddenMW ℚ (fun _ => False)` is provably `True` while
`Hardened_BSD_ExplicitMW ℚ (fun _ => True)` is provably `False`.
-/

namespace BsdHardened.MordellWeil

/-- Model of OpenAI's typeclass-preconditioned BSD statement, where finite generation of
the Mordell–Weil group is an implicit input hypothesis rather than part of the assertion. -/
def OpenAI_BSD_WithHiddenMW (G : Type*) [AddCommGroup G]
    (CoreFormula : Module.Finite ℤ G → Prop) : Prop :=
  ∀ [inst : Module.Finite ℤ G], CoreFormula inst

/-- Hardened BSD statement schema, where finite generation of the Mordell–Weil group
`Module.Finite ℤ G` is stated explicitly as a required conjunct. -/
def Hardened_BSD_ExplicitMW (G : Type*) [AddCommGroup G]
    (CoreFormula : Module.Finite ℤ G → Prop) : Prop :=
  ∃ inst : Module.Finite ℤ G, CoreFormula inst

/-- **Hardened Theorem 5 (Explicit Mordell–Weil Entailment)**:
The hardened BSD statement logically entails finite generation of the Mordell–Weil group `G`. -/
theorem hardened_bsd_entails_mordell_weil {G : Type*} [AddCommGroup G]
    {CoreFormula : Module.Finite ℤ G → Prop}
    (h : Hardened_BSD_ExplicitMW G CoreFormula) :
    Module.Finite ℤ G :=
  h.1

/-- `ℚ` is not finitely generated as a `ℤ`-module. -/
theorem not_module_finite_int_rat : ¬ Module.Finite ℤ ℚ := by
  intro hfin
  obtain ⟨S, hS⟩ := hfin.fg_top
  let D : ℕ := ∏ q ∈ S, q.den
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ => q.den_pos.ne')
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hMulInt : ∀ x : ℚ, x ∈ Submodule.span ℤ (S : Set ℚ) → ∃ k : ℤ, (D : ℚ) * x = k := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro q hq
      have hdiv : q.den ∣ D := Finset.dvd_prod_of_mem (fun r : ℚ => r.den) hq
      obtain ⟨m, hm⟩ := hdiv
      refine ⟨(m : ℤ) * q.num, ?_⟩
      have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      calc (D : ℚ) * q
          = ((q.den * m : ℕ) : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
              rw [hm, Rat.num_div_den]
        _ = (((m : ℤ) * q.num : ℤ) : ℚ) := by
              push_cast
              field_simp [hqden_ne]
    · exact ⟨0, by simp⟩
    · rintro u v _ _ ⟨ku, hku⟩ ⟨kv, hkv⟩
      exact ⟨ku + kv, by push_cast; linear_combination hku + hkv⟩
    · rintro a u _ ⟨ku, hku⟩
      refine ⟨a * ku, ?_⟩
      change (D : ℚ) * ((a : ℚ) * u) = ((a * ku : ℤ) : ℚ)
      push_cast
      linear_combination (a : ℚ) * hku
  have hTarget_mem : (1 / (2 * (D : ℚ))) ∈ Submodule.span ℤ (S : Set ℚ) := by
    rw [hS]
    trivial
  obtain ⟨k, hk⟩ := hMulInt (1 / (2 * (D : ℚ))) hTarget_mem
  have hHalf : (1 / 2 : ℚ) = (k : ℚ) := by
    have h1 : (D : ℚ) * (1 / (2 * (D : ℚ))) = 1 / 2 := by
      field_simp [hD_ne]
    linarith
  have hIntEq : (1 : ℤ) = 2 * k := by
    have h2 : (1 : ℚ) = (2 * k : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h2
  omega

/-- **Hardened Theorem 6 (Vacuity Separation on `G = ℚ`)**:
When finite generation fails (witnessed by `G = ℚ`), OpenAI's typeclass-preconditioned
schema vacuously validates `False`, whereas `Hardened_BSD_ExplicitMW` strictly rejects
even `True`. -/
theorem openai_hidden_mw_vacuous_vs_hardened_nonvacuous :
    OpenAI_BSD_WithHiddenMW ℚ (fun _ => False) ∧
    ¬ Hardened_BSD_ExplicitMW ℚ (fun _ => True) := by
  refine ⟨?_, ?_⟩
  · intro inst
    exact (not_module_finite_int_rat inst).elim
  · rintro ⟨inst, _⟩
    exact not_module_finite_int_rat inst

end BsdHardened.MordellWeil
