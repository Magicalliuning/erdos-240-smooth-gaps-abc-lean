module

public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Palomar Challenge: Erdős Problem 240 (Finite-Prime Smooth-Number Gaps) via `abc`
-/

@[expose] public section

namespace Erdos240SmoothGaps

open Filter UniqueFactorizationMonoid

def AbcStatement : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

noncomputable def a (P : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (· ∈ composedOf P) i

theorem smooth_gap_power_lower_bound (hAbc : AbcStatement)
    {P : Set ℕ} (hP : P.Finite) (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      (a P i : ℝ) ≤ C * ((a P (i + 1) - a P i : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  sorry

theorem erdos_240_variants_finite (hAbc : AbcStatement)
    {P : Set ℕ} (hP : P.Finite) (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) :
    Tendsto (fun i ↦ a P (i + 1) - a P i) atTop atTop := by
  sorry

end Erdos240SmoothGaps

end
