module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
public import QFTInfra.Foundation.Borchers

/-!
# Schwinger distributions on tests flat at coincidence

The scalar OS formulations share the same test space, time reflection
and reflected tensor. The support and clustering hypotheses are stated
in the individual axioms.
-/

/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Adapted from xiyin137/OSreconstruction at cf0904e34a7c146a9f312f601e3707dca4a87697,
`os-reconstruction/verification/comparator/Definitions.lean`.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Axiom.OsterwalderSchrader

open QFTInfra.Foundation
open scoped SchwartzMap

/-- All derivatives vanish on every coincidence diagonal. -/
def VanishesOnDiagonal {d n : ℕ} (f : Test d n) : Prop :=
  ∀ k : ℕ, ∀ x : Config d n, x ∈ coincidenceLocus d n →
    iteratedFDeriv ℝ k (f : Config d n → ℂ) x = 0

/-- Complex subspace of Schwartz functions flat on the coincidence locus. -/
def zeroDiagonalSubmodule (d n : ℕ) : Submodule ℂ (Test d n) where
  carrier := {f | VanishesOnDiagonal f}
  zero_mem' := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk
      ext m
      simp
    · change iteratedFDeriv ℝ k (fun _ : Config d n => (0 : ℂ)) x = 0
      exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) hk (0 : ℂ)) x
  add_mem' := by
    intro f g hf hg k x hx
    change iteratedFDeriv ℝ k
      ((f : Config d n → ℂ) + (g : Config d n → ℂ)) x = 0
    exact (iteratedFDeriv_add_apply
      ((f : Test d n).smooth _).contDiffAt
      ((g : Test d n).smooth _).contDiffAt).trans
      (by rw [hf k x hx, hg k x hx, zero_add])
  smul_mem' := by
    intro c f hf k x hx
    change iteratedFDeriv ℝ k (c • (f : Config d n → ℂ)) x = 0
    exact (iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c)
      (((f : Test d n).smooth _).contDiffAt)).trans
      (by rw [hf k x hx, smul_zero])

/-- The OS-I test space °S, with the subspace topology and linear operations. -/
def ZeroTest (d n : ℕ) : Type := ↥(zeroDiagonalSubmodule d n)
instance (d n : ℕ) : AddCommMonoid (ZeroTest d n) := by
  delta ZeroTest; infer_instance
instance (d n : ℕ) : Module ℂ (ZeroTest d n) := by
  delta ZeroTest; infer_instance
instance (d n : ℕ) : TopologicalSpace (ZeroTest d n) := by
  delta ZeroTest; infer_instance

/-- Euclidean n-point functionals on tests flat at coincidences, at every arity. -/
abbrev SchwingerFamily (d : ℕ) : Type := (n : ℕ) → ZeroTest d n → ℂ

/-- Reflect a spacetime point across the time-zero hyperplane. -/
def timeReflection (d : ℕ) (x : Point d) : Point d :=
  fun i => if i = 0 then -x 0 else x i

/-- Simultaneous time reflection of all insertion points. -/
def timeReflectionN (d : ℕ) {n : ℕ} (x : Config d n) : Config d n :=
  fun i => timeReflection d (x i)

/-- Configurations with strictly ordered, strictly positive time coordinates. -/
def orderedPositiveTimeRegion (d n : ℕ) : Set (Config d n) :=
  {x | ∀ i : Fin n, 0 < x i 0 ∧ ∀ j : Fin n, i < j → x i 0 < x j 0}

/-- The positive-time test space of OS I §2. Every derivative, including order zero,
vanishes outside the open ordered-time region. The closed support may meet its boundary. -/
def IsPositiveTimeTest {d n : ℕ} (f : Test d n) : Prop :=
  ∀ (k : ℕ) (x : Config d n), x ∉ orderedPositiveTimeRegion d n →
    iteratedFDeriv ℝ k (f : Config d n → ℂ) x = 0

/-- The tensor used in the OS sum, specified by its pointwise values. -/
def OSTensorRelation {d n m : ℕ} (f : Test d n) (g : Test d m)
    (h : Test d (n + m)) : Prop :=
  ∀ x, h x = starRingEnd ℂ
    (f (fun i => timeReflection d (x (Fin.castAdd m i)))) *
    g (fun j => x (Fin.natAdd n j))

/-- The finite OS sum for an explicit family of reflected tensor witnesses. -/
def osInnerProduct {d : ℕ} (S : SchwingerFamily d) (F G : Borchers d)
    (H : (n m : ℕ) → ZeroTest d (n + m)) : ℂ :=
  ∑ n ∈ Finset.range (F.bound + 1),
    ∑ m ∈ Finset.range (G.bound + 1), S (n + m) (H n m)

end QFTInfra.Axiom.OsterwalderSchrader
end
