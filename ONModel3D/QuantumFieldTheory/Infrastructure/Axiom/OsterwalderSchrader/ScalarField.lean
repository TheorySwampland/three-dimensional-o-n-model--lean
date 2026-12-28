module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Axiom.OsterwalderSchrader.Schwinger
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Scalar Osterwalder–Schrader axioms

The same Schwinger distributions satisfy E0–E4. The test classes in E2
and E4 vary independently. Normalization belongs to the model family
or to the growth hypothesis of a forward reconstruction theorem.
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

/-- Scalar normalization at the empty configuration. -/
def NormalizedSchwinger {d : ℕ} (S : SchwingerFamily d) : Prop :=
  ∀ f : ZeroTest d 0, S 0 f = f.val 0

/-! ## E2. Reflection positivity -/

/-- Tests are flat outside ordered positive times. Their reflected products
exist in the flat test space and give a real, nonnegative quadratic form. -/
def E2.FlatPositiveTime {d : ℕ} (S : SchwingerFamily d) : Prop :=
  ∀ (F : Borchers d),
    (∀ n, IsPositiveTimeTest (F.funcs n)) →
    ∃ H : (n m : ℕ) → ZeroTest d (n + m),
      (∀ n m, OSTensorRelation (F.funcs n) (F.funcs m) (H n m).val) ∧
      let form := osInnerProduct S F F H
      form.im = 0 ∧ 0 ≤ form.re

open scoped Classical in
/-- Embed an admissible product in the flat test space. The fallback matches
the upstream E2 convention for an arbitrary Schwartz function. -/
def flatOrZero {d n : ℕ} (f : Test d n) : ZeroTest d n :=
  if h : VanishesOnDiagonal f then ⟨f, h⟩ else 0

/-- For tests supported inside ordered positive times, every reflected
product witness gives an OS form with nonnegative real part. -/
def E2.InteriorPositiveTime {d : ℕ} (S : SchwingerFamily d) : Prop :=
  ∀ F : Borchers d,
    (∀ n, tsupport (F.funcs n : Config d n → ℂ) ⊆ orderedPositiveTimeRegion d n) →
    ∀ H : (n m : ℕ) → Test d (n + m),
      (∀ n m, OSTensorRelation (F.funcs n) (F.funcs m) (H n m)) →
      0 ≤ (osInnerProduct S F F (fun n m => flatOrZero (H n m))).re

/-! ## E4. Spatial clustering -/

/-- Compact supports separate at large spatial translations. The translated
product must exist in the flat test space and satisfy the cluster estimate. -/
def E4.CompactSupport {d : ℕ} (S : SchwingerFamily d) : Prop :=
  ∀ (n m : ℕ) (f : ZeroTest d n) (g : ZeroTest d m),
    HasCompactSupport (f.val : Config d n → ℂ) →
    HasCompactSupport (g.val : Config d m → ℂ) →
    ∀ ε : ℝ, ε > 0 → ∃ R : ℝ, R > 0 ∧
      ∀ a : Point d, a 0 = 0 → (∑ i : Fin d, (a (Fin.succ i)) ^ 2) > R ^ 2 →
        ∃ h : ZeroTest d (n + m),
          (∀ x, h.val x = f.val (fun i => x (Fin.castAdd m i)) *
            g.val (fun j => x (Fin.natAdd n j) - a)) ∧
          ‖S (n + m) h - S n f * S m g‖ < ε

/-- For arbitrary flat Schwartz tests the estimate holds whenever their
translated product is flat. The radius is uniform in the spatial direction. -/
def E4.Schwartz {d : ℕ} (S : SchwingerFamily d) : Prop :=
  ∀ (n m : ℕ) (f : ZeroTest d n) (g : ZeroTest d m) (ε : ℝ), 0 < ε →
    ∃ R : ℝ, 0 < R ∧ ∀ a : Point d, a 0 = 0 →
      R ^ 2 < ∑ i : Fin d, (a i.succ) ^ 2 →
      ∀ t : ZeroTest d m, (∀ x, t.val x = g.val (fun j => x j - a)) →
      ∀ h : ZeroTest d (n + m),
        (∀ x, h.val x = f.val (fun i => x (Fin.castAdd m i)) *
          t.val (fun j => x (Fin.natAdd n j))) →
        ‖S (n + m) h - S n f * S m g‖ < ε

/-! ## Scalar family -/

/-- E0–E4 for one scalar field with reflection positivity and clustering
specified on the same family of Schwinger distributions. -/
structure OS (d : ℕ) [NeZero d]
    (Positive Cluster : SchwingerFamily d → Prop) where
  /-- The joint Schwinger distributions in all orders. -/
  S : SchwingerFamily d
  E0_tempered : ∀ n, Continuous (S n)
  E0_linear : ∀ n, IsLinearMap ℂ (S n)
  E0_reality : ∀ (n : ℕ) (f g : ZeroTest d n),
    (∀ x, g.1 x = starRingEnd ℂ (f.1 (timeReflectionN d x))) →
    starRingEnd ℂ (S n f) = S n g
  E1_translation_invariant : ∀ (n : ℕ) (a : Point d) (f g : ZeroTest d n),
    (∀ x, g.1 x = f.1 (fun i => x i + a)) → S n f = S n g
  E1_rotation_invariant : ∀ (n : ℕ) (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
    R.transpose * R = 1 → R.det = 1 → ∀ (f g : ZeroTest d n),
    (∀ x, g.1 x = f.1 (fun i => R.mulVec (x i))) → S n f = S n g
  E2_reflection_positive : Positive S
  E3_symmetric : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f g : ZeroTest d n),
    (∀ x, g.1 x = f.1 (fun i => x (σ i))) → S n f = S n g
  E4_cluster : Cluster S

/-- Normalized scalar family with the positive-time tests of OS I §2
and the compactly supported cluster condition of OS I §3. -/
structure OsterwalderSchraderFamily (d : ℕ) [NeZero d]
    extends OS d E2.FlatPositiveTime E4.CompactSupport where
  normalized : NormalizedSchwinger S

end QFTInfra.Axiom.OsterwalderSchrader
end
