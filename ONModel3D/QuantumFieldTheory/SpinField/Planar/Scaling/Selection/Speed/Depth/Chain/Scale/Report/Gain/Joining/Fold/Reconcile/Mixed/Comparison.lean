module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Product
import Mathlib.Tactic.Positivity

/-! Match one measured family to a subfamily of another, keeping the full complement of the embedding available for the direct marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Lag.Puncture
open Lag.Puncture.Condition (Strong Moderate)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {S : Finset Site} {Q : Model (↥S → A)} {k P : ℕ} {L B Z : ℝ}
    {R : Set Site} {D : J → Set Site} {d : I ↪ J}
    {p : I → (↥S → A) → Direction} {f g : J → (↥S → A) → Direction}

structure Comparison (Q : Model (↥S → A)) (k : ℕ) (R : Set Site) (D : J → Set Site)
    (d : I ↪ J) (p : I → (↥S → A) → Direction) (f g : J → (↥S → A) → Direction)
    (P : ℕ) (L B Z : ℝ) : Prop where
  covered : ∀ j, D j ⊆ R
  separate : Pairwise fun i j => Disjoint (D i) (D j)
  first : ∀ j, Replacement Q k Z (D j) R (f j) (g j)
  second : ∀ i, Replacement Q k Z (D (d i)) R (p i) (g (d i))
  origin : Subproduct Q k L f
  target : Subproduct Q k L p
  measured : ∀ j x, testNorm k 1 (g j x) ≤ B
  large : 1 ≤ L
  unit : 1 ≤ B
  level : L*B^(P+1) ≤ Z
  extra : Fintype.card J ≤ Fintype.card I + P

variable (h : Comparison Q k R D d p f g P L B Z)
include h

namespace Comparison

theorem one : 1 ≤ Z :=
  (one_le_mul_of_one_le_of_one_le h.large (one_le_pow₀ h.unit)).trans h.level

theorem apart {i j : J} (hne : i ≠ j) : D i ⊆ R ∩ (D j)ᶜ :=
  fun _ hx => ⟨h.covered i hx,fun hy => Set.disjoint_left.mp (h.separate hne) hx hy⟩

theorem direct {j : J} (x : ↥S → A) :
    testNorm k 1 (g j x) ≤ B^(P+1) :=
  (h.measured j x).trans (le_self_pow₀ h.unit (Nat.succ_ne_zero _))

end Comparison

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
