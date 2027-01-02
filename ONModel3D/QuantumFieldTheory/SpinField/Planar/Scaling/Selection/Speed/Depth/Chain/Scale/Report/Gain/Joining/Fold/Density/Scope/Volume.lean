module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Covariance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A single volume bound and a single polynomial posterior cost work at all smaller radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Asymptotics
open Meet (PositiveScale window)
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J a : ℕ → ℝ} {R S j : ℕ → ℕ}
    {b m d P : ℕ}

open Reference
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Actual.Ancestor.Marginal.Correction (reciprocal)
variable {u : ℕ → ℕ} {F : ℕ → ℝ} {C D : ℝ}

def volume (m u : ℕ) : ℝ := (box (combine u m)).card

theorem cubic (ha : PositiveScale l a) (hu : Bounded l a (fun s => (u s:ℝ))) (m : ℕ) :
    Bounded l a (fun s => volume m (u s)) := by
  have hc := (hu.mul (constant ha (Nat.cast_nonneg (width m)))).add
    (constant ha (Nat.cast_nonneg m)) ha
  simp only [volume,box_card,combine,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  exact (((constant ha zero_le_two).mul hc).add (constant ha zero_le_one) ha).pow 3

theorem volume_one (m u : ℕ) : 1 ≤ volume m u := by
  rw [volume,box_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem count {u w : ℕ} (h : w ≤ combine u m) : ((box w).card:ℝ) ≤ volume m u :=
  Nat.cast_le.mpr (Finset.card_le_card (Critical.Cut.box_subset h))

theorem weight (ha : PositiveScale l a) (hu : Bounded l a (fun s => (u s:ℝ)))
    (p d : ℕ) (hC : 0 ≤ C) :
    Bounded l a (fun s => C*(1+(u s:ℝ))^p*exp (d*window a s)) :=
  ((constant ha hC).mul (((constant ha zero_le_one).add hu ha).pow p)).mul
    (positive l a (Nat.cast_nonneg d))

theorem price (ha : PositiveScale l a) (hf : Bounded l a F) (k : ℕ) :
    Bounded l a (fun s => Estimate.price k (F s)) :=
  (hf.mul (constant ha (show (0:ℝ) ≤ k+1 by positivity))).mul
    (Actual.Ancestor.Shift.Scale.reciprocal ha hf k)

theorem charge (ha : PositiveScale l a) (hf : Bounded l a F) (k : ℕ) :
    Bounded l a (fun s => Estimate.charge k (F s)) := by
  have h := constant ha (show 0 ≤ Estimate.factor k from sq_nonneg _)
  exact (hf.mul h).add ((h.mul hf).mul hf) ha

theorem price_pos (k : ℕ) (hC : 0 < C) : 0 < Estimate.price k C := by
  unfold Estimate.price reciprocal
  positivity

theorem charge_pos (k : ℕ) (hC : 0 < C) : 0 < Estimate.charge k C := by
  unfold Estimate.charge Estimate.factor
  positivity

theorem price_mono (k : ℕ) (hC : 0 ≤ C) (h : C ≤ D) :
    Estimate.price k C ≤ Estimate.price k D := by
  unfold Estimate.price reciprocal
  have hD := hC.trans h
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
