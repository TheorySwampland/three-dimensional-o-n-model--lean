module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Island
import Mathlib.Tactic.Abel

/-! Subtract rounded centers in the lattice. This identity preserves the entire sample, even if the difference of the centers rounds differently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open Planar.Recovery (location)
open Stress.Fixed
open scoped Classical Topology

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {b r R : Spacing} {x c : Point 2} {X : Field 2 → ℝ} {m : ℕ}

open Construction (boxWord)

theorem center_shift (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing)
    (c x : Point 2) (X : Field 2 → ℝ) (σ : SpinConfiguration 2) :
    island S z b x X (StatisticalMechanics.shift (snap b x - snap b c) σ) =
      island S z b c X σ := by
  have h : StatisticalMechanics.shift (-snap b x)
      (StatisticalMechanics.shift (snap b x - snap b c) σ) =
      StatisticalMechanics.shift (-snap b c) σ := by
    funext i
    change σ (snap b x - snap b c + (-snap b x + i)) = σ (-snap b c + i)
    exact congrArg σ (by abel)
  rw [island,island,h]

theorem aggregate (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing)
    (c : Point 2) (x : Fin m → Point 2) (F : Field 2 → ℝ) (X : Fin m → Field 2 → ℝ) :
    island S z b c (F * ∏ i, X i) =
      island S z b c F * boxWord (fun i => snap b (x i) - snap b c)
        (fun i => island S z b (x i) (X i)) := by
  funext σ
  rw [Pi.mul_apply,boxWord]
  change (F * ∏ i, X i) (sample S z b (StatisticalMechanics.shift (-snap b c) σ)) = _
  rw [Pi.mul_apply,Finset.prod_apply]
  exact congrArg (island S z b c F σ * ·) (Finset.prod_congr rfl fun i _ =>
    (center_shift S z b c (x i) (X i) σ).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
