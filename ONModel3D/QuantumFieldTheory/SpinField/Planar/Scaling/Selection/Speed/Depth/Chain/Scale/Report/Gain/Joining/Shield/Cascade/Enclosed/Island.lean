module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift

/-! Use the original field in absolute coordinates. The only translation is by the negative of the chosen lattice center. -/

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

def island (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing)
    (x : Point 2) (X : Field 2 → ℝ) : Observable :=
  fun σ => X (sample S z b (StatisticalMechanics.shift (-snap b x) σ))

theorem island_shift (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing)
    (x : Point 2) (X : Field 2 → ℝ) (σ : SpinConfiguration 2) :
    island S z b x X (StatisticalMechanics.shift (snap b x) σ) = X (sample S z b σ) := by
  have h : StatisticalMechanics.shift (-snap b x) (StatisticalMechanics.shift (snap b x) σ) = σ := by
    funext i
    change σ (snap b x + (-snap b x + i)) = σ i
    rw [add_neg_cancel_left]
  rw [island,h]

theorem island_measurable (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (x : Point 2) (hX : Measurable X) : Measurable (island S z b x X) :=
  hX.comp ((lattice_scaled hS z b).1.comp
    (StatisticalMechanics.continuous_shift (-snap b x)).measurable)

theorem island_range (h : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) (σ : SpinConfiguration 2) :
    island S z b x X σ ∈ Set.Icc (0:ℝ) 1 := h _

theorem island_bounded (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (x : Point 2) (hX : Measurable X) (h : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    IsBoundedObservable (island S z b x X) := by
  refine ⟨island_measurable hS z b x hX,1,fun σ => ?_⟩
  have hu := island_range (S := S) (z := z) (b := b) (x := x) h σ
  exact (abs_of_nonneg hu.1).trans_le hu.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
