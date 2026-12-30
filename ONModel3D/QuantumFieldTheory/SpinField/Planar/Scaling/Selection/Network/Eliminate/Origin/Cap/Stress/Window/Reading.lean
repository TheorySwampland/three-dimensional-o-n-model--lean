module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Clock

/-! Exterior magnetic windows with a fixed ordered list of moving stress entries.
Each stress entry carries the cube of the physical wall radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation MeasureTheory
open Thermal.Exclusion.Delete.Exterior.Shell (Slots)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (chart)
open Planar.Stress.Multiple.Expansion.Window (Table)

def reading (Λ : Mobius.Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Mobius.Table)
    {ι : Type} [Fintype ι] (A : Table ι) (R : ℝ) (u : Slots) (ρ t : ℝ) : ℝ :=
  ∑ j, A.coeff j * ∫ x : Config 2 (A.term j).n,
    (∏ k, (A.term j).f k (x k)) * (R ^ 3) ^ u.length *
      mean Λ Δ W
        (Fin.append (fun i => .inr (u.get i).2) (fun k => .inl ((A.term j).l k)))
        (Fin.append (fun i => R • chart ρ t (u.get i).1) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
