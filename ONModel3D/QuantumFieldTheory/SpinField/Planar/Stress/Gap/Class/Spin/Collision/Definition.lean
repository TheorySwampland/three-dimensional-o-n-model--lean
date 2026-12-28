module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Cut

/-! The same punctured annulus with the first or second tensor at its
center. Keeping the exterior insertion at the last coordinate center
lets both limiting fluxes use a physical lattice mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Stress.Collision

variable {E ι : Type}

def direct (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (ρ : E → ι)
    (F : Fin 3 → Fin 3 → E) (y : ι) (r : ℝ) : Diagram :=
  fun i j k l u => r ^ 3 / 2 * H 3 ![τ (i,j),ρ (F k l),y] ![r • u,0,axis 2]

def reverse (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (ρ : E → ι)
    (F : Fin 3 → Fin 3 → E) (y : ι) (r : ℝ) : Diagram :=
  fun i j k l u => r ^ 3 / 2 * H 3 ![τ (k,l),ρ (F i j),y] ![0,-(r • u),axis 2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
