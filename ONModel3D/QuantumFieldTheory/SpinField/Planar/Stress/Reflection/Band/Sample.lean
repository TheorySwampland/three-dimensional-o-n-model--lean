module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Kernel

/-! The sign expansion on a complete finite volume, with both spin coordinates represented as vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path
open Construction.WallGate

variable {Ω : Finset Site}

def full (Ω : Finset Site) : Model Ω ∅ ∅ where
  owner _ x := x
  left _ _ h := h
  right _ _ h := h
  inside _ _ _ := rfl
  coeff _ _ := 1
  bound _ _ := ⟨zero_le_one, le_rfl⟩
  unit _ _ _ := rfl

def flat (ω : BondState Ω) (e : Bond Ω) : Bool := ω e.1 e.2

def strength (u : Pattern 2 Ω) (e : Bond Ω) : ℝ :=
  betaChi * |(u (Angle.start Ω e.2)).val e.1| * |(u (Angle.stop Ω e.2)).val e.1|

def jointWeight (u : Pattern 2 Ω) (ω : BondState Ω) : ℝ :=
  (∏ e : Bond Ω, edge (strength u e) (flat ω e)) * (graph (full Ω)).multiplicity (flat ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
