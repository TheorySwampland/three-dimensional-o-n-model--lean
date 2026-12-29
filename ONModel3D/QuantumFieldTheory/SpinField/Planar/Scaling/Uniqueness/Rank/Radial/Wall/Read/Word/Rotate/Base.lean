module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle

/-! A quarter turn of both lattice spin coordinates fixes the centered
heat observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

def phase : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

def turn : Spin.Frame := XY.spinMul phase

theorem turn_coord (v : SpinSpace 2) : turn v 0 = -v 1 := by
  have h : XY.complexCoord (turn v) = Complex.I * XY.complexCoord v :=
    XY.complexCoord.apply_symm_apply (XY.phaseMul phase (XY.complexCoord v))
  have hc (x : SpinSpace 2) :
      XY.complexCoord x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := rfl
  simpa [hc] using congrArg Complex.re h

def Stable (F : Thermal.Bond.Observable) : Prop :=
  ∀ σ, F (rotateConfig turn σ) = F σ

theorem stable_bond (ν : Thermal.Bond.State) : Stable (Thermal.Unit.U ν 0) := by
  intro σ
  simp only [Thermal.Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,bondValue_apply]
  exact congrArg (· - _) (turn.inner_map_map _ _)

theorem stable_one : Stable 1 := fun _ => rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
