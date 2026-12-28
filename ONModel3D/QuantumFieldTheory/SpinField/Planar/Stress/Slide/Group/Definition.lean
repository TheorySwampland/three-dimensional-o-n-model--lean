module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Definition

/-!
# The six arms and the separated deletion estimate

The signs record the outward orientation. The mixed estimate is used
for fixed finite families of blocks and zero, one or two local insertions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open Filter MeasureTheory Construction.WallGate

abbrev Arm := Fin 3 × Bool

def coord (i : Arm) (x : Site) : ℤ :=
  if i.2 then x i.1 else -x i.1

def MixedBound (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ (K L : Type) [Fintype K] [Fintype L] (c : ℝ), 0 < c →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Door.Mixed ν K L c C n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
