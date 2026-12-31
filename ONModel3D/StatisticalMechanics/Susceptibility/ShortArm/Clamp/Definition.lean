module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Definition

/-! Boundary data for the strong wall comparison. The profile can have
nonzero field on every coordinate axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm

open ExternalField (Profile axial unit)
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {K : Type} [Fintype K]

namespace Clamp

structure Data (β : ℝ) (j : Fin N) (h : ℝ) (r : ℕ) (w : Profile N)
    (J : K → ↥(box r) → ℝ) : Prop where
  field : ∀ x ∈ box r, ∀ i, |w x i - axial j h x i| ≤ 6*β
  inner : ∀ x ∈ box r, rad x < r → w x = axial j h x
  nonneg : ∀ k x, 0 ≤ J k x
  bound : ∀ x, ∑ k, J k x ≤ 6*β
  support : ∀ k x, rad x.val < r → J k x = 0

def good (j : Fin N) (n r : ℕ) : Set (Pattern N (box r)) :=
  {σ | ∀ i ∈ Wire.face r, ‖(σ i).val - (unit j).val‖ ≤ 1/(n:ℝ)^40}

def action (β : ℝ) (a j : Fin N) (n r : ℕ) (w : Profile N) (J : K → ↥(box r) → ℝ) :=
  Wall.add (Wire.action β a (box r) w J) j (Wire.face r) ((n:ℝ)^200)

def base (β : ℝ) (j : Fin N) (h : ℝ) (n r : ℕ) :=
  Wall.add (ExternalField.action β (box r) (axial j h) 0) j (Wire.face r) ((n:ℝ)^200)

end Clamp

theorem Wire.Data.clamp {β h : ℝ} {a j : Fin N} {r : ℕ} {w : Profile N}
    {J : K → ↥(box r) → ℝ} (hw : Wire.Data β a j h r w J) : Clamp.Data β j h r w J :=
  ⟨hw.field,hw.inner,hw.nonneg,hw.bound,hw.support⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm
end
