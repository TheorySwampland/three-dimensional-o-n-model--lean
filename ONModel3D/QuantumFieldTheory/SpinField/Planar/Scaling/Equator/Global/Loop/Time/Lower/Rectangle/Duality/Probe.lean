module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Dual

/-! The four physical probes on the inner open cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Average.Defect (Layout)
open Light.Slab

/-- Translate the lower strip, and reflect the width coordinate in the second cell. -/
def probePose (g : Layout) (i : Inner.Slot) : Plate.Pose where
  e := Equiv.refl _
  σ := fun j => decide (j = 0 ∧ i.1 ≠ 0)
  a := fun j => if j = 0 then
    if i.1 = 0 then g.shift 0 else 2*(g.d.val : ℤ)-1-g.shift 0
    else g.shift 1-((g.b₀.val/2 : ℕ) : ℤ)

/-- Each reflection conjugates both the probe reading and its time filter. -/
def probes {n : ℕ} (g : Layout) (P : Plate.Probe n) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) :
    Inner.Family n where
  probe := fun i => if i.1 = i.2 then P else P.conjugate
  pose := probePose g
  time := fun i => if i.2 = 0 then 2*(g.L : ℤ) else 6*(g.L : ℤ)-1
  rev := fun i => decide (i.2 ≠ 0)
  neg := fun i => decide (i.2 = 0)
  weight := fun i => if i.1 = i.2 then p else dual p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
