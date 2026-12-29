module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Boundary

/-! Boundary kernels in coordinates centered at a single insertion.
The linear dilation is separated from a time-odd remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Ward.Detector (point)
open Trace.Motion (special)
open Stress.Fixed.Construction.Displacement renaming step → axis

def offsets (m : ℕ) := box (2*m+1) \ box (m-1)

def linear (a : Spacing) (j : Fin 3) (z : Site) : ℝ := point a z j

def increment (a : Spacing) (p : Point 2) (j : Fin 3) (z : Site) : ℝ :=
  special.field (p + point a z) j - special.field p j

def remainder (a : Spacing) (p : Point 2) (j : Fin 3) (z : Site) : ℝ :=
  increment a p j z - special.weight p * linear a j z

def kernel (a : Spacing) (m : ℕ) (f : Fin 3 → Site → ℝ) (i j : Fin 3) (z : Site) : ℝ :=
  (a.val⁻¹ / 2) * ((Contact.cut m (z + axis i) - Contact.cut m z) * f j (z + axis i) -
    (Contact.cut m (z - axis i) - Contact.cut m z) * f j (z - axis i))

theorem kernel_split (a : Spacing) (m : ℕ) (p : Point 2) (i j : Fin 3) (z : Site) :
    kernel a m (increment a p) i j z =
      special.weight p * kernel a m (linear a) i j z + kernel a m (remainder a p) i j z := by
  simp only [kernel,remainder]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
