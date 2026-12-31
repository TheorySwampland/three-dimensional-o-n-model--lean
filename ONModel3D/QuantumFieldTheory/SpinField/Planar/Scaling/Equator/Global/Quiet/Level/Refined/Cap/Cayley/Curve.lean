module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Path

/-! At radius s in the base frame, keep the same exterior
insertion, normalize the coordinates, then turn back into the
positive quadrant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical MeasureTheory Real Filter Set Matrix
open QFTInfra.Foundation (Point)
open Cap.Scalar (Test Quadrant)
open scoped Classical

variable {Q : FieldLaw 2} {c Δ s : ℝ} (d : Scalar.Law Q c Δ)
    (a : Quadrant Q c)

def original := transform d (a.val.turn d.tilts a.property)

theorem exterior : Far (original d a) := far d (negative d a.property)

def tilted (hs : 0 < s) := transform d ((original d a).resize d.scales hs)

theorem turns (hs : s ∈ Ioc (0:ℝ) 1) : (tilted d a hs.1).Good (-(π/2)) :=
  turnable (low d (farther d (exterior d a) hs))

def curve (s : ℝ) : Quadrant Q c :=
  if hs : s ∈ Ioc (0:ℝ) 1 then
    ⟨(tilted d a hs.1).turn d.tilts (turns d a hs),
      (tilted d a hs.1).upright d.tilts (turns d a hs)⟩
  else a

theorem curve_eq (hs : s ∈ Ioc (0:ℝ) 1) :
    (curve d a s).val = (tilted d a hs.1).turn d.tilts (turns d a hs) := by
  rw [curve,dite_eq_left hs]

theorem read (hs : s ∈ Ioc (0:ℝ) 1) :
    ((curve d a s).val.turn d.tilts (curve d a s).property) = tilted d a hs.1 := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  change (curve d a s).val.f (tiltMatrix (-(π/2)) *ᵥ x) = _
  rw [curve_eq d a hs]
  change (tilted d a hs.1).f (tiltMatrix (- -(π/2)) *ᵥ (tiltMatrix (-(π/2)) *ᵥ x)) = _
  rw [tiltMatrix_cancel]

theorem first : curve d a 1 = a := by
  refine Subtype.ext (Test.ext (SchwartzMap.ext fun x => ?_))
  rw [curve_eq d a ⟨one_pos,le_rfl⟩]
  change (tilted d a one_pos).f (tiltMatrix (- -(π/2)) *ᵥ x) = _
  rw [tilted,Test.one,original,involution]
  change a.val.f (tiltMatrix (-(π/2)) *ᵥ (tiltMatrix (- -(π/2)) *ᵥ x)) = _
  rw [neg_neg,tiltMatrix_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
