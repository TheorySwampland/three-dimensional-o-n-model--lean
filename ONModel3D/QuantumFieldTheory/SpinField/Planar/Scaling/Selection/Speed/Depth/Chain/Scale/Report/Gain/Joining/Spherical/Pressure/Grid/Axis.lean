module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Axis

/-! Read the real support values with the actual spherical multiplicity and contact zones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Record
variable (q : Record n ha G)

open Reference Cost

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p c D H R C L : ℝ} {k : ℕ}
    (m : Gauge (canvas n ha) G E k b p c D H)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

instance finite : Fintype q.layer.X := inferInstanceAs (Fintype (Cell n))

def Even : Prop :=
  ∀ i ∈ (canvas n ha).live, ∀ x,
    m.read i (coordinate i (q.sign x)) = m.read i (coordinate i x)

def axis (he : q.Even m) : Cost.Axis q.layer m (zone A) where
  live := rfl
  volume := (size n).le
  adjacent _ _ := mem_zone (ha := ha)
  port := ⟨(canvas n ha).extend (fun _ => G),(canvas n ha).extend_bound (fun _ => G)⟩
  pick := fun i => coordinate i
  coordinate _ hi x := (Canvas.form (fun _ : Finset (Cell n) => G)).read_extension (canvas n ha) x hi
  even := he

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
