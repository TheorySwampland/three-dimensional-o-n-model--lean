module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Near

/-! A translation of an inner sphere acts on an exterior test by
recentring. On the other side it acts by recentering its Kelvin
transform. These identities use the same radial chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
open QFTInfra.Foundation (radius)
open Cayley (Far)
variable {l : Spacing}
open Selection.Letter.Packet.Field
open Plane.Vertex (unit chart chamber_place remote_place inward_place outward_place
  chart_inner chart_outer chart_outside exterior_offset)
open Channel (record output exterior interiorRecord common)
open Shift (transport)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace
variable (s : Radial.System Q Δ) (j : Plane.Vertex.Joint Q)
    (d : Scalar.Law Q c Δ)

theorem outward (hu : l.val + radius u ≤ 1) (h : Local Δ u l.val f g)
    (hf : Far f) (hg : Far g) :
    (transport s j u l unit).adjoint (output s false hf) = output s false hg := by
  let Y : Radial.exterior s u l := ⟨_,remote_place s u l (exterior s false hg).property⟩
  have he : Y.val = (exterior s false hf).val := placed s h
  have hy : Radial.outward s u l Y = output s false hg :=
    outward_place s u l (exterior s false hg)
  refine ext_inner_left ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,← Shift.mode s j hu v,← hy]
  change ⟪Radial.inward s 0 unit (Mode.insert s j hu v),Radial.outward s 0 unit
    (exterior s false hf)⟫ = _
  rw [← Radial.pairing,← chart_outer s u l j v Y,he]
  rfl

theorem enclosing (hu : l.val + radius u ≤ 1)
    (X : Radial.interior Q u l) (Y : Radial.interior Q 0 unit) (he : X.val = Y.val) :
    transport s j u l unit (Radial.inward s u l X) = Radial.inward s 0 unit Y := by
  refine ext_inner_right ℝ fun v => ?_
  let Z : Radial.exterior s u l :=
    ⟨_,exterior_offset s (chart_outside s 0 unit j v) (by rw [sub_zero]; exact hu)⟩
  rw [← Shift.mode s j hu (Radial.inward s u l X)]
  change ⟪Radial.inward s 0 unit (Mode.insert s j hu (Radial.inward s u l X)),v⟫ = _
  rw [← chart_inner s 0 unit j v,← chart_inner s 0 unit j v,← he]
  exact (chart_outer s u l j _ Z).trans (Radial.pairing s u l X Z).symm

theorem inward (hu : l.val + radius u ≤ 1)
    (h : Local Δ u l.val (Cayley.radial d f) (Cayley.radial d g))
    (hf : Far f) (hg : Far g) :
    transport s j u l unit (output s false hg) = output s false hf := by
  let Z := interiorRecord s d false hg
  let X : Radial.interior Q u l := ⟨_,chamber_place s u l Z.property⟩
  have he : X.val = (interiorRecord s d false hf).val := placed s h
  have hm : Radial.inward s u l X = output s false hg :=
    (inward_place s u l Z).trans (common s d false hg)
  rw [← hm,← common s d false hf]
  exact enclosing s j hu X _ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
