module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Encoded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Direct

/-! A lone ordinary support contributes exactly one first-round label, independently of the support size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)
variable {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

namespace Terms
variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

variable {i : Finset (Cell (n*b))}

theorem lone (hi : i ∈ active (n*b) A ha) :
    ({.inl i} : Cluster (n*b)) ∈ source n b A ha :=
  mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (inl_mem_disjSum.mpr hi)),
    Geometry.single _⟩

theorem unique (hi : i ∈ active (n*b) A ha) :
    Space.Label.index (g := x.layer) (h := y.layer) (registration x y w) i =
      {({.inl i} : Cluster (n*b))} :=
  route_fiber w.anchor w.positive (lone hi)

theorem direct_read (hi : i ∈ active (n*b) A ha) (v : Body (n*b) ha (Common E)) :
    (q.encoded x y m he).run ({.inl i} : Cluster (n*b))
        ((canvas (n*b) ha).extend (fun _ => Common E) v) =
      embed _ (extra b p D • q.value x y m he v ({.inl i} : Cluster (n*b))) := by
  have hj : ({.inl i} : Cluster (n*b)) ∈ (registration x y w).domain := lone hi
  have hs : i ∈ x.layer.S := hi
  have h := (x.axis m he).direct (q.parameters x) (q.process x y) le_rfl v hj hs rfl
  exact h

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
