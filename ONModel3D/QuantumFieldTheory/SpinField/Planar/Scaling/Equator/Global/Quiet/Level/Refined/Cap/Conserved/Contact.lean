module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
import Mathlib.Tactic.Linarith

/-! A passive axial primary with zero force and torque is zero on any
one conformal cluster. No full field limit is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open Critical NonGaussian MeasureTheory QFTInfra.CFT
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Eliminate.Origin.Cap.Traction (exists_stress_of_scales)
open Stress.Insertion.Radial (Primary angles)
open Stress.Insertion.Radial.Mirror (RigidZero)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ s : ℝ}
local notation "G" => Stress.magneticExtension (normalizedKernel Q)

theorem contact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (u : System Q Δ)
    (v : Primary G Δ (s+1)) (hs : 2 ≤ s)
    (he : (angles u.geometry.conformal u.geometry.bounded (s+1)).C v = (s*(s+1)) • v)
    (hz : (angles u.geometry.conformal u.geometry.bounded (s+1)).Z v = 0)
    (hr : RigidZero G Δ (fun i j =>
      (panel (angles u.geometry.conformal u.geometry.bounded (s+1)) s v i j).val)) :
    v = 0 := by
  obtain ⟨T,hT,_⟩ := exists_stress_of_scales hν hS hp hQ
    (Selection.Meet.Restart.scales u.covariance) u
  let A := angles u.geometry.conformal u.geometry.bounded (s+1)
  let V := fun i j => (panel A s v i j).val
  have hb : 3 ≤ s+1 := by linarith only [hs]
  refine detect u.geometry.conformal u.geometry.bounded (by linarith only [hs]) he hz ?_
  exact Comparison.contact (Comparison.physical u) hT.covariant hT.charges hb
    (lt_add_one _) (u.finite _) V (fun i j => congrArg Subtype.val (panel_symmetric A i j))
    (fun i j => (panel A s v i j).property.1) (A.X v).property hr (by decide)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
