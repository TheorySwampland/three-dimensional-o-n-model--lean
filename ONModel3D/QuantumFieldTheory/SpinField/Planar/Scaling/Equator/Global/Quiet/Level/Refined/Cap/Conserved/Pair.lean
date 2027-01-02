module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Contact
import Mathlib.Tactic.Linarith

/-! A nonzero conserved axial primary of integral spin at least three has a nonzero force or torque on a pair of magnetic points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open Critical NonGaussian MeasureTheory QFTInfra.CFT
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Stress.Insertion.Radial (Primary angles)

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}
local notation "G" => Stress.magneticExtension (normalizedKernel Q)

theorem pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    {m : ℕ} (hm : 3 ≤ m) (v : Primary G Δ ((m:ℝ)+1))
    (he : (angles s.geometry.conformal s.geometry.bounded ((m:ℝ)+1)).C v =
      ((m:ℝ)*(m+1)) • v)
    (hz : (angles s.geometry.conformal s.geometry.bounded ((m:ℝ)+1)).Z v = 0)
    (ht : Flux.Two G Δ ((m:ℝ)+1) (fun i j =>
      (panel (angles s.geometry.conformal s.geometry.bounded ((m:ℝ)+1)) (m:ℝ) v i j).val)) :
    v = 0 := by
  have hk : 2 ≤ m := (by decide : 2 ≤ 3).trans hm
  have hq : (m:ℝ) = ((m-2:ℕ):ℝ)+2 := by rw [Nat.cast_sub hk]; push_cast; ring
  exact contact hν hS hp hQ s v (by exact_mod_cast hk) he hz
    (Shell.rigid s hν hS hp hQ hq v he hz ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
