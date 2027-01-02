module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Torque.Result
import Mathlib.Tactic.Ring

/-! There is no conserved axial primary of integer spin at least three in the inversion-even one-colour sector of a single conformal magnetic cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open Critical NonGaussian QFTInfra.CFT
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Stress.Insertion.Radial (Primary angles spatial)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ}
local notation "G" => Stress.magneticExtension (normalizedKernel Q)

theorem higher (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    {m : ℕ} (hm : 3 ≤ m) (v : Primary G Δ ((m:ℝ)+1))
    (he : (angles s.geometry.conformal s.geometry.bounded ((m:ℝ)+1)).C v =
      ((m:ℝ)*(m+1)) • v)
    (hz : (angles s.geometry.conformal s.geometry.bounded ((m:ℝ)+1)).Z v = 0)
    (hmv : v.val ∈ Visibility.monochrome Q Δ) (hv : spatial G Δ (-1) v.val = v.val) :
    v = 0 := by
  have hk : 2 ≤ m-1 := by omega
  have hq : (m:ℝ) = ((m-1:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    ring
  exact pair hν hS hp hQ s hm v he hz (Torque.two s hν hS hp hQ hk hq he hz hmv hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
