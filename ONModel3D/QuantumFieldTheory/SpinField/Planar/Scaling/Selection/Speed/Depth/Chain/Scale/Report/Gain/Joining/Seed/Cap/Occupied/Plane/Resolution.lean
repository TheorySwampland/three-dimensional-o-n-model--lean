module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Scale
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fit the exact station spacing on a lattice with ninety-six spherical steps per coarse cell and the same registration model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center center_gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Recovery.Letter.Bump (mesh)
open Projection.Registration
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : ℝ} {M : Projection.Registration.Model F}
    {V : Finset Site} {N n : ℕ}

def resolution (N : ℕ) := 96 * width N

theorem resolution_pos (N : ℕ) : 0 < resolution N :=
  Nat.mul_pos (by decide) (width_pos _)

theorem resolution_step (N : ℕ) :
    96*(1/(resolution N:ℝ)) = (Recovery.Letter.Bump.mesh N).val := by
  change 96*(1/((96 * width N : ℕ):ℝ)) = (width N:ℝ)⁻¹
  rw [Nat.cast_mul,Nat.cast_ofNat,one_div,mul_inv_rev,mul_left_comm,mul_inv_cancel₀
    (by norm_num : (96:ℝ) ≠ 0),mul_one]

theorem grid (hd : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p) :
    Arm.GridUnit F 96 (resolution N) := by
  obtain ⟨p,hp⟩ := hd
  exact ⟨p,(resolution_step N).trans hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
