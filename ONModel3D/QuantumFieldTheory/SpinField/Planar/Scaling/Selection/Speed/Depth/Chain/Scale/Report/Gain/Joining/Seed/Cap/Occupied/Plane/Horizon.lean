module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Deletion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Bound the size of every erased physical location relative to the actual inversion radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Finset
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Occupied.Mirror (district distant)
open Kelvin (anchor)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F : Frame κ} {U : ℝ} {K m R N n β : ℕ} {i z : Site}
    {V X : Finset Site} {v : Lens.View F (anchor z N) (Kelvin.size m R N).val}

local notation "ρ₀" => Subtype.val (Kelvin.size m R N)
local notation "μ₀" => Recovery.Letter.Bump.mesh
local notation "δ₀" => 2*(Lens.depth F U+1)

open Critical (mem_box_norm)
open StatisticalMechanics (mem_move)
open Recovery.Layer.Band.Tree (width_combine)

theorem radius_lower (m R N : ℕ) : (μ₀ N).val ≤ (Kelvin.size m R N).val := by
  have h : width m ≤ width (Square.size (m+R+1)) := by
    rw [Square.size,width_combine,show width 2 = 5 by decide]
    unfold width
    omega
  have h₀ : 1 ≤ Inversion.ratio m (Square.size (m+R+1)) := by
    rw [Inversion.ratio,le_inv_mul_iff₀ (Nat.cast_pos.mpr (width_pos m)),mul_one]
    exact Nat.cast_le.mpr h
  exact le_mul_of_one_le_right (μ₀ N).property.le h₀

theorem lattice_radius (ht : 60*(1/(n:ℝ)) < (β:ℝ)^3*(μ₀ N).val) (m R : ℕ) :
    1/(n:ℝ) ≤ (β:ℝ)^3*(Kelvin.size m R N).val := by
  have h := mul_le_mul_of_nonneg_left (radius_lower m R N) (show (0:ℝ) ≤ (β:ℝ)^3 by positivity)
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 60)).trans
    (ht.le.trans h)

theorem deleted_distance (N : ℕ) (hi : i ∈ deleted V z K m R) :
    ‖Stair.point N i - anchor z N‖ ≤ ((K:ℝ)+1) * width m * (Kelvin.size m R N).val := by
  have hh := (mem_inter.mp hi).2
  have hd : i-z ∈ box (Square.erase K (m+R+1)) := by
    rw [← mem_move z (i-z),add_comm z (i-z),sub_add_cancel]
    exact hh
  have he : Stair.point N i - anchor z N = Stair.point N (i-z) := by
    change (width N:ℝ)⁻¹ • embed i - (width N:ℝ)⁻¹ • embed z =
      (width N:ℝ)⁻¹ • embed (i-z)
    rw [map_sub,smul_sub]
  rw [he,Stair.norm_point]
  have hn : 0 < (width N:ℝ) := Nat.cast_pos.mpr (width_pos _)
  refine (div_le_div_of_nonneg_right (mem_box_norm.mp hd) hn.le).trans_eq ?_
  have hm : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  change (Square.erase K (m+R+1):ℝ)/(width N:ℝ) =
    ((K:ℝ)+1) * width m * ((width N:ℝ)⁻¹ * ((width m:ℝ)⁻¹ * width (Square.size (m+R+1))))
  rw [Square.erase,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
