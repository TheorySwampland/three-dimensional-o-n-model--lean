module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.PixelTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every open pixel lies strictly inside the unit block of its actual integer ancestor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation (Point)
open Translation.Placement (ancestor)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center index tile_dist index_mem)

variable {m n : ℕ} {z s : Site} {x : Point 2}

theorem pixel_ancestor (h : ‖(width m:ℝ)^n • x - embed z‖ < 1/2) :
    ‖x - embed (ancestor m n z)‖ < 1/2 := by
  induction n generalizing z with
  | zero => simpa only [pow_zero,one_smul,ancestor] using h
  | succ n ih =>
    rw [ancestor]
    refine ih ?_
    have hp : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
    have hb := tile_dist (index_mem 0 m z)
    rw [dist_eq_norm,← embed_norm,map_sub,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ] at hb
    have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add_of_lt_of_le h hb)
    rw [pow_succ',mul_smul,← smul_sub,norm_smul_of_nonneg hp.le] at hh
    have he : 1/2 + (m:ℝ) = (width m:ℝ)*(1/2) := by
      simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      ring
    exact (mul_lt_mul_iff_right₀ hp).mp (hh.trans_eq he)

theorem pixel_far (h : ‖(width m:ℝ)^n • x - embed z‖ < 1/2)
    (ha : ancestor m n z ≠ s) : 1/2 < ‖x - embed s‖ := by
  have hh := pixel_ancestor h
  have hu := (Acceleration.Start.spacing ha).trans
    (norm_sub_le_norm_sub_add_norm_sub _ x _)
  rw [norm_sub_rev _ x] at hu
  linarith only [hh,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
