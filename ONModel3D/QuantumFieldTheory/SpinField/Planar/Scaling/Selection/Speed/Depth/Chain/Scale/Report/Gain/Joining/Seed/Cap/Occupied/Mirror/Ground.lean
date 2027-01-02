module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Reflected
import Mathlib.Tactic.Linarith

/-! Retain the full deletion margin when using a chart. Only the smaller two-width margin is needed for decoding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Network Network.Flow Finset Critical
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Period.Magnetic.Placement (Layout)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m R K N n : ℕ} {v i : Site}
    {u b B : ℝ} {L : Layout F u b n}

def district (m R : ℕ) (v : Site) (N K : ℕ) :=
  {x : Point 2 | K * (width (Square.size (m+R+1)):ℝ) ≤ ‖(width N:ℝ) • x - embed v‖}

theorem unpack (hk : 2 ≤ K) (h : Occupied.Exterior.Inside (district m R v N K) B L) :
    Occupied.Exterior.Inside (exterior m R v N) B L := by
  refine ⟨h.scale,fun i x hx => ?_⟩
  have hs : (2:ℝ) ≤ K := Nat.ofNat_le_cast.mpr hk
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans (h.points i x hx)

theorem distant (hi : i-v ∉ box (Square.erase K (m+R+1))) {x : Point 2}
    (hx : ‖(width N:ℝ) • x - embed i‖ ≤ 1/2) : x ∈ district m R v N K := by
  have he := norm_sub_le (embed i - (width N:ℝ) • x) (embed v - (width N:ℝ) • x)
  rw [sub_sub_sub_cancel_right,← map_sub,embed_norm,norm_sub_rev (embed i),
    norm_sub_rev (embed v)] at he
  have hl : (↑(Square.erase K (m+R+1)) : ℝ) < ‖i-v‖ :=
    lt_of_not_ge (fun h => hi (mem_box_norm.mpr h))
  rw [Square.erase,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hl
  have hp : (1:ℝ) ≤ width (Square.size (m+R+1)) := Nat.one_le_cast.mpr (width_pos _)
  change (K:ℝ) * _ ≤ _
  linarith only [hx,he,hl,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
