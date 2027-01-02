module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Point
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the physical shell with the actual lattice address, retaining its lower and upper radii after rounding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

open Lag.Puncture.Tile (piece mem_piece)
open Letter.Period.Magnetic.Recovery.Local.Grid (point tile)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)

def wall (F : Frame κ) (N : Tuning κ) (g : Spacing) (n : ℕ) : ℝ :=
  g.val * F.period^N.hollow * F.ratio.val^(n+1)

theorem wall_pos (F : Frame κ) (N : Tuning κ) (g : Spacing) (n : ℕ) :
    0 < wall F N g n := mul_pos (mul_pos g.property (pow_pos F.period_pos _))
      (pow_pos F.ratio.property _)

theorem shell_mem : z ∈ shell F N g n ↔
    wall F N g n ≤ radius z ∧ radius z < wall F N g n * F.ratio.val := by
  change g.val * F.period^N.hollow * F.ratio.val^(n+1) ≤ radius (z-0) ∧
    radius (z-0) < g.val * F.period^N.hollow * F.ratio.val^(n+1+1) ↔ _
  rw [sub_zero,pow_succ _ (n+1),← mul_assoc]
  rfl

theorem ratio (hf : Flow.Fit F) : 4096 ≤ F.ratio.val := hf.protect.trans hf.ratio_ge

theorem scaled_wall (F : Frame κ) (N : Tuning κ) (a g : Spacing) (n : ℕ) :
    wall F N g n / a.val = scale a g * F.period^N.hollow * F.ratio.val^(n+1) := by
  rw [scale,div_mul_eq_mul_div,div_mul_eq_mul_div,wall]

theorem beyond (F : Frame κ) (N : Tuning κ) (a g : Spacing) (n : ℕ) :
    scale a g * F.ratio.val^(n+1) ≤ wall F N g n / a.val := by
  rw [scaled_wall]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (scale_pos a g).le
    (one_le_pow₀ F.period_gt.le)) (pow_pos F.ratio.property _).le

theorem starts (hf : Flow.Fit F) (N : Tuning κ) (a g : Spacing) (n : ℕ) :
    4096*scale a g ≤ wall F N g n / a.val := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((ratio hf).trans
    (le_self_pow₀ F.ratio_ge (Nat.succ_ne_zero _))) (scale_pos a g).le).trans (beyond ..)

theorem nearest (a : Spacing) (z : Point 2) :
    |‖z‖ - a.val * ‖address a.val 0 z‖| ≤ a.val := by
  have hx : z ∈ piece a.val 0 (address a.val 0 z) := mem_piece.mpr rfl
  have hd := Letter.Period.Magnetic.Recovery.Local.Grid.distance a.property
    (show z-0 ∈ tile a.val (address a.val 0 z) from hx)
  have hh := (abs_norm_sub_norm_le _ _).trans hd
  rwa [sub_zero,point,norm_smul_of_nonneg a.property.le,embed_norm] at hh

structure Band (F : Frame κ) (N : Tuning κ) (a g : Spacing) (n : ℕ) (c : Site) : Prop where
  lower : wall F N g n / a.val ≤ 4*‖c‖
  upper : ‖c‖ ≤ 2*(wall F N g n / a.val)*F.ratio.val

theorem band (hf : Flow.Fit F) (h : 1 ≤ scale a g) (hz : z ∈ shell F N g n) :
    Band F N a g n (address a.val 0 z) := by
  have h₀ : 4*a.val ≤ wall F N g n :=
    (le_div_iff₀ a.property).mp (le_trans (by linarith only [h] : (4:ℝ) ≤ 4096*scale a g)
      (starts hf N a g n))
  obtain ⟨hl,hu⟩ := shell_mem.mp hz
  obtain ⟨ha,hb⟩ := abs_le.mp (nearest a z)
  constructor
  · rw [div_le_iff₀ a.property]
    linarith! only [hl.trans (Collision.Ring.radius_le_two_norm z),hb,h₀]
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ a.property]
  linarith! only [ha,(Collision.norm_le_radius z).trans_lt hu,h₀,wall_pos F N g n,
    le_mul_of_one_le_right (wall_pos F N g n).le F.ratio_ge]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
