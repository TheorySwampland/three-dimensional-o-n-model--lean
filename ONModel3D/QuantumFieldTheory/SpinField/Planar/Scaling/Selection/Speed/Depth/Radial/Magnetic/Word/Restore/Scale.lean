module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window

/-! Normalize the daughter sites by the fine spacing. The marker center and both physical cutoffs are independent of the refinement depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Filter Reference MeasureTheory
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window Fixed)
open Recovery.Strong.Magnetic (info info_le)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band.Tree (extent width_extent)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Meet.Mixing.Private (observe)
open Meet.Mixing (mean)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical

variable {m t n d k H N : ℕ} {u i : Site}

def cube (m t d : ℕ) (u : Site) : Set (Point 2) :=
  Metric.closedBall (embed (hub m (t+1) u)) (↑((width m)^(t+1)*d : ℕ) : ℝ)

def exterior (m t H N : ℕ) (u : Site) : Set (Point 2) :=
  cube m t N u \ cube m t H u

theorem extent_growth (hm : 1 ≤ m) : Tendsto (extent m) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => n) ?_ tendsto_id
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [extent,Recovery.Layer.Band.Tree.combine]
    have he := Nat.mul_pos (show 0 < m from hm) (Block.width_pos (extent m n))
    omega

theorem scaled_hub (m t n : ℕ) (u : Site) :
    (width (extent m n):ℝ) • embed (hub m (t+1) u) =
      embed (hub m (t+1+(n+1)) u) := by
  rw [width_extent,hub,hub,pow_add (width m) (t+1) (n+1),mul_comm ((width m)^(t+1)),mul_smul]
  funext j
  simp [embed]

theorem embed_distance (i j : Site) : ‖embed i - embed j‖ = ‖i - j‖ := by
  rw [← embed_norm,show embed (i-j) = embed i - embed j by ext x; simp [embed]]

theorem unit_distance (m t n : ℕ) (u i : Site) :
    (width (extent m n):ℝ) *
      ‖Joining.Division.center (extent m n) i - embed (hub m (t+1) u)‖ =
      ‖i - hub m (t+1+(n+1)) u‖ := by
  have hp : 0 < (width (extent m n):ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  have he : (width (extent m n):ℝ) •
      (Joining.Division.center (extent m n) i - embed (hub m (t+1) u)) =
      embed i - embed (hub m (t+1+(n+1)) u) := by
    rw [Joining.Division.center,smul_sub,smul_inv_smul₀ hp.ne',scaled_hub]
  rw [← embed_distance,← he,norm_smul,Real.norm_of_nonneg hp.le]

theorem center_mem :
    Joining.Division.center (extent m n) i ∈ cube m t d u ↔
      i ∈ window ((width m)^(t+1+(n+1))*d) (hub m (t+1+(n+1)) u) := by
  have hp : 0 < (width (extent m n):ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  rw [cube,Metric.mem_closedBall,dist_eq_norm,window,Block.mem_move_box,
    ← mul_le_mul_iff_right₀ hp,unit_distance]
  simp only [width_extent,Nat.cast_mul,Nat.cast_pow,pow_add]
  rw [mul_left_comm]
  simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
