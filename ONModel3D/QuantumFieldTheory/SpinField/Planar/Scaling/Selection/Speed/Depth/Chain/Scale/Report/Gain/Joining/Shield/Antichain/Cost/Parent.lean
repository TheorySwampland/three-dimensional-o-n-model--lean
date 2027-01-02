module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Core
import Mathlib.Tactic.Linarith

/-! Silent ascents cannot increase the depth. Every child actually used by a central stencil has a full layer of clearance inside its parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Translation.Placement (ancestor)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center index tile_dist index_mem)
open scoped Classical

variable {H r u δ : ℝ} {m i j : ℕ} {x y z q : Site}
    {U V Y Z Q : Finset Site}
local notation "W₀" => (width m : ℝ)

set_option maxHeartbeats 800000

theorem parent_le (q z : Site) :
    depth m (i+1) j q (index 0 m z) ≤ depth m i j q z := by
  have hb : 0 < W₀ := Nat.cast_pos.mpr (width_pos m)
  have hx := tile_dist (index_mem 0 m z)
  rw [dist_eq_norm,← embed_norm,map_sub,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ] at hx
  have hu := mul_le_mul_of_nonneg_left hx (pow_pos hb i).le
  rw [← norm_smul_of_nonneg (pow_pos hb i).le,smul_sub,smul_smul,← pow_succ] at hu
  have hv := norm_sub_le_norm_sub_add_norm_sub (W₀^i • embed z)
    (W₀^(i+1) • embed (index 0 m z)) (W₀^j • embed q)
  have he : W₀^(i+1) = W₀^i*(2*(m:ℝ)+1) := by
    rw [pow_succ]
    simp [width]
  unfold depth
  exact max_le_max le_rfl (by linarith only [hu,hv,he])

open Letter.Period.Magnetic.Packing (Grid)
open Precision.Circuit.Roster (Core)
open Calibration.Parent (address)
variable {J : Finset (Grid m)}

theorem child_depth (hc : Core H J) (hH : 1 ≤ H) (q : Site) {d : Grid m} (hd : d ∈ J) :
    W₀^i ≤ depth m i (i+1) q (address q d) := by
  have hb : 0 < W₀ := Nat.cast_pos.mpr (width_pos m)
  have hx := hc q d hd
  rw [dist_eq_norm,← embed_norm,map_sub,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ] at hx
  have hu := mul_le_mul_of_nonneg_left
    (show ‖embed (address q d) - W₀ • embed q‖ + 1 ≤ (m:ℝ) by linarith only [hx,hH])
    (pow_pos hb i).le
  rw [mul_add,mul_one,← norm_smul_of_nonneg (pow_pos hb i).le,smul_sub,smul_smul,
    ← pow_succ] at hu
  have he : W₀^(i+1) = W₀^i*(2*(m:ℝ)+1) := by
    rw [pow_succ]
    simp [width]
  exact le_max_of_le_right (by linarith only [hu,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
