module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Pixel
import Mathlib.Tactic.Linarith

/-! Measure how far a smaller closed block lies inside a fixed older block. The depth is positive only in its own ancestor and is Lipschitz in the fine site. -/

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

def depth (m i j : ℕ) (q z : Site) : ℝ :=
  max 0 ((((width m:ℝ)^j - (width m:ℝ)^i)/2) -
    ‖(width m:ℝ)^i • embed z - (width m:ℝ)^j • embed q‖)

theorem nonnegative (m i j : ℕ) (q z : Site) : 0 ≤ depth m i j q z :=
  le_max_left ..

theorem identifies (hi : i ≤ j) (h : 0 < depth m i j q z) :
    ancestor m (j-i) z = q := by
  have hb : 0 < W₀ := Nat.cast_pos.mpr (width_pos m)
  have hn : W₀^(j-i) ≠ 0 := (pow_pos hb _).ne'
  let a := (W₀^(j-i))⁻¹ • embed z
  have ha : ‖W₀^(j-i) • a - embed z‖ < 1/2 := by
    unfold a
    rw [smul_inv_smul₀ hn,sub_self,norm_zero]
    exact one_half_pos
  by_contra hq
  have hh := Shield.Zoom.pixel_far ha hq
  have hu : W₀^j • a = W₀^i • embed z := by
    unfold a
    rw [show W₀^j = W₀^i*W₀^(j-i) from (congrArg (fun k : ℕ => W₀^k) (Nat.add_sub_of_le hi).symm).trans
      (pow_add W₀ i (j-i)),mul_smul,smul_inv_smul₀ hn]
  have hd := mul_lt_mul_of_pos_left hh (pow_pos hb j)
  rw [← norm_smul_of_nonneg (pow_pos hb j).le,smul_sub,hu] at hd
  have he := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  linarith only [he,hd,pow_pos hb i]

theorem move_le (hH : ‖x-y‖ ≤ H) (q : Site) :
    depth m i j q x ≤ depth m i j q y + W₀^i * H := by
  have hb : 0 < W₀ := Nat.cast_pos.mpr (width_pos m)
  have hn := mul_le_mul_of_nonneg_left hH (pow_pos hb i).le
  rw [← embed_norm,map_sub,← norm_smul_of_nonneg (pow_pos hb i).le,smul_sub] at hn
  have ht := norm_sub_le_norm_sub_add_norm_sub (W₀^i • embed y) (W₀^i • embed x) (W₀^j • embed q)
  rw [norm_sub_rev (W₀^i • embed y) (W₀^i • embed x)] at ht
  unfold depth
  refine max_le (add_nonneg (le_max_left ..)
    (mul_nonneg (pow_pos hb i).le ((norm_nonneg _).trans hH))) ?_
  exact le_trans (b := (W₀^j - W₀^i)/2 - ‖W₀^i • embed y - W₀^j • embed q‖ + W₀^i * H)
    (by linarith only [hn,ht]) (add_le_add_left (le_max_right ..) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
