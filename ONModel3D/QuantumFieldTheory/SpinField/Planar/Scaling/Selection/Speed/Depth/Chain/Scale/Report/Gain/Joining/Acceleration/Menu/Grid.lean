module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximate a point of the inner eighth of a block by an
actual child. The site remains in the inner half of the integer
box, so the same choice tolerates a growing boundary strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide}
    {m j n : ℕ}

def rounded (m : ℕ) (z : Point 2) := nearest ((width m:ℝ) • z)

theorem nearest_error (m : ℕ) (z : Point 2) :
    ‖(width m:ℝ) • z - embed (rounded m z)‖ ≤ 1 := by
  have hu := phase_mem ((width m:ℝ) • z)
  have hv := Stress.Fixed.Construction.Mesh.Root.norm_offset_le (Stress.Fixed.Construction.Mesh.Root.phase ((width m:ℝ) • z))
  rw [Stress.Fixed.Construction.Mesh.Root.offset,Set.indicator_of_mem hu] at hv
  exact hv

theorem rounded_inner (hm : 8 ≤ m) {z : Point 2} (hz : ‖z‖ ≤ 1/8) :
    rounded m z ∈ box (m/2) := by
  have hw : (width m:ℝ) ≤ 8*((m/2:ℕ):ℝ)+(-8:ℝ) := by
    have he : (width m:ℝ)+8 ≤ 8*((m/2:ℕ):ℝ) := by
      exact_mod_cast (by unfold width; omega : width m + 8 ≤ 8*(m/2))
    linarith only [he]
  rw [mem_box_norm,← embed_norm]
  have hu := norm_le_norm_sub_add (embed (rounded m z)) ((width m:ℝ) • z)
  rw [norm_sub_rev,norm_smul_of_nonneg (Nat.cast_nonneg _)] at hu
  linarith only [hw,hu,nearest_error m z,mul_le_mul_of_nonneg_left hz
    (Nat.cast_nonneg (α := ℝ) (width m))]

def node (m : ℕ) (z : Point 2) : Grid m :=
  if h : rounded m z ∈ box (m/2) then
    ⟨rounded m z,Critical.Cut.box_subset (Nat.div_le_self m 2) h⟩ else
    ⟨0,mem_box_norm.mpr (by rw [norm_zero]; positivity)⟩

theorem node_inside (m : ℕ) (z : Point 2) : (node m z).val ∈ box (m/2) := by
  unfold node
  split
  · assumption
  exact mem_box_norm.mpr (by rw [norm_zero]; positivity)

variable {ι : Type} {l : Filter ι}

theorem node_limit {m : ι → ℕ} (hm : Tendsto (fun i => (width (m i):ℝ)) l atTop)
    {z : Point 2} (hz : ‖z‖ ≤ 1/8) :
    Tendsto (fun i => Stair.point (m i) (node (m i) z).val) l (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_inv_atTop_zero.comp hm)
  filter_upwards [hm.eventually_ge_atTop 17] with i hi
  have hi' : 8 ≤ m i := by
    have : 17 ≤ width (m i) := by exact_mod_cast hi
    unfold width at this
    omega
  have ht : (0:ℝ) < width (m i) := Nat.cast_pos.mpr (width_pos (m i))
  rw [node,dite_eq_left (rounded_inner hi' hz),Stair.point,norm_sub_rev]
  change ‖z - _‖ ≤ (width (m i):ℝ)⁻¹
  calc
    _ = ‖(width (m i):ℝ)⁻¹ • ((width (m i):ℝ) • z - embed (rounded (m i) z))‖ := by
      rw [smul_sub,inv_smul_smul₀ ht.ne']
    _ ≤ _ := by
      rw [norm_smul_of_nonneg (inv_pos.mpr ht).le]
      exact mul_le_of_le_one_right (inv_pos.mpr ht).le (nearest_error _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
