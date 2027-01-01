module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Live
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Table

/-! The complete uncompressed input for one parent uses all sites in
the enlarged active cube, including sites not seen by the original
kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset Function
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (Grading tile mesh_pos center center_gap zone site site_mem vacuum)
open Packing (Grid gap nearest nearest_le grid_lower)
open Initial.Place (act stack_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Mark.Tree (nodes)
open Physical (Block)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m : ℕ} {u γ t : ℝ} {η : Wide}

structure Buffer (F : Frame κ) (m : ℕ) (u v t : ℝ) where
  b : Block F m u t
  w : Width F u v
  unit : (tile F m 1).val ≤ 1
  margin : t + (tile F m 1).val*u ≤ u

namespace Buffer

variable {v : ℝ} (p : Buffer F m u v t) (a : Grid m)

def size {F : Frame κ} (a : Grid m) (i : Grid m) := tile F m (if i = a then 1 else 0)
def room {u v : ℝ} (a : Grid m) (i : Grid m) := if i = a then v else u

theorem ratio : (tile F m 1).val = (tile F m 0).val * F.ratio.val := by
  change F.ratio.val^1 / _ = F.ratio.val^0 / _ * _
  rw [pow_zero,pow_one,div_mul_eq_mul_div,one_mul]

include p

theorem away (i j : Grid m) (hne : i ≠ j) :
    (size (F := F) a i).val*room (u := u) (v := v) a i +
      (size (F := F) a j).val*room (u := u) (v := v) a j ≤ (width m:ℝ)⁻¹ := by
  have hb := (tile F m 0).property.le
  rw [← Report.tile_zero (F := F)]
  unfold size room
  by_cases hi : i = a
  · have hj : j ≠ a := fun he => hne (hi.trans he.symm)
    rw [ite_eq_left hi,ite_eq_left hi,ite_eq_right hj,ite_eq_right hj,ratio,mul_assoc,← mul_add]
    exact mul_le_of_le_one_right hb p.w.edge
  rw [ite_eq_right hi,ite_eq_right hi]
  by_cases hj : j = a
  · rw [ite_eq_left hj,ite_eq_left hj,ratio,mul_assoc,add_comm,← mul_add]
    exact mul_le_of_le_one_right hb p.w.edge
  rw [ite_eq_right hj,ite_eq_right hj,← mul_add]
  exact mul_le_of_le_one_right hb (by linarith only [p.b.small])

omit p

def layout : Layout F u (zone m t).card where
  center i := Report.center (site (zone m t) i)
  scale i := size (F := F) a (site (zone m t) i)
  room i := room (u := u) (v := v) a (site (zone m t) i)
  small i := by
    unfold size
    split
    · exact p.unit
    rw [Report.tile_zero]
    exact p.b.grading.fine.trans p.b.grading.small
  period _ := p.b.grading.tuned _
  inside i := by
    have ht := (mem_filter.mp (site_mem (zone m t) i)).2
    unfold size room
    split
    · exact (add_le_add ht (mul_le_mul_of_nonneg_left p.w.le (tile F m 1).property.le)).trans p.margin
    exact (add_le_add ht le_rfl).trans p.b.edge
  apart i j hij := by
    rw [center_gap]
    exact (p.away a _ _ ((Report.site_inj _).ne hij)).trans
      ((grid_lower _ _).trans (nearest_le _ _ _ (site_mem (zone m t) j)
        ((Report.site_inj _).ne hij.symm)))

end Buffer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
