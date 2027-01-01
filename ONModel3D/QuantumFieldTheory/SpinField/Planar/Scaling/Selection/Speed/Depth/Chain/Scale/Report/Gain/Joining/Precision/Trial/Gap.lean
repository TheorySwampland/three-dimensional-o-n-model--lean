module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Discrete
import Mathlib.Tactic.Linarith

/-! The physical nearest-site choices leave room for an entire
replacement reading, uniformly on the finite list of inner words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Network Network.Flow Filter
open Network.Flow.Slot (scale scale_val Room)
open Acceleration.Menu (Size Fits location)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open QFTInfra.Foundation (Point)
open Critical
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u γ d : ℝ} {θ : Wide} {j i m : ℕ}

def clearance (F : Frame κ) (d : ℝ) (m j i : ℕ) (p : Flow.Pattern) :=
  ∀ x y, x ≠ y → 2 * (scale F i).val ≤
    ‖location d (scale F j).val m (p.point x) - location d (scale F j).val m (p.point y)‖

theorem gap_limit (h : Fit F) (b : Size F d j i)
    (hu : ∃ k, F.ends.unit.val = (scale F k).val)
    {x y : Point 2} (he : 2 * (F.protect * F.ends.unit.val) < QFTInfra.Foundation.radius (x-y)) :
    2 * (scale F i).val < ‖(scale F j).val • x - (scale F j).val • y‖ := by
  have hp : (0:ℝ) < F.ends.unit.val := F.ends.unit.property
  have hw := mul_le_mul_of_nonneg_right h.protect F.ends.unit.property.le
  have ht : 2*F.ends.unit.val < ‖x-y‖ := by
    linarith only [hw,hp,he,Current.Multiple.radius_le_norm (x-y)]
  rw [← smul_sub,norm_smul_of_nonneg (scale F j).property.le]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left ht (scale F j).property)
  rw [mul_left_comm (scale F j).val]
  exact mul_le_mul_of_nonneg_left (discrete h b hu) (by norm_num)

theorem gap (h : Fit F) (b : Size F d j i)
    (hu : ∃ k, F.ends.unit.val = (scale F k).val) {ι : Type} {l : Filter ι} {M : ι → ℕ}
    (hM : Tendsto (fun t => (width (M t):ℝ)) l atTop) :
    ∀ᶠ t in l, ∀ a, clearance F d (M t) j i (F.ends.inner a) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  by_cases he : x = y
  · exact .of_forall fun _ hne => (hne he).elim
  have hx := b.limit hM (h.low a x)
  have hy := b.limit hM (h.low a y)
  exact ((hx.sub hy).norm.eventually_const_le
    (gap_limit h b hu (h.inner a x y he))).mono fun _ hh _ => hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
