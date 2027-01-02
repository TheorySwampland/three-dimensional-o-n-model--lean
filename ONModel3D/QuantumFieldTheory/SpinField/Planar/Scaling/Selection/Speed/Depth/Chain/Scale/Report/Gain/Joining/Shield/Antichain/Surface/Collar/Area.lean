module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Avoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Widen the actual projected support by a small open neighborhood directly on the sphere. Its radius is measured at the individual slot, independent of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar

open Metric
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Letter.Period.Magnetic.Placement (Layout)
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (double_length)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w : ℝ} {n : ℕ} (L : Layout F u w n)
    {i j : Fin n} (z : Space) {x y : Point 2} {p : Space}

set_option maxHeartbeats 900000

def width (u v : ℝ) := (v-u)/8

def patchAt (v : ℝ) (i : Fin n) : Set Space :=
  {p | ∃ x : Point 2, ‖x - L.center i‖ ≤ (L.scale i).val*u ∧
    dist p (chart z x) < (v*(L.scale i).val - ‖x - L.center i‖)/4}

theorem patch_open (v : ℝ) (i : Fin n) : IsOpen (patchAt L z v i) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨x,hx,hp⟩
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hp))
    fun _ he => ⟨x,hx,mem_ball.mp he⟩

theorem patch_measurable (v : ℝ) (i : Fin n) : MeasurableSet (patchAt L z v i) :=
  (patch_open L z v i).measurableSet

theorem chart_distance (z : Space) (x y : Point 2) :
    dist (chart z x) (chart z y) ≤ 2 * ‖x-y‖ := by
  simpa only [placed,sub_zero,one_smul,mul_one,dist_eq_norm] using
    placed_dist (z:=z) (o:=0) one_pos x y

theorem patch_subset (hu : u ≤ v) (hv : v ≤ 1/2) (i : Fin n) :
    patchAt L z v i ⊆ ball (chart z (L.center i)) (L.scale i).val := by
  rintro p ⟨x,hx,hp⟩
  rw [mem_ball]
  have hs : 0 < (L.scale i).val := (L.scale i).property
  refine (dist_triangle _ (chart z x) _).trans_lt ?_
  linarith only [hp,hx,chart_distance z x (L.center i),
    mul_le_mul_of_nonneg_right hu hs.le,mul_le_mul_of_nonneg_right hv hs.le]

theorem placed_radius (hw : w ≤ 1) (hx : ‖x-L.center i‖ ≤ (L.scale i).val*u) :
    QFTInfra.Foundation.radius x ≤ 2 := by
  linarith only [L.inside i,hw,hx,norm_le_norm_sub_add x (L.center i),Current.Multiple.radius_le_norm x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar
end
