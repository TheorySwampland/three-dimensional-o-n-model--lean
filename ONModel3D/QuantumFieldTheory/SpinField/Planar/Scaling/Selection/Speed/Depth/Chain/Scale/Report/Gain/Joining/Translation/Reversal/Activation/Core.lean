module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Decision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Spacing
import Mathlib.Tactic.Linarith

/-! An open inner cube enclosing the original letter lies strictly within its mother cell. Its positive margin is measured in absolute Euclidean units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Metric Network
open Network.Volume (Space center dist_center unitVolume unitVolume_pos ball_volume)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Start.Local (site region site_measurable region_measurable)
open scoped Classical ENNReal
variable {r u v : ℝ} {y : Space} {x : Site} {M V : Finset Site}

def margin (r u v : ℝ) := (r-u-v)/4

def size (r u v : ℝ) := v + 2 * margin r u v

def core (r u v : ℝ) (x : Site) : Set Space :=
  {y | ‖WithLp.ofLp y - r • embed x‖ < size r u v}

theorem margin_pos (h : u+v < r) : 0 < margin r u v := by
  unfold margin
  linarith only [h]

theorem size_pos (hv : 0 ≤ v) (h : u+v < r) : 0 < size r u v :=
  add_pos_of_nonneg_of_pos hv (mul_pos (by norm_num) (margin_pos h))

theorem size_lt (hu : r/2 ≤ u) (h : u+v < r) : size r u v < r/2 := by
  unfold size margin
  linarith only [hu,h]

theorem measurable_core (r u v : ℝ) (x : Site) : MeasurableSet (core r u v x) :=
  measurableSet_lt (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.sub_const
    (r • embed x)).norm) measurable_const

theorem site_of_lt (hr : 0 < r) (hy : ‖WithLp.ofLp y - r • embed x‖ < r/2) :
    site r y = x := by
  by_contra hn
  have hh := (norm_sub_le_norm_sub_add_norm_sub (r • embed (site r y))
    (WithLp.ofLp y) (r • embed x))
  rw [← smul_sub,norm_smul_of_nonneg hr.le,norm_sub_rev _ (WithLp.ofLp y)] at hh
  have ht : r ≤ r * ‖embed (site r y) - embed x‖ :=
    le_mul_of_one_le_right hr.le (Acceleration.Start.spacing hn)
  linarith only [hh,ht,hy,Acceleration.Start.Local.site_near hr y]

theorem site_eq (hr : 0 < r) (hu : r/2 ≤ u) (h : u+v < r) (hy : y ∈ core r u v x) :
    site r y = x :=
  site_of_lt hr (lt_trans hy (size_lt hu h))

theorem subset_region (hr : 0 < r) (hu : r/2 ≤ u) (h : u+v < r) (hx : x ∈ V) :
    core r u v x ⊆ region r V :=
  fun _ hy => show site r _ ∈ V from (site_eq hr hu h hy).symm ▸ hx

theorem choose_core (hr : 0 < r) (hu : r/2 ≤ u) (h : u+v < r) (S : Finset ↥M)
    (w : Flow.Family) (i : ↥M) (hi : i ∉ S) (hy : y ∈ core r u v i.val) :
    (choose r M).pick S (w,y) = some i :=
  (choose_iff S w y i).mpr ⟨site_eq hr hu h hy,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
