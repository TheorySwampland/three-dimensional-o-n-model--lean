module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return.Tilt
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair

/-! The one-point response to two positive fields is at most
the sum of their individual responses. Pass only the wall field
to infinity in this comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return

open MeasureTheory Filter
open StatisticalMechanics hiding field
open PhaseDiagram
open LayerBridge.Twist (pinned pinned_pos scale_pos fixAngles cut)
open FixedCenter.Large.Plane (charge charge_edge charge_site)
open Thermal.Ring.Patch (field fixed magnet)
open Thermal.Length.Weak (tilt tilt_eq tilt_continuous tilt_pos)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S W : Finset V) {t : ℝ}

open Stiffness.Slab (kernel kernel_ward kernel_anti)
open FixedCenter.Large.Plane (angleAverage_eq_mean re_point)
open Thermal.Ring.Patch (tendsto_magnet)

private theorem mean (t u : ℝ) (j : V) :
    mixed g S W t u (XY.evaluation j) = ∑ i, (field S t + field W u) i *
      kernel (N := 2) 0 1 g.left g.right g.coupling (field S t + field W u) j i := by
  change XY.angleAverage (charge g.left g.right)
    (Sum.elim g.coupling (field S t + field W u)) 1 (fun z => XY.re (z j)) = _
  rw [angleAverage_eq_mean]
  have he (σ : V → Spin 2) : XY.re (XY.points V σ j) = (σ j).val 0 := re_point _
  simp only [he]
  exact kernel_ward (N := 2) (i := 0) (j := 1) (by decide) j

private theorem row (t : ℝ) (j : V) :
    magnet g j S t = ∑ i, field S t i *
      kernel (N := 2) 0 1 g.left g.right g.coupling (field S t) j i :=
  kernel_ward (N := 2) (i := 0) (j := 1) (by decide) j

theorem add_field (j : V) {u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    mixed g S W t u (XY.evaluation j) ≤ magnet g j S t + magnet g j W u := by
  have hs (i) : 0 ≤ field S t i := ite_nonneg ht le_rfl
  have hw (i) : 0 ≤ field W u i := ite_nonneg hu le_rfl
  rw [mean, row, row, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (kernel_anti (by decide) (by decide) (by decide) g.nonneg hs
      (fun y => le_add_of_nonneg_right (hw y)) j i) (hs i))
    (mul_le_mul_of_nonneg_left (kernel_anti (by decide) (by decide) (by decide)
      g.nonneg hw (fun y => le_add_of_nonneg_left (hs y)) j i) (hw i))

theorem inside_bound (j : V) (ht : 0 ≤ t) :
    score g S W t (XY.evaluation j) ≤ magnet g j S t + fixed g j W := by
  apply le_of_tendsto_of_tendsto (limit g S W t (XY.evaluation j))
    ((tendsto_magnet g j W).const_add (magnet g j S t))
  filter_upwards [eventually_ge_atTop 0] with u hu
  exact add_field g S W j ht hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return
