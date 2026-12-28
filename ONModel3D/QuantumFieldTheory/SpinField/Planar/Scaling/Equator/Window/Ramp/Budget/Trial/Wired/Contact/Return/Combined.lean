module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return.Outer
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! First increase the field on the separating wall. After
factorization the inner label is paid by two magnetic responses,
while the exterior charge is paid by a single wired second moment. -/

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

open Thermal.Length.Arrival (four)
open Thermal.Length.Weak (ghost)
open Thermal.Length.Weak.Exterior (ratio_eq test)

theorem pinned_upper (x j : V) (ht : 0 ≤ t) :
    four (ghost g S ht) (some j) none (some x) (some x) 1 ≤
      score g S W t (XY.evaluation j * double x) := by
  rw [← ratio_eq]
  have he : Thermal.Length.Weak.Exterior.ratio g S x j t = XY.fourier (charge g.left g.right)
      (Sum.elim g.coupling (field S t)) (XY.evaluation j * double x) := by
    rw [Thermal.Length.Weak.Exterior.ratio]
    simp only [test,div_eq_mul_inv]
    rfl
  rw [he]
  apply ge_of_tendsto (limit g S W t _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  have ha (e) : 0 ≤ Sum.elim g.coupling (field S t) e := by
    rcases e with e|i
    · exact g.nonneg e
    exact ite_nonneg ht le_rfl
  refine FixedCenter.Four.Word.fourier_mono _ ha
    (B := Sum.elim g.coupling (field S t + field W u)) ?_ _
  rintro (e|i)
  · exact le_rfl
  exact le_add_of_nonneg_right (ite_nonneg hu le_rfl)

variable {U : Finset V}

theorem single (x j : V) (ht : 0 ≤ t) (hS : S ⊆ U) (hx : x ∉ U)
    (hj : j ∈ U \ W) (hw : W ⊆ U)
    (hcut : ∀ e, (g.left e ∈ U ∧ g.right e ∈ U) ∨ (g.left e ∉ U \ W ∧ g.right e ∉ U \ W)) :
    four (ghost g S ht) (some j) none (some x) (some x) 1 ≤
      Pair.moment g U x * (magnet g j S t + fixed g j W) := by
  refine (pinned_upper g S W x j ht).trans ?_
  rw [factor g S W t hj hx hcut, mul_comm]
  have h₀ := outside_bound g S W ht hS hw x j (Finset.mem_sdiff.mp hj).1
  exact mul_le_mul h₀ (inside_bound g S W j ht) (score_nonneg g S W ht _)
    ((score_nonneg g S W ht _).trans h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return
