module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Convert.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Window

/-! Enlarge the two ordinary endpoints while retaining exactly one
visited prefix. The enlarged time variable pays twice for the marks. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Current.Twist.Row.Aperture.Chosen (depth mark weight box_room box_in)
variable (τ : Length.Band)
local notation "ν" => XY.freeState τ

namespace Convert

private theorem compare {α β φ : ↥(box N) → ℝ≥0∞} (h : α ≤ β)
    {P Q : (↥(box N) → ℝ) → Set ↥(box N)} (hP : ∀ r, P r ⊆ Q r) :
    part (Clock.graph τ N) α [φ] φ α P 1 ≤ part (Clock.graph τ N) β [φ] φ β Q 1 := by
  let G := Clock.graph τ N
  refine le_trans (b := part G α [φ] φ β Q 1) ?_ ?_
  · apply mass_mono G zero_le_one
    intro u r _ _
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ P r
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem (hP r hy)]
      exact mul_le_mul_right (Finset.sum_le_sum fun z _ => mul_le_mul_left (h z) _) _
    rw [Set.indicator_of_notMem hy]
    exact zero_le
  · unfold part Long.Cone.Order.mass Long.Cone.Order.start
    exact ENNReal.div_le_div_right (Finset.sum_le_sum fun z _ => mul_le_mul_left (h z) _) _

theorem prior_le (V : Annulus) (j i N : ℕ) (hN : (V.C+2)*2^j ≤ N) :
    let v := j+depth V+2
    Delay.prior τ V i j N ≤ ENNReal.ofReal (clock ν v)^2 *
      exposure τ v (strip (N := N) V v i) := by
  let v := j+depth V+2
  let G := Clock.graph τ N
  change Delay.prior τ V i j N ≤ _
  rw [Delay.prior_eq τ i hN]
  refine (compare τ (ends_le (show j ≤ v by unfold v; omega)) (tube_sub V i j)).trans ?_
  refine (Current.Twist.Row.Aperture.Chosen.two_under G zero_le_one (mark_le τ V j N)).trans_eq ?_
  exact Current.Twist.Row.Aperture.Chosen.two_scale G (φ := sample τ v N)
    (σ := ends v) (τ := ends v) zero_le_one (strip_seen V v i) (ENNReal.ofReal (clock ν v))

end Convert

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
