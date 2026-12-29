module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Convert.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Convert.Ratio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exposure of the enlarged square bounds the normalized
original entrance cost, with one constant for the entire annulus. -/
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

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Convert

theorem budget (V : Annulus) : ∃ C > (0:ℝ), ∀ (τ : Length.Band) (j i N : ℕ),
    (V.C+2)*2^j ≤ N → ∀ ε : ℝ, 0 < ε →
    exposure τ (j+depth V+2) (strip (N := N) V (j+depth V+2) i) ≤
      ENNReal.ofReal ε * capital τ (j+depth V+2) →
    ENNReal.ofReal (Contact.unit (XY.freeState τ) j) * Delay.prior τ V i j N ≤
      ENNReal.ofReal (C * ε * clock (XY.freeState τ) j ^ 2) := by
  let d := depth V+2
  let K := ((2:ℝ)^d)^3
  have hd := panelRate_pos d
  have hk : 0 < K := by unfold K; positivity
  refine ⟨panelRate d * K^2,by positivity,?_⟩
  intro τ j i N hN ε he hp
  let μ := XY.freeState τ
  let v := j+depth V+2
  have hx := (capital_iff τ (j+depth V+2)).mp hp
  have hu : Contact.unit μ j ≤ panelRate d * Contact.unit μ v := by
    simpa only [v,d,Nat.add_assoc] using unit_le τ j d
  have hr := prior_le τ V j i N hN
  have hv := Clock.clock_pos τ (j+depth V+2)
  have hclk : clock μ v ≤ K * clock μ j := by
    simpa only [v,d,Nat.add_assoc] using clock_le τ j d
  calc
    _ ≤ ENNReal.ofReal (panelRate d * Contact.unit μ v) *
        (ENNReal.ofReal (clock μ v)^2 *
          exposure τ v (strip (N := N) V v i)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hu) hr
    _ = ENNReal.ofReal (panelRate d * clock μ v^2) *
        (ENNReal.ofReal (Contact.unit μ v) *
          exposure τ v (strip (N := N) V v i)) := by
        rw [ENNReal.ofReal_mul hd.le,ENNReal.ofReal_mul hd.le,ENNReal.ofReal_pow hv.le]
        ac_rfl
    _ ≤ ENNReal.ofReal (panelRate d * clock μ v^2) * ENNReal.ofReal ε :=
      mul_le_mul_right hx _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hd.le (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hclk 2) hd.le) he.le).trans_eq ?_)
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
