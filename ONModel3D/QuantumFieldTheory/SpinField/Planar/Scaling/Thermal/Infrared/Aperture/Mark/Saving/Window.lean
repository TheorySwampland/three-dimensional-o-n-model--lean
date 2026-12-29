module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Window.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Window.Comparison

/-! A fixed dyadic offset admits one common bound for both endpoint
averages. Neither the graph nor either root enters the choice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Window

open NonGaussian Threshold Bridge Scaling.Record
open StatisticalMechanics.PhaseDiagram
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture
open Current.Twist.Row.Aperture.Saving.Reverse (get)
open scoped ENNReal

theorem fixed (hb : Bounds) (d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ τ : Length.Band, ∀ j ≥ d, (2:ℝ)^j * Thermal.m τ ≤ 1 →
      ∀ (V : Contact.Annulus) (N : ℕ) (x y : Site),
      (∀ i k : Bool, mean (XY.freeState τ) V N j x y (fun U W =>
        ENNReal.ofReal (response (Clock.graph τ N) 1 (get U (!i)) (get W (!k))) *
        ENNReal.ofReal (axial (XY.freeState τ) (2^(j-d)) + twoPoint (XY.freeState τ) ((get U i).val - (get W k).val))) ≤
          ENNReal.ofReal (2*C^2)) ∧
      mean (XY.freeState τ) V N j x y (fun U W =>
        Saving.read (Clock.graph τ N) 1 (Saving.pair U) (Saving.pair W)) ≤ ENNReal.ofReal (2*C^2) := by
  obtain ⟨B,hB,h⟩ := past hb d
  obtain ⟨D,_,hd⟩ := density hb
  have hC : 1 ≤ max B D := hB.trans (le_max_left ..)
  refine ⟨max B D,hC,fun τ j hj hv => average τ (zero_le_one.trans hC) ?_ ?_⟩
  · exact (h τ j hj hv).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ((Length.Return.Active.band τ).axial_pos _).le)
  exact (hd τ j hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)) ((Length.Return.Active.band τ).axial_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Window
