module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window.Comparison

/-! A fixed dyadic offset admits one common bound for both endpoint
averages. Neither the graph nor either root enters the choice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window

open NonGaussian Threshold Bridge Scaling.Record
open StatisticalMechanics.PhaseDiagram
open Reverse (get)
open scoped ENNReal

local notation "ν" => XY.freeState betaChi

theorem fixed {p A : ℝ} (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R) (d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ j ≥ d, ∀ (V : Contact.Annulus) (N : ℕ) (x y : Site),
      (∀ i k : Bool, mean ν V N j x y (fun U W =>
        ENNReal.ofReal (response (freeGraph betaChi_pos.le (box N)) 1 (get U (!i)) (get W (!k))) *
        ENNReal.ofReal (axial ν (2^(j-d)) + twoPoint ν ((get U i).val - (get W k).val))) ≤
          ENNReal.ofReal (2*C^2)) ∧
      mean ν V N j x y (fun U W =>
        read (freeGraph betaChi_pos.le (box N)) 1 (pair U) (pair W)) ≤ ENNReal.ofReal (2*C^2) := by
  obtain ⟨B,hB,h⟩ := past hp hA hg d
  obtain ⟨D,_,hd⟩ := density hp hA hg
  have hC : 1 ≤ max B D := hB.trans (le_max_left ..)
  refine ⟨max B D,hC,fun j hj => average (zero_le_one.trans hC) ?_ ?_⟩
  · exact (h j hj).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (axial_pos free_at_chi _).le)
  exact (hd j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)) (axial_pos free_at_chi _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window
