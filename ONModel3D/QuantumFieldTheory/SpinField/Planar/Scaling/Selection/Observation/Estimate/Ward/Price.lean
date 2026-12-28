module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! # Comparison of free predictions in the physical units of a shell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Speed (spacing)
open Equator.Peak.Wall (terminal)
open Discrete (Raw vector tensor price)
open Discrete.Cover (radius offsets radius_eq)

variable {m M : ℕ} {c : ℝ} {d : ℤ} {z : Site}

def price₃ (U : Raw) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, prediction (tensor (spacing s) U i j) (terminal s)

theorem price₃_nonneg (U : Raw) (s : ℝ) : 0 ≤ price₃ U s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => prediction_nonneg _ _

theorem shell_prediction (X : Observable) (n : ℕ) (t : ℝ) (hc : 0 < c)
    (hz : z ∈ offsets (spacing t) m M d) :
    radius (spacing t) d ^ n *
      prediction ((spacing t).val⁻¹ ^ n • X) (terminal (t+d+Real.log c)) =
    c⁻¹ ^ n * prediction ((spacing (t+d+Real.log c)).val⁻¹ ^ n • X)
      (terminal (t+d+Real.log c)) := by
  rw [radius_eq hz]
  simp only [prediction_smul,spacing,Real.exp_neg,inv_inv,
    abs_of_nonneg (pow_nonneg (Real.exp_pos _).le _),← mul_assoc,← mul_pow]
  rw [Real.exp_add,Real.exp_add,Real.exp_log hc,mul_comm _ c,← mul_assoc c⁻¹,
    inv_mul_cancel₀ hc.ne',one_mul,mul_comm (Real.exp d)]

theorem vector_price (U : Raw) (j : Fin 3) (t : ℝ) (hc : 0 < c)
    (hz : z ∈ offsets (spacing t) m M d) :
    radius (spacing t) d ^ 4 *
      prediction (vector (spacing t) U j) (terminal (t+d+Real.log c)) ≤
    c⁻¹ ^ 4 * price U (t+d+Real.log c) := by
  rw [vector,shell_prediction _ _ t hc hz]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.single_le_sum (f := fun j =>
    prediction (vector (spacing (t+d+Real.log c)) U j) (terminal (t+d+Real.log c)))
    (fun _ _ => prediction_nonneg _ _) (Finset.mem_univ j)

theorem tensor_price (U : Raw) (i j : Fin 3) (t : ℝ) (hc : 0 < c)
    (hz : z ∈ offsets (spacing t) m M d) :
    radius (spacing t) d ^ 3 *
      prediction (tensor (spacing t) U i j) (terminal (t+d+Real.log c)) ≤
    c⁻¹ ^ 3 * price₃ U (t+d+Real.log c) := by
  rw [tensor,shell_prediction _ _ t hc hz]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let s := t+d+Real.log c
  let f (i j) := prediction (tensor (spacing s) U i j) (terminal s)
  have hf (i j) : 0 ≤ f i j := prediction_nonneg _ _
  exact (Finset.single_le_sum (f := f i) (fun k _ => hf i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun k _ => Finset.sum_nonneg fun l _ => hf k l) (Finset.mem_univ i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
