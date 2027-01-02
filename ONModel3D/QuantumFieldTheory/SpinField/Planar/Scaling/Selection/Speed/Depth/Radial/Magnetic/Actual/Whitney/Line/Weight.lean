module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Tangent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single finite quadrature rule integrates all first variations up to the retained degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line

open Finset
open Actual.Update.Power (Form extract weight weight_power)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open scoped Classical

variable {E : Type} [AddCommGroup E] [Module ℝ E] {d n k : ℕ}

def node (d i : ℕ) : ℝ := ∑ j ∈ range (d+1), ((j:ℝ)+1)⁻¹ * Update.Power.weight d j i

theorem power (hk : k ≤ d) :
    ∑ i ∈ range (d+1), node d i * (i:ℝ)^k = ((k:ℝ)+1)⁻¹ := by
  simp only [node,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,weight_power hk]
  rw [sum_eq_single k]
  · simp
  · exact fun j _ hj => by rw [ite_eq_right (Ne.symm hj),mul_zero]
  exact fun h => False.elim (h (mem_range_succ_iff.mpr hk))

theorem total (d : ℕ) : ∑ i ∈ range (d+1), node d i = 1 := by
  simpa using power (Nat.zero_le d)

theorem integrate (hk : k ≤ d+1) (x : ℝ) :
    (∑ i ∈ range (d+1), node d i * ((k:ℝ)*(i:ℝ)^(k-1)*x)) =
      ((1:ℝ)^k*x - (0:ℝ)^k*x) := by
  cases k with
  | zero => simp
  | succ j =>
    have he := power (Nat.le_of_succ_le_succ hk)
    calc
      _ = ((j:ℝ)+1)*(∑ i ∈ range (d+1), node d i * (i:ℝ)^j)*x := by
        rw [mul_sum,sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
        ring
      _ = _ := by rw [he,mul_inv_cancel₀ (by positivity)]; simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line
end
