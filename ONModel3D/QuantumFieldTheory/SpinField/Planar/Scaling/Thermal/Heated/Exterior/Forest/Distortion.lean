module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Weight

/-! A bounded distortion costs only a fixed exponential factor.
The neighbour radii move with the estimated configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I] {R K : ℕ}
    {a C b : ℝ} {x y : I → LatticeBond}

def enlarged (a C : ℝ) := C * Real.exp (2*a*Real.log 3)

theorem enlarged_pos (a : ℝ) (hC : 0 < C) : 0 < enlarged a C :=
  mul_pos hC (Real.exp_pos _)

theorem Envelope.distort (h : Envelope R K a C x b)
    (hR : 0 < R) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hg : ∀ i j, gap (y i) (y j) ≤ 3 * gap (x i) (x j)) :
    Envelope R K a (enlarged a C) y b := by
  obtain ⟨r,hr,hb⟩ := h
  refine ⟨_,Weight.radius hg hr,hb.trans ?_⟩
  rw [enlarged,mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => Weight.bound hR ha hg hr s q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
end
