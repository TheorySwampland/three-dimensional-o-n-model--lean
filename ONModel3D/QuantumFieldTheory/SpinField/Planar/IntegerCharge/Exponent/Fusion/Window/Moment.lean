module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Grid

/-! Normalizing each pair of sites separately gives the four-point
moment divided by the product of the two sampled window masses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling Scaling.Collision
open Gram (f)

variable {k : ℕ} {Y Z : Tests} {W V : Plan}

theorem avg_moment (ν : State) {S : LatticeFamily} (hS : IsRawField S) (z : UnitFn)
    (hw : Samples k Y W) (hv : Samples k Z V) :
    avg k W V (f (Gram.read ν z k)) =
      (fourPoint (law ν S z (Sample.step k)) Z Y).re / (total k Y * total k Z) := by
  obtain ⟨M, hM, hW, hw'⟩ := hw
  obtain ⟨N, hN, hV, hv'⟩ := hv
  rw [avg, hW, hV, hw', hv', Sample.moment_read ν hS z k N M Z Y hN hM]
  simp only [Finset.sum_product, coeff, grid_pair, Sample.reading, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [div_mul_div_comm, div_mul_eq_mul_div]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
