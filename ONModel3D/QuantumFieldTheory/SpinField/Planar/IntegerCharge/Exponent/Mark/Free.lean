module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Free.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.First
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice

/-! Relabel the marked finite-graph estimate by the actual lattice
sites. The paired law carries the full four-point mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory
open Bridge.Occupation (time)
open NonGaussian.Threshold (betaChi_pos)

variable {Λ : Finset Site}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem lower (x t u v y : ↥Λ) :
    finiteExcess Λ x.val t.val u.val v.val y.val ≤ ∫ s, time y s ∂paired G x t u v := by
  rw [finiteExcess,freeResponse,dite_eq_left ⟨u.property,v.property⟩]
  have h := Mark.first G x t u v y
  rw [freeGraph_fourPoint, freeGraph_fourier, ← Arm.readCharge_moment, dipole] at h
  simp only [map_div,map_mul,map_pow,Arm.relabel_evaluation] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
