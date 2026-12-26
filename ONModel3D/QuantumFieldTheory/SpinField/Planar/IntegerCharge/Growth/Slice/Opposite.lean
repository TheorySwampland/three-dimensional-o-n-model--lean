module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Limit

/-! Apply the two-copy Fourier comparison to opposite orientations
of the second dipole. Both four-point readings pass to the same free
state, including when some of the labels coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice

open History Filter NonGaussian NonGaussian.Threshold NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open Arm (readCharge freeState_dipole)

private theorem pair_free (p q : XY.Charge Site) :
    readCharge (XY.freeState betaChi) p ^ 2 * readCharge (XY.freeState betaChi) q ^ 2 ≤
      readCharge (XY.freeState betaChi) (p*q) * readCharge (XY.freeState betaChi) (q/p) := by
  have ht := Separation.tendsto_full (β := betaChi) ∅ betaChi_pos.le
  refine le_of_tendsto_of_tendsto (((ht p).pow 2).mul ((ht q).pow 2))
    ((ht _).mul (ht _)) (Eventually.of_forall fun n => ?_)
  simp only [map_mul, map_div]
  exact XY.fourier_pair_le _ (fun _ => betaChi_pos.le) _ _

theorem opposite {ν : State} (hν : IsFreeBoundaryState betaChi ν) (x y z : Site) :
    (twoPoint ν x * twoPoint ν (y-z))^2 ≤ fourPoint ν 0 z x y * fourPoint ν 0 y x z := by
  rw [StatisticalMechanics.free_unique hν free_at_chi, mul_comm (twoPoint _ x), mul_pow]
  have h := pair_free (evaluation z / evaluation y) (evaluation 0 / evaluation x)
  rw [freeState_dipole betaChi_pos.le, freeState_dipole betaChi_pos.le, sub_zero,
    mul_comm (evaluation z / evaluation y), div_mul_div_comm, div_div_div_eq] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice
