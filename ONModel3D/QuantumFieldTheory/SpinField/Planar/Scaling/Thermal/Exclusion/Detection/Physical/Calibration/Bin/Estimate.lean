module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Projection
import Mathlib.Tactic.Linarith

/-! For a finite approximation of the vacuum, an error estimate
linear in the norm of each input suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut

open Positive.Cross.Plane (State)
open Positive.Disk (origin)

variable {I : Type} [Fintype I] {A : State →L[ℝ] State} {w v : I → State} {δ ε L : ℝ}

theorem sum_error (hw : ∀ k, dist (A (w k)) (w k) ≤ Real.sqrt δ * ‖v k‖)
    (hv : ∑ k, ‖v k‖ ≤ L) :
    dist (A (∑ k, w k)) (∑ k, w k) ≤ Real.sqrt δ * L := by
  rw [dist_eq_norm,map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg δ)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (dist_eq_norm _ _).symm.trans_le (hw k)

theorem vacuum_error (hA : ‖A‖ ≤ 1)
    (hw : ∀ k, dist (A (w k)) (w k) ≤ Real.sqrt δ * ‖v k‖)
    (hv : ∑ k, ‖v k‖ ≤ L) (he : dist origin (∑ k, w k) ≤ ε) :
    dist (A origin) origin ≤ 2 * ε + Real.sqrt δ * L := by
  let y := ∑ k, w k
  have hy : dist (A y) y ≤ Real.sqrt δ * L := sum_error hw hv
  have hx : dist (A origin) (A y) ≤ dist origin y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (A.le_of_opNorm_le hA _).trans_eq (one_mul _)
  change dist origin y ≤ ε at he
  linarith only [dist_triangle (A origin) (A y) origin,dist_triangle (A y) y origin,
    dist_comm y origin,hy,hx,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut
end
