module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The first coordinate keeps the remote site distinct from both tips.
Its second coordinate controls the separation of the exterior labels
uniformly in their multiplicities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open scoped Topology

theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  rw [axis, Pi.norm_single, norm_one]

theorem axis_kernel (Δ : ℝ) (i : Fin 3) : powerKernel Δ 0 (axis i) = 1 := by
  simp [powerKernel, Critical.Interaction.radius, axis, Pi.single_apply]

theorem unit_tip (Δ : ℝ) : Unit Δ tip := ⟨axis_norm 0, axis_kernel Δ 0⟩

theorem tip_norm : ‖tip‖ = 1 := axis_norm 0

theorem tip_coord (i : Fin 3) : tip i = if i = 0 then 1 else 0 := by
  rw [tip, axis, Pi.single_apply]

theorem tip_apply : tip 0 = 1 := by simp [tip_coord]

theorem remote_zero (R : ℝ) : remote R 0 = 1/2 := by
  norm_num [remote, tip_apply, axis, Pi.single_apply]

theorem remote_one (R : ℝ) : remote R 1 = R := by
  norm_num [remote, tip_coord, axis, Pi.single_apply]

theorem le_remote (R : ℝ) : R ≤ ‖remote R‖ := by
  have h := norm_le_pi_norm (remote R) 1
  rw [remote_one, Real.norm_eq_abs] at h
  exact (le_abs_self R).trans h

theorem le_remote_tip (R : ℝ) : R ≤ dist tip (remote R) := by
  rw [dist_comm, dist_eq_norm]
  have h := norm_le_pi_norm (remote R - tip) 1
  norm_num [remote_one, tip_coord, Real.norm_eq_abs] at h
  exact (le_abs_self R).trans h

theorem remote_ne_tip (R : ℝ) : remote R ≠ tip := by
  intro e
  have h := congrFun e 0
  norm_num [remote_zero, tip_apply] at h

theorem tip_ne_zero : tip ≠ 0 :=
  norm_pos_iff.mp (tip_norm.trans_gt zero_lt_one)

theorem remote_ne_zero (R : ℝ) : remote R ≠ 0 := by
  intro e
  have h := congrFun e 0
  norm_num [remote_zero] at h

theorem far_admits (k : ℕ) {d : ℕ} (hd : k+4 ≤ d) {R : ℝ} (hr : 2 ≤ R) :
    Admits (1/4) (R/2) d (List.replicate k tip) (List.replicate (k+1) (remote R)) where
  pos := by norm_num
  large := by linarith only [hr]
  lengthX := by rw [List.length_replicate]; omega
  lengthY := by rw [List.length_replicate]; exact hd
  left _ hi := by rw [List.eq_of_mem_replicate hi, tip_norm]; norm_num
  right _ hi := by
    rw [List.eq_of_mem_replicate hi]
    exact (half_lt_self (by linarith only [hr] : 0 < R)).trans_le (le_remote R)
  plain _ hi _ hj := by
    rw [List.eq_of_mem_replicate hi, List.eq_of_mem_replicate hj]
    exact lt_of_lt_of_le (by linarith only [hr]) (le_remote_tip R)

theorem tendsto_factor {Δ : ℝ} (hΔ : 0 < Δ) : Tendsto (Ring.factor Δ) atTop (𝓝 0) := by
  change Tendsto (fun r : ℝ => r ^ (-2 * Δ)) atTop (𝓝 0)
  rw [neg_mul]
  exact tendsto_rpow_neg_atTop (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
