module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The mask is one on a fixed fraction of the logarithmic annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

structure Band (m n σ : ℝ) : Prop where
  large : 100 ≤ m
  time : n ∈ Icc (99/100*m) (101/100*m)
  curve : σ ∈ Icc (exp (-(m/100))) (exp (m/100))

namespace Band
variable (h : Band m n σ)
include h

theorem pos : 0 < σ := (exp_pos _).trans_le h.curve.1

theorem core (hx : Q σ x ∈ Icc (exp (-(3*m/4))) (exp (3*m/4))) : mask n σ x = 1 := by
  have hm := h.large
  have hn := h.time.1
  have hh : 1 + exp (3*m/4) ≤ exp (n-1) := by
    have hi : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have hj := one_le_exp (by linarith only [hm] : 0 ≤ 3*m/4)
    apply le_trans (b := exp 1 * exp (3*m/4))
    · linarith only [hj,mul_le_mul_of_nonneg_right hi (exp_pos (3*m/4)).le]
    rw [← exp_add,exp_le_exp]
    linarith only [hm,hn]
  have hp := (exp_pos _).trans_le hx.1
  have ht : (Q σ x)⁻¹ ≤ exp (3*m/4) := by
    simpa only [one_div,exp_neg,inv_inv] using one_div_le_one_div_of_le (exp_pos _) hx.1
  have hu : 1+(Q σ x)⁻¹ ≤ exp (n-1) := (add_le_add le_rfl ht).trans hh
  have hv : D σ x ≤ exp (n-1) := (add_le_add le_rfl hx.2).trans hh
  rw [mask_eq h.pos.le,gate_one,gate_one,one_mul]
  · rw [show 1-n = -(n-1) by ring,exp_neg]
    exact (inv_le_inv₀ (exp_pos _) (D_pos h.pos.le _)).mpr hv
  rw [show 1-n = -(n-1) by ring,exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
  rw [← mul_div_assoc,one_le_div (D_pos h.pos.le _)]
  exact le_trans (by rw [add_mul,one_mul,inv_mul_cancel₀ hp.ne',add_comm]; rfl :
    D σ x ≤ (1+(Q σ x)⁻¹)*Q σ x) (mul_le_mul_of_nonneg_right hu hp.le)

theorem middle (hx : ‖x‖ ∈ Icc (exp (-(m/4))) (exp (m/4))) : mask n σ x = 1 := by
  have hm := h.large
  apply h.core
  have hi := (exp_pos _).trans_le hx.1
  have hh : 4 ≤ exp (m/10) := by linarith only [hm,add_one_le_exp (m/10)]
  constructor
  · have hv := pow_le_pow_left₀ (exp_pos _).le hx.1 2
    have ht := mul_le_mul h.curve.1 (hv.trans (quadratic_lower x)) (by positivity) h.pos.le
    have hp : exp (-(3*m/4))*4 ≤ exp (-(m/100))*exp (-(m/4))^2 := by
      refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
      rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
      push_cast
      linarith only [hm]
    unfold Q
    linarith only [ht,hp]
  refine (mul_le_mul h.curve.2 ((quadratic_norm x).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx.2 2)) (quadratic_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [hm]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
