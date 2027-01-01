module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Long
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Combine the two spatial regions in an integrable bound linear in the large curvature. -/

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

variable {F G : Frame} {w w' : Window}

theorem Large.tail (h : Large F w n σ C) (hc : 0 ≤ C) (hσ : 0 < σ)
    (hx : 1 ≤ ‖x‖) (ht : log (D σ x) ≤ 4*n) :
    |piece F w 0 σ x| ≤ 128*C*(1+σ)*(σ⁻¹)^2*‖x‖^(-(4:ℝ)) := by
  have hp := zero_lt_one.trans_le hx
  have hd : σ*‖x‖^2/4 ≤ D σ x := by
    unfold D Q
    linarith only [mul_le_mul_of_nonneg_left (quadratic_lower x) hσ.le]
  refine (h.long hc hσ hx ht).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by positivity) hd (by norm_num : -(2:ℝ) ≤ 0))
    (by positivity)).trans_eq ?_)
  rw [rpow_neg (by positivity),Real.rpow_two,rpow_neg hp.le,
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
  field_simp
  ring

theorem Small.weighted (h : Small F w n σ C) (hc : 0 ≤ C) (hσ : 0 < σ)
    (hx : ‖x‖ ∈ Icc (exp (-n)) 1) :
    |piece F w 0 σ x| ≤ 2*C*(1+σ)*weight ‖x‖ := by
  have ht := period hσ.le x
  have hp := (exp_pos _).trans_le hx.1
  unfold piece
  simp only [add_zero]
  refine (duration_bound ht.1 (h x hx)).trans
    ((mul_le_mul_of_nonneg_left (period_power hσ x) (by positivity)).trans ?_)
  have hi : σ ≤ 1+σ := le_add_of_nonneg_left zero_le_one
  have he : (1+σ)^(1/4:ℝ)*σ^(5/8:ℝ) ≤ 1+σ := by
    apply le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hσ.le hi
      (by norm_num : 0 ≤ (5/8:ℝ))) (by positivity))
    rw [← rpow_add (by positivity)]
    exact rpow_le_self_of_one_le (le_add_of_nonneg_right hσ.le) (by norm_num)
  rw [weight,ite_eq_left hx.2]
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 2*C)) (by positivity))
  rw [show -(11/4:ℝ) = -4+5/4 by norm_num,rpow_add hp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
