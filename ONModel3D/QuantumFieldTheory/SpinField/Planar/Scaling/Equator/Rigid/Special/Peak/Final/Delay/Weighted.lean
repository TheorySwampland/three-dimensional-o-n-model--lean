module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pay for the finite central disk with two additional powers of its radius. -/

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

variable {L c u : ℝ} {z : Point 2}

variable {J W η U : ℝ}

theorem disk_bound (hL : 1 ≤ L) (hz : 0 < ‖z‖) (hu : ‖z‖ ≤ L) :
    ‖z‖^(-(4:ℝ))*‖z‖^2 ≤ L^2*weight ‖z‖ := by
  rw [← rpow_natCast ‖z‖,← rpow_add hz,show -(4:ℝ)+((2:ℕ):ℝ) = -2 by norm_num,weight]
  split
  · rename_i hh
    exact (rpow_le_rpow_of_exponent_ge hz hh (by norm_num : -(11/4:ℝ) ≤ -2)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL))
  rename_i hh
  have hi := le_of_not_ge hh
  rw [show -(2:ℝ) = 3/2+ -(7/2) by norm_num,rpow_add hz]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le hi
    (by norm_num : (3/2:ℝ) ≤ 2)).trans (by
      rw [Real.rpow_two]; exact pow_le_pow_left₀ hz.le hu 2)) (by positivity)

theorem Control.weight (h : Control F w m σ L a η C) (hz : z ∈ zone m L) :
    remainder C*η*(a*L^4*‖z‖^(-(4:ℝ)))*Q σ z ≤
      remainder C*a*σ*(η*L^6)*Delay.weight ‖z‖ := by
  have hl : 1 ≤ L := by linarith only [h.cut.large]
  have hp := h.cut.band.pos
  have he : 0 ≤ η := le_trans (by positivity) h.relative.1
  have ha := h.amount
  have hc := remainder_nonneg h.price
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (quadratic_norm z) hp.le) (by positivity)).trans ?_
  have hi := disk_bound hl ((exp_pos _).trans_le hz.1) hz.2
  have hj := mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ remainder C*a*σ*η*L^4)
  exact (le_of_eq (by ring)).trans (hj.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
