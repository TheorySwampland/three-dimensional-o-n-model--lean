module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Missed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Magnitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the exact small shift to discard the tip without differentiating the magnetic sensor. -/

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

theorem Cut.tip (h : Cut m σ L) (hf : Joint F w σ) (hσ : σ ≤ 1)
    (hs : Small F w m σ K) (hk : 0 ≤ K) (hz : 0 < ‖x‖) (hx : ‖x‖ ≤ exp (-(m/8))) :
    |slice F w m 0 σ x-start F w m σ L x| ≤ 2*K*σ*exp (-(m/16))*weight ‖x‖ := by
  have hm := h.band.large
  have hp := h.band.pos
  have hu := hx.trans (exp_le_one_iff.mpr (by linarith only [hm]))
  have hi : (1+σ)^(1/4:ℝ) ≤ 2 :=
    (rpow_le_self_of_one_le (le_add_of_nonneg_right hp.le)
      (by norm_num)).trans (by linarith only [hσ])
  have hc := h.miss_bound hf x (C := 2*K*‖x‖^(-(4:ℝ))) (by positivity) (by
    intro v hv hh
    have he := ((h.bounds hv).2 hh).1
    have ht : exp (-m) ≤ ‖x‖ :=
      (exp_le_exp.mpr (by linarith only [hm])).trans (h.band.support he).1
    exact (hs x ⟨ht,hu⟩ v ⟨hv.1.le,hv.2⟩).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hi hk).trans_eq (mul_comm ..))
        (by positivity)))
  have he : ‖x‖^(3/4:ℝ) ≤ exp (-(m/16)) := by
    refine (rpow_le_rpow hz.le hx (by norm_num : 0 ≤ (3/4:ℝ))).trans ?_
    rw [← exp_mul,exp_le_exp]
    linarith only [hm]
  have hh : ‖x‖^(-(4:ℝ))*‖x‖^2 ≤ exp (-(m/16))*weight ‖x‖ := by
    rw [weight,ite_eq_left hu]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity))
    rw [← rpow_natCast,← rpow_add hz,← rpow_add hz]
    norm_num
  exact hc.trans ((mul_le_mul_of_nonneg_left (period hp.le x).2 (by positivity)).trans
    ((le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 2*K*σ)).trans_eq (by ring))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
