module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Miss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Only the central tip and the outer shell can be missed by the moving tube. -/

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

namespace Cut
variable (h : Cut m σ L)
include h

theorem bounds {v : ℝ} (hv : v ∈ Ioc 0 (log (D σ x))) :
    |missed F w m σ L x v| ≤ |Seam.k F w v σ x| ∧
    (missed F w m σ L x v ≠ 0 →
      mask m σ x ≠ 0 ∧ (‖x‖ ≤ exp (-(m/8)) ∨ L/4 ≤ ‖x‖)) := by
  by_cases ht : v ∈ test m L x
  · have hw := h.tube_mask (v := v) (x := x) ⟨hv,ht⟩
    rw [missed,Set.indicator_of_mem ht,hw,one_mul,sub_self,abs_zero]
    exact ⟨abs_nonneg _,fun he => (he rfl).elim⟩
  rw [missed,Set.indicator_of_notMem ht,sub_zero]
  refine ⟨(abs_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg (mask_mem ..).1]; exact (mask_mem ..).2)),fun hn =>
      ⟨left_ne_zero_of_mul hn,?_⟩⟩
  by_contra! hi
  have hp := h.band.pos
  have h₁ : ‖x‖ ≤ L := by linarith only [hi.2,norm_nonneg x]
  have h₂ : D σ x ≤ 2 := by
    have he := mul_le_mul_of_nonneg_left ((quadratic_norm x).trans
      (pow_le_pow_left₀ (norm_nonneg x) h₁ 2)) hp.le
    unfold D Q
    linarith only [h.mild,he]
  have hc := ((le_log_iff_exp_le (D_pos hp.le x)).mp hv.2).trans h₂
  apply ht
  change ‖position v x‖ ∈ Icc _ _
  rw [position_norm]
  exact ⟨hi.1.le.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp hv.1.le)),
    (mul_le_mul_of_nonneg_right hc (norm_nonneg x)).trans
      (by linarith only [hi.2,h.large])⟩

theorem miss_bound (hf : Joint F w σ) (x : Point 2) (hc : 0 ≤ C)
    (he : ∀ v ∈ Ioc 0 (log (D σ x)), missed F w m σ L x v ≠ 0 →
      |Seam.k F w v σ x| ≤ C) :
    |slice F w m 0 σ x-start F w m σ L x| ≤ C*log (D σ x) := by
  have hi := (period h.band.pos.le x).1
  rw [missed_eq h hf,← Real.norm_eq_abs]
  nth_rw 1 [show C*log (D σ x) = C*|log (D σ x)-0| by rw [sub_zero,abs_of_nonneg hi]]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [Real.norm_eq_abs]
  rw [Set.uIoc_of_le hi] at hv
  by_cases hh : missed F w m σ L x v = 0
  · rwa [hh,abs_zero]
  exact (h.bounds hv).1.trans (he v hv hh)

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
