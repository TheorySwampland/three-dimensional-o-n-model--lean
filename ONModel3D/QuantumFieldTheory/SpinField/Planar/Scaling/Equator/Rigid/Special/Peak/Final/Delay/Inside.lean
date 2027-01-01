module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The moved central tube lies strictly inside the region where the original cutoff equals one. -/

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

theorem tube_bounds (hx : (v,x) ∈ tube m σ L) :
    v ∈ Icc (0:ℝ) 1 ∧ ‖x‖ ∈ Icc (exp (-(m/4))) L := by
  obtain ⟨hv,hz⟩ : v ∈ Ioc 0 (log (D σ x)) ∧
      ‖position v x‖ ∈ Icc (exp (-(m/8))) L := hx
  have hp := clock_small h.band.pos h.mild hz.2 (v := v) (by rwa [position_inv])
  rw [position_norm] at hz
  have hm := h.band.large
  refine ⟨⟨hv.1.le,hp.2⟩,?_,(le_mul_of_one_le_left (norm_nonneg _)
    (one_le_exp hv.1.le)).trans hz.2⟩
  apply le_of_mul_le_mul_left _ (exp_pos v)
  refine le_trans ?_ hz.1
  rw [← exp_add,exp_le_exp]
  linarith only [hm,hp.2]

theorem tube_mask (hx : (v,x) ∈ tube m σ L) : mask m σ x = 1 := by
  obtain ⟨ha,hb⟩ := (h.tube_bounds hx).2
  exact h.band.middle ⟨ha,hb.trans (h.small.trans (exp_le_exp.mpr
    (by linarith only [h.band.large])))⟩

theorem tube_subset :
    tube m σ L ⊆ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:Point 2) L := by
  rintro ⟨v,x⟩ hx
  obtain ⟨hv,_,hh⟩ := h.tube_bounds hx
  exact ⟨hv,Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans hh)⟩

theorem pipe_subset :
    pipe m σ L ⊆ Icc (0:ℝ) 1 ×ˢ zone m L := by
  rintro ⟨v,z⟩ hx
  obtain ⟨hv,hz⟩ : v ∈ Ioc 0 (log (D σ (position (-v) z))) ∧ z ∈ zone m L := hx
  exact ⟨⟨hv.1.le,(clock_small h.band.pos h.mild hz.2 hv).2⟩,hz⟩

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
