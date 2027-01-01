module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Duration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Trim after dilation so that the central integral has a stationary spatial support. -/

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

structure Cut (m σ L : ℝ) : Prop where
  band : Band m m σ
  large : 2 ≤ L
  small : L ≤ exp (m/8)
  mild : σ*L^2 ≤ 1

def zone (m L : ℝ) := {z : Point 2 | ‖z‖ ∈ Icc (exp (-(m/8))) L}

def tube (m σ L : ℝ) := {p : ℝ × Point 2 |
  p.1 ∈ Ioc 0 (log (D σ p.2)) ∧ position p.1 p.2 ∈ zone m L}

def pipe (m σ L : ℝ) := {p : ℝ × Point 2 |
  p.1 ∈ Ioc 0 (log (D σ (position (-p.1) p.2))) ∧ p.2 ∈ zone m L}

theorem position_continuous :
    Continuous (fun p : ℝ × Point 2 => position p.1 p.2) := by
  unfold position
  fun_prop

theorem zone_compact (m L : ℝ) : IsCompact (zone m L) := by
  refine (isCompact_closedBall (0:Point 2) L).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  exact fun x hx => Metric.mem_closedBall.mpr ((dist_zero_right x).le.trans hx.2)

theorem tube_measurable (hσ : 0 ≤ σ) (m L : ℝ) : MeasurableSet (tube m σ L) :=
  ((isOpen_lt continuous_const continuous_fst).measurableSet.inter
    (isClosed_le continuous_fst ((time_continuous hσ).comp continuous_snd)).measurableSet).inter
      ((zone_compact m L).isClosed.measurableSet.preimage position_continuous.measurable)

theorem pipe_iff (m σ L v : ℝ) (x : Point 2) :
    (v,position v x) ∈ pipe m σ L ↔ (v,x) ∈ tube m σ L := by
  simp only [pipe,tube,mem_ofPred_eq,position_inv]

theorem pipe_measurable (hσ : 0 ≤ σ) (m L : ℝ) : MeasurableSet (pipe m σ L) := by
  let f := fun p : ℝ × Point 2 => (p.1,position (-p.1) p.2)
  have hf : Continuous f := by unfold f position; fun_prop
  have hi : pipe m σ L = f ⁻¹' tube m σ L := by
    ext ⟨v,z⟩
    have he := pipe_iff m σ L v (position (-v) z)
    rw [show position v (position (-v) z) = z from by simpa using position_inv (-v) z] at he
    exact he
  rw [hi]
  exact (tube_measurable hσ m L).preimage hf.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
