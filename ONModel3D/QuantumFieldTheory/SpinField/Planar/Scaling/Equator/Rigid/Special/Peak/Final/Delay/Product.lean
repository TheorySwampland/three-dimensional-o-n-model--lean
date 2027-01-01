module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Inside
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Place both versions of the central time integral on finite product domains. -/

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

def before (F : Frame) (w : Window) (m σ L : ℝ) :=
  (tube m σ L).indicator (fun p => Seam.k F w p.1 σ p.2)

def after (F : Frame) (w : Window) (m σ L : ℝ) :=
  (pipe m σ L).indicator (fun p => exp (3*p.1)*raw F w p.1 σ p.2)

def start (F : Frame) (w : Window) (m σ L : ℝ) (x : Point 2) :=
  ∫ v, before F w m σ L (v,x)

def finish (F : Frame) (w : Window) (m σ L : ℝ) (z : Point 2) :=
  ∫ v, after F w m σ L (v,z)

namespace Cut

variable (h : Cut m σ L)
include h

theorem before_integrable (hf : Joint F w σ) :
    Integrable (before F w m σ L) (volume.prod volume) := by
  rw [before,integrable_indicator_iff (tube_measurable h.band.pos.le ..)]
  have hi := (show Continuous (fun p : ℝ × Point 2 => Seam.k F w p.1 σ p.2) from hf)
  exact (hi.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_closedBall ..))).mono_set h.tube_subset

theorem after_integrable (hf : Joint F w σ) :
    Integrable (after F w m σ L) (volume.prod volume) := by
  rw [after,integrable_indicator_iff (pipe_measurable h.band.pos.le ..)]
  have hi := (show Continuous (fun p : ℝ × Point 2 => exp (3*p.1)) by fun_prop).mul
    hf.raw_continuous
  exact (hi.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (zone_compact ..))).mono_set h.pipe_subset

theorem start_integrable (hf : Joint F w σ) : Integrable (start F w m σ L) :=
  (h.before_integrable hf).integral_prod_right

theorem finish_integrable (hf : Joint F w σ) : Integrable (finish F w m σ L) :=
  (h.after_integrable hf).integral_prod_right

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
