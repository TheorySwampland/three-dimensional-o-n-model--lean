module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Evaluate the fixed-mark integral on its crossing interval and identify its leading coefficient. -/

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

def value (F : Frame) (w : Window) (v σ : ℝ) (z : Point 2) :=
  exp (3*v)*raw F w v σ z

def leading (F : Frame) (w : Window) (m L : ℝ) :=
  (zone m L).indicator (fun z => Source.quadratic z * raw F w 0 0 z)

def coefficient (F : Frame) (w : Window) (m L : ℝ) :=
  ∫ z, leading F w m L z

theorem finish_zero (hz : z ∉ zone m L) : finish F w m σ L z = 0 := by
  unfold finish
  exact integral_eq_zero_of_ae (Eventually.of_forall fun v => Set.indicator_of_notMem
    (show (v,z) ∉ pipe m σ L from fun h => hz h.2) _)

theorem finish_eq (hσ : 0 < σ) (hz : z ∈ zone m L) (hu : 0 ≤ u)
    (ht : pull (Q σ z) u = u) :
    finish F w m σ L z = ∫ v in (0:ℝ)..u, value F w v σ z := by
  rw [finish,intervalIntegral.integral_of_le hu,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  dsimp only
  have hh : (v,z) ∈ pipe m σ L ↔ v ∈ Ioc 0 u := by
    simp only [pipe,mem_ofPred_eq,mem_Ioc,hz,and_true,← pull_eq,
      crossing_iff (Q_nonneg hσ.le _) ht]
  by_cases hv : v ∈ Ioc 0 u
  · rw [after,Set.indicator_of_mem (hh.mpr hv),Set.indicator_of_mem hv]
    rfl
  rw [after,Set.indicator_of_notMem (mt hh.mp hv),Set.indicator_of_notMem hv]

theorem Joint.leading (h : Joint F w 0) (m L : ℝ) : Integrable (Delay.leading F w m L) := by
  have hi : Continuous Source.quadratic := Equator.Quiet.Sphere.smooth_radius.continuous.div_const 4
  have hj : Continuous (raw F w 0 0) :=
    Continuous.comp (f := fun z : Point 2 => ((0:ℝ),z)) h.raw_continuous
      (continuous_const.prodMk continuous_id)
  rw [Delay.leading,integrable_indicator_iff (zone_compact m L).isClosed.measurableSet]
  exact (hi.mul hj).continuousOn.integrableOn_compact (zone_compact ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
