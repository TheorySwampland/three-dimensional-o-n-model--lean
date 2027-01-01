module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Express the missed part of the original integral at a fixed spatial point. -/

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

def test (m L : ℝ) (x : Point 2) := {v : ℝ | position v x ∈ zone m L}

def missed (F : Frame) (w : Window) (m σ L : ℝ) (x : Point 2) (v : ℝ) :=
  mask m σ x * Seam.k F w v σ x -
    (test m L x).indicator (fun t => Seam.k F w t σ x) v

theorem missed_eq (h : Cut m σ L) (hf : Joint F w σ) (x : Point 2) :
    slice F w m 0 σ x - start F w m σ L x =
      ∫ v in (0:ℝ)..log (D σ x), missed F w m σ L x v := by
  let I := Ioc (0:ℝ) (log (D σ x))
  let f := fun v => Seam.k F w v σ x
  have hi : Continuous f := by simpa only [add_zero] using hf.path x 0
  have ht : MeasurableSet (test m L x) :=
    (zone_compact m L).isClosed.measurableSet.preimage
      (position_continuous.comp (continuous_id.prodMk continuous_const)).measurable
  have hh := (period h.band.pos.le x).1
  have he : IntegrableOn f I := (hi.intervalIntegrable 0 _).1
  have hv : start F w m σ L x = ∫ v in I, (test m L x).indicator f v := by
    rw [start,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    change before F w m σ L (v,x) = I.indicator ((test m L x).indicator f) v
    by_cases hx : v ∈ I
    · rw [Set.indicator_of_mem hx]
      by_cases hy : v ∈ test m L x
      · simp only [before,Set.indicator_of_mem (show (v,x) ∈ tube m σ L from ⟨hx,hy⟩),
          Set.indicator_of_mem hy,f]
      rw [before,Set.indicator_of_notMem (show (v,x) ∉ tube m σ L from fun h => hy h.2),
        Set.indicator_of_notMem hy]
    rw [before,Set.indicator_of_notMem (show (v,x) ∉ tube m σ L from fun h => hx h.1),
      Set.indicator_of_notMem hx]
  rw [slice,piece,intervalIntegral.integral_of_le hh,hv,intervalIntegral.integral_of_le hh,
    ← integral_const_mul]
  simp only [add_zero]
  exact (integral_sub (he.const_mul (mask m σ x)) (he.indicator ht)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
