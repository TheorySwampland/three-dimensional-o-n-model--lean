module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin

/-! The same deletion cost controls all centers and all white panels
in the block. The fivefold cube contains every site entering the
comparison, including the exact separating wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open Filter
open Relay.Collar (Dominates dominates_box)
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)
open NonGaussian (boxSum)

variable {ν : Channel.State} {r : ℕ}

/-- The law in the twentyfold box and the infinite state both resample
the enlarged cube together with its nearest exterior neighbours. -/
theorem local_updates (c : Site) (hr : 1 ≤ r) :
    InRegion betaChi (neighborhood (move c (box (2*r)))) (Screen.localLaw c r) := by
  have he : Relay.FreeExterior (Screen.localLaw c r) (move c (box (20*r))) :=
    .finite (Subset.refl _) PhaseDiagram.XY.aligned
  apply he.region
  exact (neighbors (neighbor_ball c (2*r))).trans
    ((neighbor_ball _ _).trans (Prediction.move_inside (by rw [Prediction.gap_self]; omega)))

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    Screen.Transfer ν := by
  obtain ⟨M,hM,hc⟩ := cost_inner ht
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr c J hj Y hy _
  have hd : Dominates ν (Screen.localLaw c r) (move c (box (5*r))) M := by
    have h := dominates_box (o := c) (show 1 ≤ 5*r by omega) hM
      (hc (5*r) (by omega)) (.full hν _)
    rw [show 4 * (5*r) = 20*r by omega] at h
    exact h
  have hv : neighborhood (move c (box (2*r))) ⊆ move c (box (5*r)) :=
    (neighbor_ball _ _).trans (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  exact white (boxSum ν r) hM.le (inRegion_of_gibbs (free_isGibbs hν) _)
    (local_updates c hr) hv hd (Prediction.move_inside (by rw [Prediction.gap_self]; omega)) hj hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer
