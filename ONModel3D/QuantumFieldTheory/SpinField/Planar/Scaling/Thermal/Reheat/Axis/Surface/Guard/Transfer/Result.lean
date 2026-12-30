module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer

/-! Transfer the screening estimate from the twentyfold free box to
any admissible larger sample and to the infinite thermal law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Finset NonGaussian
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay.Collar (Dominates)
open UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {β : ℝ} {ν μ : Channel.State} {U V J W P Z : Finset Site} {M : ℝ}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

open Infrared.Panel.White.Spatial.Reference (finite_box dominates_box)
open Planar.Stress.Fixed.Construction.WallGate (heatedPinning)
open Planar.Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)
open NonGaussian (boxSum)
open Equator.Window.Prediction (move_inside gap_self)
open Detect.Window.Ramp.Budget.Density (in_region)

private theorem updates {r : ℕ} (hr : 1 ≤ r) (b : Band) (c : Site)
    {Λ : Finset Site} (hΛ : move c (box (20*r)) ⊆ Λ) :
    InRegion b (neighborhood (move c (box (2*r)))) (XY.freeLaw b Λ) :=
  in_region XY.aligned (((neighbors (neighbor_ball c (2*r))).trans
    (neighbor_ball _ _)).trans ((move_inside (by rw [gap_self]; omega)).trans hΛ))

theorem bound (ht : Current.BoundedTwist) : Sheet.Screen.Transfer := by
  obtain ⟨M,hM,h⟩ := heatedPinning ht
  refine ⟨M,1,hM,zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr b _ c J hj Y hy _ ν hν
  have h₀ : 1 ≤ 5*r := by omega
  have hcost := (h b (Length.in_band b.property).1.le (Length.in_band b.property).2 _ h₀).1
  have h₁ : 4 * (5*r) = 20*r := by omega
  have hv : neighborhood (move c (box (2*r))) ⊆ move c (box (5*r)) :=
    (neighbor_ball _ _).trans (move_inside (by rw [gap_self]; omega))
  have hh : InRegion b (neighborhood (move c (box (2*r)))) ν ∧
      Dominates ν (XY.freeLaw b (move c (box (20*r)))) (move c (box (5*r))) M := by
    rcases hν with rfl | ⟨n,rfl,hn⟩
    · refine ⟨LayerBridge.Surface.inRegion_of_gibbs (XY.freeState_gibbs b) _,?_⟩
      simpa only [h₁] using dominates_box (o := c) b h₀ hM hcost
    · have he : move c (box (20*r)) ⊆ box n :=
        (move_inside (by rw [gap_self]; omega)).trans hn
      refine ⟨updates hr b c he,?_⟩
      have he' : move c (box (4*(5*r))) ⊆ box n := by rwa [h₁]
      have hf := finite_box b h₀ hM hcost he' XY.aligned
      rw [h₁] at hf
      exact hf
  exact white (boxSum (XY.freeState b) r) hM.le hh.1
    (updates hr b c (Subset.refl _)) hv hh.2
    (move_inside (by rw [gap_self]; omega)) hj hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer
end
