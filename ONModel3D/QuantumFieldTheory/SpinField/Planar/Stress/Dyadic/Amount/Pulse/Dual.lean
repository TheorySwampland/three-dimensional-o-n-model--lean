module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Product
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# A finite white panel in the local free box

The exact sites may include pins already present in the common
window. The estimate uses resampling only in the seven-width cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory InformationTheory ProbabilityTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Critical NonGaussian Scaling.Equator.Window.Ramp
open scoped ENNReal Classical


open UniqueCFT.Entropy

theorem trueInfo_cube (X : ℝ) {y : Site} {B : ℕ}
    {S U V : Finset Site} {Y : Panel} (hB : 0 < B)
    (hS : S ⊆ move y (box (7 * B))) (hU : U ⊆ move y (box (7 * B)))
    (hV : V ⊆ move y (box (7 * B))) (hY : Y.support ⊆ move y (box (7 * B)))
    (huv : Disjoint U V) :
    trueInfo (Block.law y (5 * B)) S U V (Register.signal Y X) = ENNReal.ofReal
      (cmi (White.H (Block.law y (5 * B)) X) (truth U) (truth S ∪ Y.read) (truth V)) := by
  have h : neighborhood (move y (box (7 * B))) ⊆ move y (box (4 * (5 * B))) :=
    (PhaseDiagram.XY.Current.Packing.neighborhood_move_subset y _).trans
      (Finset.map_subset_map.mpr
        ((Activation.neighborhood_box _).trans (Cut.box_subset (by omega))))
  have hm : ResamplesWindow betaChi (move y (box (7 * B))) (Block.law y (5 * B)) :=
    fun F => integral_resample_of_interior betaChi h 0 (exterior 0) (StatisticalMechanics.observe F)
  exact Register.trueInfo_exact X hm hS hU hV hY huv

theorem trueInfo_bound (X : ℝ) {y : Site} {B : ℕ}
    {S U V : Finset Site} {Y : Panel} (hB : 0 < B)
    (hS : S ⊆ move y (box (7 * B))) (hU : U ⊆ move y (box (7 * B)))
    (hV : V ⊆ move y (box (7 * B))) (hY : Y.support ⊆ move y (box (7 * B)))
    (huv : Disjoint U V) :
    trueInfo (Block.law y (5 * B)) S U V (Register.signal Y X) ≤ ENNReal.ofReal
      (cmi (White.H (Block.law y (5 * B)) X) (truth U) (truth S ∪ Y.read) (truth V)) :=
  (trueInfo_cube X hB hS hU hV hY huv).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
