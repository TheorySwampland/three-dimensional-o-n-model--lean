module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Label
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Tie
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The nearest-cell convention is equivariant outside the null
set of half-integer coordinates. This suffices for all volume terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

theorem nearest_turn (g : Group3) {x : Point 2} (h : nearest (-x) = -nearest x) :
    nearest (point_linear g.1 x) = site g.1 (nearest x) := by
  funext i
  change ⌊(g.1⁻¹).pull Neg.neg x i + 1/2⌋ = (g.1⁻¹).pull Neg.neg (nearest x) i
  simp only [Signed.pull,Signed.twist]
  split
  · exact congrFun h _
  rfl

theorem site_turn (g : Group3) (hr : 0 < r) :
    ∀ᵐ z ∂(volume : Measure Space), Acceleration.Start.Local.site r (Cube.spin g.1 z) =
      site g.1 (Acceleration.Start.Local.site r z) := by
  have hh := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr.ne')).ae
    Stress.Fixed.Construction.Mesh.Root.ae_nearest_neg
  filter_upwards [(PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae hh] with z hz
  change nearest (r⁻¹ • point_linear g.1 (WithLp.ofLp z)) = _
  rw [← map_smul]
  exact nearest_turn g hz

theorem integral (e : X.image (site g.1) = Y) (hr : 0 < r)
    (a c : Space → ℝ)
    (h : ∀ z ∈ region r X, Acceleration.Start.Local.site r (Cube.spin g.1 z) =
      site g.1 (Acceleration.Start.Local.site r z) → a z = c (Cube.spin g.1 z)) :
    (∫ z in region r X, a z) = ∫ z in region r Y, c z := by
  rw [← integral_indicator (region_measurable r X),← integral_indicator (region_measurable r Y),
    ← (Cube.spin g.1).measurePreserving.integral_comp
      (Cube.spin g.1).toHomeomorph.measurableEmbedding ((region r Y).indicator c)]
  refine integral_congr_ae ?_
  filter_upwards [site_turn g hr] with z hz
  have hm : Cube.spin g.1 z ∈ region r Y ↔ z ∈ region r X := by
    change Acceleration.Start.Local.site r (Cube.spin g.1 z) ∈ Y ↔
      Acceleration.Start.Local.site r z ∈ X
    rw [hz,← e]
    refine ⟨fun hi => ?_,fun hi => mem_image_of_mem _ hi⟩
    obtain ⟨x,hx,he⟩ := mem_image.mp hi
    exact (site g.1).injective he ▸ hx
  by_cases hv : z ∈ region r X
  · rw [Set.indicator_of_mem hv,Set.indicator_of_mem (hm.mpr hv),h z hv hz]
  rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem (mt hm.mp hv)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
