module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Volume

/-! The constant interior charge integrates exactly to its original coefficient under the geometry used to choose the unused letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Metric Network
open Network.Volume (Space center dist_center unitVolume unitVolume_pos ball_volume)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Start.Local (site region site_measurable region_measurable)
open scoped Classical ENNReal
variable {r u v : ℝ} {y : Space} {x : Site} {M V : Finset Site}

theorem integral_core (hr : 0 < r) (hu : r/2 ≤ u) (hv : 0 ≤ v)
    (h : u+v < r) (x : Site) (a : ℝ) :
    (∫ _y in core r u v x, density r u v x * a) = a := by
  rw [setIntegral_const,smul_eq_mul,density,
    mul_inv_cancel_left₀ (volume_pos hr hu hv h x).ne']

theorem integral_cell (hr : 0 < r) (hu : r/2 ≤ u) (hv : 0 ≤ v)
    (h : u+v < r) (hx : x ∈ V) (a : ℝ) :
    (∫ y in region r V, (core r u v x).indicator (fun _ => density r u v x * a) y) = a := by
  rw [setIntegral_indicator (measurable_core ..),
    Set.inter_eq_self_of_subset_right (subset_region hr hu h hx),integral_core hr hu hv h]

theorem integral_pick (hr : 0 < r) (hu : r/2 ≤ u) (hv : 0 ≤ v)
    (h : u+v < r) (S : Finset ↥M) (i : ↥M) (hi : i ∉ S) (hx : i.val ∈ V)
    (w : Flow.Family) (a : ℝ) :
    (∫ y in region r V, (core r u v i.val).indicator (fun z =>
      if (choose r M).pick S (w,z) = some i then density r u v i.val * a else 0) y) = a := by
  refine Eq.trans ?_ (integral_cell hr hu hv h hx a)
  apply setIntegral_congr_fun (region_measurable ..)
  intro y _
  by_cases hy : y ∈ core r u v i.val
  · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,
      ite_eq_left (choose_core hr hu h S w i hi hy)]
  rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
