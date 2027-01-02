module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Pattern
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Pull a translated physical annulus back to the unit annulus. The change of volume is the cube of the actual radius, even though the addresses are lattice cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {c : Option (Fin F.ends.count)} {j : ℕ} {y : Point 2} {δ : ℝ}

open Flow.Joint.Density.Annulus (remote)
variable (F : Frame κ) (N : Tuning κ) (g : Sphere) (c : Option (Fin F.ends.count))
    (j : ℕ) (f : Point 2 → ℝ)

theorem rescale_mem (z : Point 2) :
    g.1 + g.2.val • z ∈ remote F N (Flow.vacant,g) (index c j) ↔ z ∈ region F N c j := by
  change (g.2.val * F.period^N.hollow * F.ratio.val^index c j ≤
    radius (g.1 + g.2.val • z - g.1) ∧
    radius (g.1 + g.2.val • z - g.1) <
      g.2.val * F.period^N.hollow * F.ratio.val^(index c j + 1)) ↔
    (1:ℝ) * F.period^N.hollow * F.ratio.val^index c j ≤ radius (z-0) ∧
      radius (z-0) < (1:ℝ) * F.period^N.hollow * F.ratio.val^(index c j + 1)
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul g.2.property.le,sub_zero,one_mul,
    mul_assoc g.2.val,mul_assoc g.2.val,mul_le_mul_iff_right₀ g.2.property,
    mul_lt_mul_iff_right₀ g.2.property]

theorem rescale_indicator :
    (region F N c j).indicator (fun z => g.2.val^3 * f (g.1 + g.2.val • z)) =
    fun z => g.2.val^3 * (remote F N (Flow.vacant,g) (index c j)).indicator f
      (g.1 + g.2.val • z) := by
  funext z
  by_cases hz : z ∈ region F N c j
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem ((rescale_mem F N g c j z).mpr hz)]
  rw [Set.indicator_of_notMem hz,
    Set.indicator_of_notMem (mt (rescale_mem F N g c j z).mp hz),mul_zero]

theorem measurable_remote :
    MeasurableSet (remote F N (Flow.vacant,g) (index c j)) :=
  (measurable_const.prodMk measurable_id)
    (F.measurableSet_beyond N (h := (Prod.snd : Hulled → Sphere)) measurable_snd 0)

theorem rescale_integrable (hi : IntegrableOn f (remote F N (Flow.vacant,g) (index c j))) :
    IntegrableOn (fun z => g.2.val^3 * f (g.1 + g.2.val • z)) (region F N c j) := by
  rw [← integrable_indicator_iff (measurable_region ..),rescale_indicator]
  exact (((hi.integrable_indicator (measurable_remote ..)).comp_add_left g.1).comp_smul
    g.2.property.ne').const_mul _

theorem rescale_integral :
    (∫ z in remote F N (Flow.vacant,g) (index c j), f z) =
      ∫ z in region F N c j, g.2.val^3 * f (g.1 + g.2.val • z) := by
  rw [← integral_indicator (measurable_remote ..),← integral_indicator (measurable_region ..),
    rescale_indicator]
  exact Stress.WardFlux.integral_scale_shift _ _ g.2.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
