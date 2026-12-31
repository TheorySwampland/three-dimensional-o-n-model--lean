module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Shift

/-! Lattice shifts commute with nearest-cell registration, including on cell
boundaries. A change of variables moves the whole integration region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (nearest_add embed)

variable {Y : Finset Site} {z : Site}

theorem site_add (hr : 0 < r) (z : Site) (y : Space) :
    site r (y + Volume.center (r • embed z)) = z + site r y := by
  change Stress.Fixed.Construction.Mesh.Root.nearest
    (r⁻¹ • (WithLp.ofLp y + r • embed z)) = _
  rw [smul_add,inv_smul_smul₀ hr.ne',nearest_add,add_comm]
  rfl

theorem region_add (hr : 0 < r) (e : Register.shift z X = Y) (y : Space) :
    y + Volume.center (r • embed z) ∈ region r Y ↔ y ∈ region r X := by
  change site r (y + Volume.center (r • embed z)) ∈ Y ↔ site r y ∈ X
  rw [site_add hr,← e,Register.add_mem]

theorem integral_region_add (hr : 0 < r) (e : Register.shift z X = Y)
    (f g : Space → ℝ) (h : ∀ y ∈ region r X, g (y + Volume.center (r • embed z)) = f y) :
    (∫ y in region r Y, g y) = ∫ y in region r X, f y := by
  rw [← integral_indicator (region_measurable r Y),← integral_indicator (region_measurable r X),
    ← integral_add_right_eq_self _ (Volume.center (r • embed z))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (region r Y).indicator g (y + Volume.center (r • embed z)) = (region r X).indicator f y
  by_cases hy : y ∈ region r X
  · rw [Set.indicator_of_mem ((region_add hr e y).mpr hy),Set.indicator_of_mem hy,h y hy]
  rw [Set.indicator_of_notMem (mt (region_add hr e y).mp hy),Set.indicator_of_notMem hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
