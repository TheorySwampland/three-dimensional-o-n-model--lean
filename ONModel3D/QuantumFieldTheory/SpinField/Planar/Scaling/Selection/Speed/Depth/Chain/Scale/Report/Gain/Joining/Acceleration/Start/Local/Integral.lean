module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Output

/-! Transport the actual two integrals against corresponding tests.
The inward test is used only where its density can be nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Volume (Space)
open Support (slide)
open Letter.Period.Magnetic.Placement renaming translate → moveGraph
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {Y : Finset Site} {z : Site}

namespace Placement

variable (p : Placement F u r U T b) (e : Register.shift z X = Y)

variable (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X))
  (g : Table.Map (Site × Fiber F u r Y))
  (h : ∀ x q, g (z+x,slide e q) = f (x,q))

include p h in
theorem arm_integral (i : Fin F.ends.count) (a : Wide) (n : ℕ) :
    (∫ y in region r Y, restrictDensity F i T b a n ((slide e w).val,y) *
      g (output i T b n (slide e w) y)) =
    ∫ y in region r X, restrictDensity F i T b a n (w.val,y) * f (output i T b n w y) := by
  apply integral_region_add p.spacing e
  intro y hy
  have hm : (slide e w).val = moveGraph (r • embed z) w.val := rfl
  rw [hm,restrictDensity_translate]
  by_cases hv : (w.val,y) ∈ vacant F T b
  · rw [p.output_slide e i n w y hy hv]
    exact congrArg (_ * ·) (h _ _)
  rw [restrictDensity,Set.indicator_of_notMem hv,zero_mul,zero_mul]

include p h in
theorem vacuum_integral :
    (∫ y in region r Y, subtraction F T b ((slide e w).val,y) * g (site r y,slide e w)) =
    ∫ y in region r X, subtraction F T b (w.val,y) * f (site r y,w) := by
  apply integral_region_add p.spacing e
  intro y _
  have hm : (slide e w).val = moveGraph (r • embed z) w.val := rfl
  rw [hm,subtraction_translate,site_add p.spacing,h]

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
