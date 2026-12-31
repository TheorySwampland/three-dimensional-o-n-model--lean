module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Displace

/-! On the cleared region the clipped output equals the physical joined
graph. This identifies its translate without using a value outside that region. -/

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

include p in
theorem output_slide (i : Fin F.ends.count) (n : ℕ) (w : Fiber F u r X)
    (y : Space) (hy : y ∈ region r X) (hv : (w.val,y) ∈ vacant F T b) :
    output i T b n (slide e w) (y + Volume.center (r • embed z)) =
      (z + (output i T b n w y).1,slide e (output i T b n w y).2) := by
  have hv' : ((slide e w).val,y + Volume.center (r • embed z)) ∈ vacant F T b :=
    (vacant_translate F T b w.val y (r • embed z)).mpr hv
  have hy' := (region_add p.spacing e y).mpr hy
  refine Prod.ext (site_add p.spacing z y) (Subtype.ext ?_)
  refine (p.support (w := slide e w) (Finset.Subset.refl _) (slide e w).property
    hy' hv' i n).1.trans ?_
  exact (added_translate F i T b n w.val y (r • embed z)).trans
    (congrArg (moveGraph (r • embed z))
      (p.support (w := w) (Finset.Subset.refl _) w.property hy hv i n).1.symm)

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
