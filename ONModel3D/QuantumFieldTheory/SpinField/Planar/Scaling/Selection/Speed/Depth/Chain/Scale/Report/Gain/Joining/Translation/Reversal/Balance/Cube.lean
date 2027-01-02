module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Register

/-! The actual old-leg address is determined by the small ball when one is available. Rotating the graph therefore preserves it or leaves both probes without an address. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Finset Network Network.Flow Network.Flow.Room MeasureTheory
open Network.Flow.Mark.Tree (nodes)
open Recovery.Letter.Restart.Symmetry (Group3 site embed_site point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber Carrier)
open Acceleration.Start
open Precision.Seed (Bare)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r v : ℝ} {X Y : Finset Site} {g : Group3}
    (hf : Fit F) (hr : 0 < r) (hv : u+v ≤ r) (w : Fiber F u r X) (w' : Fiber F u r Y)
    (he : (nodes w.val).image (Cube.item g) = nodes w'.val)
    (e : X.image (site g.1) = Y)

theorem fits_cube (F : Frame κ) (g : Group3) (v r : ℝ) (x : Site) (i : Item) :
    fits F v r (site g.1 x) (Cube.item g i) ↔ fits F v r x i := by
  rw [fits,fits,Cube.center_item,Cube.last,embed_site,← point_linear_apply,← map_smul,
    ← map_sub,LinearIsometryEquiv.norm_map]

include hf hr hv he in
theorem report_cube {i : Item} (hi : i ∈ nodes w.val) :
    let k := report F u v r X i
    let k' := report F u v r Y (Cube.item g i)
    k' = site g.1 k ∨ k' ∉ Y ∧ k ∉ X := by
  let x := Contact.cell F u r X i
  let y := Contact.cell F u r Y (Cube.item g i)
  have hi' : Cube.item g i ∈ nodes w'.val := he ▸ mem_image_of_mem _ hi
  by_cases hx : fits F v r x i
  · left
    rw [hit hf hr hv w.property hi hx]
    exact hit hf hr hv w'.property hi' ((fits_cube F g v r x i).mpr hx)
  have hy : ¬ fits F v r y (Cube.item g i) := by
    intro hy
    have ht := unique_site hf hr hv ((fits_cube F g u r x i).mpr (cell w.property hi).2) hy
    exact hx ((fits_cube F g v r x i).mp (ht.symm ▸ hy))
  right
  exact ⟨by rw [report,ite_eq_right hy]; exact skipped_out _,
    by rw [report,ite_eq_right hx]; exact skipped_out _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
