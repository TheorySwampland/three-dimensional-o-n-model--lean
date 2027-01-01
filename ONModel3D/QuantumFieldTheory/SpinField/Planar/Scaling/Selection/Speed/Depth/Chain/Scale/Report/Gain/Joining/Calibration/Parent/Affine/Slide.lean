module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.SinglePair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Recenter

/-! Combining the signed comparison with exact translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Turn (polarity_assemble tested_slot assembled)
open Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial.Place (act stack_mem)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

open QFTInfra.Foundation (Point)
variable {a b : Point 2}
open Letter.Period.Magnetic.Placement (translate translate_price)
open Turn (tested_reindex Paired Same)

theorem slide_point {z : Site} (e : Register.shift z X = Y) (w : Fiber F u r X) :
    Support.displace e (Support.point η w) = Support.point η (Support.slide e w) := by
  rw [Support.displace,Support.point,map_smul,N.reindex_dirac,Support.point]
  exact congrArg (fun c : ℝ => c • N.dirac (Support.slide e w)) (translate_price _ _ _ _).symm

theorem slide {x : Space F u r X} {y : Space F u r Y} {z : Site}
    (h : Paired η g x y) (e : Register.shift z Y = Y') :
    Twin η g (r • embed z) x (Support.displace e y) := by
  intro L R hl hr hp
  refine h L (R.comp (Support.displace e)) hl (tested_reindex _ _ hr) ?_
  intro i j hij
  rw [ContinuousLinearMap.comp_apply,slide_point]
  refine hp i _ ?_
  change _ = nodes (translate (r • embed z) j.val)
  rw [Turn.translated,← hij,image_image]
  rfl

theorem unmoved {x : Space F u r X} {y : Space F u r Y}
    (h : Paired η g x y) : Twin η g 0 x y := by
  simpa only [Support.displace_zero,map_zero,smul_zero] using slide h (Support.shift_zero Y)

theorem single {x y : Slot.Mass F u} (h : Same η (Cube.push g x) y) (r : ℝ) :
    Twin η g 0 (Support.toSingle r x) (Support.toSingle r y) :=
  unmoved (h.single r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
