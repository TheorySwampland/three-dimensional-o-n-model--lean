module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Projection

/-! Subtraction of rows before placement is exactly subtraction of their anchored vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match

open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology


variable {G : Reference.Source} {X Y : Sphere.Row}
    (s : Data Q K Δ) (hg : Reference.Generates G Q)

theorem record_join (h : X.square Q) (g : Y.square Q) (a b : ℝ) :
    record (h.join g a b) = a • record h + b • record g := by
  apply Lp.ext
  refine (record_ae _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [Lp.coeFn_smul a (record h),Lp.coeFn_smul b (record g),
    record_ae h,record_ae g] with ω h₁ h₂ h₃ h₄
  rw [Pi.add_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃,h₄]
  rfl

theorem read_join (hx : X.inside) (hy : Y.inside) (h : X.square Q) (g : Y.square Q)
    (a b : ℝ) : read s hg (hx.join hy a b) (h.join g a b) =
      a • read s hg hx h + b • read s hg hy g := by
  unfold read
  rw [← map_smul,← map_smul,← map_add]
  exact congrArg _ (Subtype.ext (record_join h g a b))

theorem anchored_join (hx : X.localCell) (hy : Y.localCell) (h : X.square Q) (g : Y.square Q)
    (a b : ℝ) : anchored s hg (hx.join hy a b) (h.join g a b) =
      a • anchored s hg hx h + b • anchored s hg hy g :=
  read_join s hg (hx.inside Δ) (hy.inside Δ)
    (h.anchor s.covariance hx.1) (g.anchor s.covariance hy.1) a b

theorem subtract (hx : X.localCell) (hy : Y.localCell) (h : X.square Q) (g : Y.square Q)
    (a : ℝ) : anchored s hg (hx.join hy 1 (-a)) (h.join g 1 (-a)) =
      anchored s hg hx h - a • anchored s hg hy g := by
  rw [anchored_join,one_smul,neg_smul,sub_eq_add_neg]

theorem difference (hx : X.localCell) (hy : Y.localCell) (h : X.square Q) (g : Y.square Q)
    (a : ℝ) : ‖anchored s hg hx h - a • anchored s hg hy g‖^2 ≤
      Sphere.Row.pair Q (Sphere.remainder X Y a) (Sphere.remainder X Y a) := by
  rw [← subtract]
  exact anchored_norm s hg _ _

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
