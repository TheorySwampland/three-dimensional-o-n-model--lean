module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Field

/-! Transfer the two signed colors at the original anchor without rotating the law by arbitrary angles. -/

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

namespace Permutation

open Symmetry (anchor_transform)

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Recovery.Letter.Restart.Symmetry (point spin)
open Stress.Multiple.Expansion.Window (placeTest)
open Meet.Restart.Tagged
open Planar.Recovery.Layer.Match

variable (s : Data Q K Δ) (ho : SignedLaw Q)
    {G : Reference.Source} {X Y : Sphere.Row}

theorem anchored_action (hg : Reference.Generates G Q) (hx : X.localCell) (hy : Y.localCell)
    (hX : X.square Q) (hY : Y.square Q) (g : Internal) {a : ℝ}
    (h : ∀ ω, X.apply (Omit.transform (1,g) ω) = a * Y.apply ω) :
    action s ho (1,g) (Cell.anchored s hg hx hX) = a • Cell.anchored s hg hy hY := by
  let P : Inner Q 0 Sphere.unit :=
    ⟨_,Cell.inside_unit hg (hx.inside Δ) (hX.anchor s.covariance hx.1)⟩
  let F : Inner Q 0 Sphere.unit :=
    ⟨_,Cell.inside_unit hg (hy.inside Δ) (hY.anchor s.covariance hy.1)⟩
  have ht := ho.transform_ae s.covariance (1,g)
  have he : pull s ho (1,g) P.val = (a • F : Inner Q 0 Sphere.unit).val := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ ht).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul a F.val).symm
    filter_upwards [ht.quasiMeasurePreserving.ae
      (Cell.record_ae (hX.anchor s.covariance hx.1)),
      Cell.record_ae (hY.anchor s.covariance hy.1)] with ω h₁ h₂
    change P.val (Omit.transform (1,g) ω) = a * F.val ω
    exact h₁.trans ((anchor_transform g h ω).trans (congrArg (a * ·) h₂.symm))
  exact (inward_action s ho _ _ _ he).symm.trans (map_smul _ _ _)

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
