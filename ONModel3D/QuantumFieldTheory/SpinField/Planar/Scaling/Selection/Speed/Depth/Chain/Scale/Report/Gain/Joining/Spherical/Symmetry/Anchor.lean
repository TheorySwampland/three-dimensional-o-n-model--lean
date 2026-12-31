module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Linear

/-! The anchor changes only the spatial windows. Internal signed equivariance therefore survives anchor placement and radial projection. -/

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

namespace Symmetry

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Recovery.Letter.Restart.Symmetry (point spin)
open Stress.Multiple.Expansion.Window (placeTest)
open Meet.Restart.Tagged
open Letter.Packet.Field (transform_ae)
open Planar.Recovery.Layer.Match

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)
    {G : Reference.Source} {X Y : Sphere.Row}

def place (Δ : ℝ) (r : Spacing) (x : Point 2) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  r.val ^ (Δ - 3) • (SchwartzMap.compSubConstCLM ℝ x).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space r).symm)

theorem place_test (Δ : ℝ) (r : Spacing) (x : Point 2) (f : RealTest) (j : Fin 2) :
    place Δ r x (componentTest (N := 2) j f) = componentTest (N := 2) j (placeTest Δ r x f) := by
  apply SchwartzMap.ext
  intro z
  change r.val^(Δ-3) • (f ((Dilation.space r).symm (z - x)) • EuclideanSpace.single j (1:ℝ)) =
    (placeTest Δ r x f z) • EuclideanSpace.single j (1:ℝ)
  rw [smul_smul]
  rfl

def placeField (Δ : ℝ) (r : Spacing) (x : Point 2) (ω : Field 2) : Field 2 :=
  ω.comp (place Δ r x)

theorem move_apply (Δ : ℝ) (r : Spacing) (x : Point 2) (X : Sphere.Row) (ω : Field 2) :
    (X.move Δ r x).apply ω = X.apply (placeField Δ r x ω) := by
  apply congrArg X.rule
  funext i
  exact congrArg ω (place_test Δ r x (X.test i) (X.color i)).symm

theorem internal (g : Internal) (Δ : ℝ) (r : Spacing) (x : Point 2) (ω : Field 2) :
    placeField Δ r x (Omit.transform (1,g) ω) =
      Omit.transform (1,g) (placeField Δ r x ω) := by
  apply ContinuousLinearMap.ext
  intro f
  apply congrArg ω
  apply SchwartzMap.ext
  intro z
  change Recovery.Letter.Restart.Symmetry.spin g (r.val^(Δ-3) • f ((Dilation.space r).symm ((Recovery.Letter.Restart.Symmetry.point 1).symm z-x))) =
    r.val^(Δ-3) • Recovery.Letter.Restart.Symmetry.spin g (f ((Recovery.Letter.Restart.Symmetry.point 1).symm ((Dilation.space r).symm (z-x))))
  rw [map_one,map_smul]
  rfl

theorem anchor_transform (g : Internal) {a : ℝ}
    (h : ∀ ω, X.apply (Omit.transform (1,g) ω) = a * Y.apply ω) (ω : Field 2) :
    (X.anchor Δ).apply (Omit.transform (1,g) ω) = a * (Y.anchor Δ).apply ω := by
  unfold Sphere.Row.anchor Sphere.Row.translate Sphere.Row.shrink
  rw [move_apply,move_apply,internal,internal,h,move_apply,move_apply]

theorem anchored_action (hg : Reference.Generates G Q) (hx : X.localCell) (hy : Y.localCell)
    (hX : X.square Q) (hY : Y.square Q) (g : Internal) {a : ℝ}
    (h : ∀ ω, X.apply (Omit.transform (1,g) ω) = a * Y.apply ω) :
    action s ho (1,g) (Cell.anchored s hg hx hX) = a • Cell.anchored s hg hy hY := by
  let P : Inner Q 0 Sphere.unit :=
    ⟨_,Cell.inside_unit hg (hx.inside Δ) (hX.anchor s.covariance hx.1)⟩
  let F : Inner Q 0 Sphere.unit :=
    ⟨_,Cell.inside_unit hg (hy.inside Δ) (hY.anchor s.covariance hy.1)⟩
  have ht := transform_ae s.covariance ho (1,g)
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

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
