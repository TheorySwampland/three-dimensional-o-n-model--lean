module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Order

/-! Turn a valid diagram from the larger protection frame into the smaller one without changing its cut code, chart state or magnetic value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J : Type} [CommRing J] {z : Atlas.Space}

open Speed.Depth.Radial.Magnetic.Word
open Diagram.Forest (children roots IsParent)
variable {F G : Frame κ} {O : Family} {A D B : ℝ} {i j : Item}

variable (h : F.protect ≤ G.protect) (he : F.ratio.val = G.ratio.val) (hf : Fit F)

include h he hf

theorem legal (hw : Legal G.protect G.ratio.val O.2) : Legal F.protect F.ratio.val O.2 := by
  rw [he]
  exact relax hf.one h G.ratio_ge hw

variable [Fintype κ] (b : Book κ)

theorem code (hw : Legal G.protect G.ratio.val O.2) : b.code G O = b.code F O := by
  rw [Book.code,Book.code,he]
  exact same_program _ hf.one h G.ratio_ge hw

variable [Algebra ℝ J] (L : Space J →ₗ[J] J) (d : Module.End J (κ → J))

theorem state (hw : Legal G.protect G.ratio.val O.2) :
    b.state L d G O = b.state L d F O := by
  rw [Book.state,Book.state,code h he hf b hw,show F.ratio = G.ratio from Subtype.ext he]

theorem graph_state {g : Graph} (hw : Legal G.protect G.ratio.val (g.place z).2) :
    g.state z b L d G = g.state z b L d F := by
  rw [Graph.state,Graph.state,code h he hf b hw,show F.ratio = G.ratio from Subtype.ext he]

theorem graph_value {g : Graph} (hw : Legal G.protect G.ratio.val (g.place z).2) :
    g.value z b L d G = g.value z b L d F :=
  congrArg L (graph_state h he hf b L d hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
