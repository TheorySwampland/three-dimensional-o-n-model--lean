module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Guard.Agreement

/-! Changing the quotation preserves the measured law and its dual. Old
graphs keep their old cut condition. A graph valid at the stronger
protection can also use its new cut condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Mixed (Graph)
open Acceleration.Start
open scoped Classical

variable {κ ι : Type} [Fintype κ] {F G : Frame κ}
    {b b' : Mark.Book κ} {g : Graph} {s : Atlas.Space}
    (U : (ι → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ)

theorem dual_at_ends (he : G.ends = F.ends) : Grade.dualAt G U = Grade.dualAt F U := by
  funext z
  rw [Grade.dualAt,Grade.dualAt,Grade.matrixAt,Grade.matrixAt,Grade.Raw.gram_ends he]

theorem scalar_same (hb : b' = b) (he : G.ends = F.ends)
    (hr : G.ratio.val = F.ratio.val) (hp : G.protect = F.protect) :
    Realization.scalar b' G U = Realization.scalar b F U := by
  rw [hb]
  funext v w y
  unfold Realization.scalar Graph.value Graph.state Mark.Book.code
  rw [dual_at_ends U he,show G.ratio = F.ratio from Subtype.ext hr,hp]

theorem old_row (hb : b' = b) (he : G.ends = F.ends) (hr : G.ratio.val = F.ratio.val)
    (γ : ℝ → ι → ℝ) (v : Graph) (w : Atlas.Space) :
    Realization.row b' {G with protect := F.protect} U γ v w =
      Realization.row b F U γ v w := by
  funext n
  rw [Realization.row,Realization.row,
    scalar_same U (G := {G with protect := F.protect}) (F := F) hb he hr rfl]

theorem strong_row (hb : b' = b) (he : G.ends = F.ends)
    (hr : G.ratio.val = F.ratio.val) (hp : F.protect ≤ G.protect) (hf : Fit F)
    (hw : Legal G.protect G.ratio.val (g.place s).2) (γ : ℝ → ι → ℝ) :
    Realization.row b' G U γ g s = Realization.row b F U γ g s := by
  have hs : Realization.scalar b' G U g s = Realization.scalar b F U g s := by
    rw [hb]
    funext y
    unfold Realization.scalar
    rw [dual_at_ends U he]
    exact Stitch.graph_value hp hr.symm hf b _ _ hw
  funext n
  rw [Realization.row,Realization.row,hs]

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
