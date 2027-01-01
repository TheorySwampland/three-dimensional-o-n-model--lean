module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Read

/-! One added mark with its full correction against an arbitrary remote graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}



variable {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ : ℝ}

theorem mark_step (p : Grade.Sample l b η C A Δ) (he : F.ends = b.ends)
    (z : Arm.Anchor U) (h : Cut.Setup M K t α ρ n U g O) :
    Cut.Identity p M z t α ρ n g O := by
  obtain ⟨w,a⟩ := h.chart z
  simp only [Cut.Identity,Cut.Setup.joint p h a (Nat.le_succ n),
    Cut.Setup.joint p h a (le_refl (n+1)),Cut.Setup.project b p.L p.D h a,
    Cut.Setup.send p h a,Cut.Setup.receive p h a]
  exact Cut.strip p he z ρ t w _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
