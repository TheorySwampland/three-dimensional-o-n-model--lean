module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Registration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Joint

/-! Transport both raw states into a common chart and read the product in the underlying physical program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network Network.Flow Network.Flow.Mark
open Projection.Registration (Model)
open Projection.Registration.Patch
open Projection.Registration.Patch.Cut (OpenAt Packed)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F}
    {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide} {C A Δ : ℝ}
    {g h : Graph} {z v w : Atlas.Space}

def joint (p : Grade.Raw l b η C A Δ) (z v w : Atlas.Space)
    (x y : Space ℝ) := p.L (lift ℝ z w x * lift ℝ v w y)

set_option maxHeartbeats 1000000 in
theorem joint_read (p : Grade.Raw l b η C A Δ) (hf : Fit F)
    (hg : Packed M g) (hh : Packed M h) (hs : Separated M g h)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h₁ : OpenAt M z g) (h₂ : OpenAt M v h)
    (h₃ : OpenAt M w g) (h₄ : OpenAt M w h) :
    joint p z v w (g.state z b p.L p.D F) (h.state v b p.L p.D F) =
      globalAt p M (union g h) := by
  have hu := hg.union hh hs
  have he := Graph.carries_state b p.D hf hg.safety M.spacing hg.internal
    hz h₁ hw h₃ (agree p.exchangeable p.continuous p.conformal hz hw)
  have hk := Graph.carries_state b p.D hf hh.safety M.spacing hh.internal
    hv h₂ hw h₄ (agree p.exchangeable p.continuous p.conformal hv hw)
  refine Eq.trans ?_ (independence p hf hu.safety M.spacing hu.internal
    hw (Projection.Registration.Patch.Cut.combine h₃ h₄) hu.small).symm
  rw [joint,Graph.value,Projection.Registration.Patch.Cut.factorize b p.L p.D
    hf hg hh hs hw h₃ h₄,Grade.Raw.L,he.2,hk.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
