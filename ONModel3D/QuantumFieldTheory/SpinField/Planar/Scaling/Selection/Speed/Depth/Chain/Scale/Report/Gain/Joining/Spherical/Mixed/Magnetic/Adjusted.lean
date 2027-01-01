module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Registered

/-! A valid label with the larger guard can be processed on the
larger frame without repricing it or changing its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model

open Network Network.Flow
open Mixed (Graph)

variable {κ I : Type} {F : Frame κ} {M : Model F} {A s K : ℝ}
    {q : I → Atlas.Space} {S : Finset I} {g : Graph}
    (h : 16*(A*F.period) ≤ M.guard)

def adjusted : Model {F with protect := A} where
  guard := M.guard
  radius := M.radius
  cost := M.cost
  mark := M.mark
  loss := M.loss
  spacing := h
  guard_pos := M.guard_pos
  radius_pos := M.radius_pos
  cost_pos := M.cost_pos
  mark_pos := M.mark_pos
  loss_pos := M.loss_pos

theorem adjusted_price (g : Graph) (s : ℝ) : (adjusted h).price s g = M.price s g := rfl

theorem adjusted_valid (hg : M.Valid q s S g) : (adjusted h).Valid q s S g := hg

include h in
theorem adjusted_domain (hg : M.Valid q s S g) (hs : 0 < s) (hm : M.radius*s ≤ 1)
    (hk : 0 < K) :
    Mixed.Pocket.Domain g {F with protect := A} M.guard (16*K)
      (Mixed.Pocket.stretchBy M K*s) :=
  Mixed.Pocket.registered (adjusted_valid h hg) hs hm hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
end
