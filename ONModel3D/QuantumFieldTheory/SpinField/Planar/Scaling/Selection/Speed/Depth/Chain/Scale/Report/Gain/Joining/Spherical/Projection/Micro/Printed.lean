module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Forest

/-! For ordinary inputs the printed forest is a product over its legs. No choice of inverse table is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro


open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Network.Flow.Slot (Local)

variable {κ : Type} {F : Frame κ} {u s : ℝ} {a : Spacing}

open Finset
open Mobius.Table (zoom stretch zoom_zero zoom_zoom push_X)
open Real (rpow_pos_of_pos)
open Critical.Interaction (Kernel)

variable {K : Kernel 2} {Δ : ℝ} {k : Mobius.Table.Kit κ}

variable [Fintype κ]
open Acceleration.Graph (table)

theorem printed (h : Fit F) (w : Local F u)
    (hs : s ≤ 1) (a : Spacing) (ha : a.val ≤ s)
    (ht : ∃ l : ℤ, a.val = F.period^l) (hw : Plain w.val) :
    ((s/a.val)^Δ)^w.val.1 •
      table K Δ k F (small (zero_le_one.trans h.one) w hs a ha ht hw).val =
    stretch Δ s (table K Δ k F w.val) := by
  let v := small (zero_le_one.trans h.one) w hs a ha ht hw
  rw [Acceleration.Graph.plain h v.property.1 (plain s a w.val),
    Acceleration.Graph.plain h w.property.1 hw]
  exact fields (a.property.trans_le ha) a Δ w.val hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
