module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Printed

/-! A displacement tending to zero can be rescaled simultaneously with the family. -/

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

theorem moved (h : Fit F) (w : Local F u)
    (hs : s ≤ 1) (a : Spacing) (ha : a.val ≤ s)
    (ht : ∃ l : ℤ, a.val = F.period^l) (hw : Plain w.val) (z : Point 2) :
    ((s/a.val)^Δ)^w.val.1 • zoom Δ (s • z) 1
      (table K Δ k F (small (zero_le_one.trans h.one) w hs a ha ht hw).val) =
    stretch Δ s (zoom Δ z 1 (table K Δ k F w.val)) := by
  have h₀ := a.property.trans_le ha
  rw [← map_smul,printed h w hs a ha ht hw,← zoom_zero,
    zoom_zoom Δ _ _ one_pos h₀,zoom_zoom Δ _ _ h₀ one_pos,
    one_smul,add_zero,zero_add,one_mul,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
