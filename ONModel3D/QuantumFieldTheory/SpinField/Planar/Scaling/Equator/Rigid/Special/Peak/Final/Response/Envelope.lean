module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Model

/-! Normalized coefficient prices for positive perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point)
open Source.Expansion (Schedule)
open Source.Tail (Patch)

theorem Trial.envelope {F : Frame} {B : ℝ} {S : Schedule F.ν B} {f g : Point 2 → ℝ}
    (h : Patch F S.P f g S.M) (hm : S.M = F.mass f) :
    Trial.Envelope F S f g (S.P.C^2) where
  nonneg := sq_nonneg _
  mass := h.square_normalized hm
  true_series hL V := Patch.weighted_normalized hL h hm V
  adjusted hL _ hr V := Patch.adjusted_normalized hL h hr hm V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
