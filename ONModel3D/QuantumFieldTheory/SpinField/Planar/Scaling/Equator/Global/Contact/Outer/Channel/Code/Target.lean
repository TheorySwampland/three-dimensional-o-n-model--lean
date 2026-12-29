module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Chain

/-! Decode to the target quantum pair and forget the two measured rings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix

variable {X Y U V A B : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
  [DecidableEq A] [DecidableEq B]

theorem discard_decoder (da : Channel A (X × U)) (db : Channel B (Y × V))
    {ρ : Matrix ((X × U) × (Y × V)) ((X × U) × (Y × V)) ℝ}
    {τ : Matrix (A × B) (A × B) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Close δ (((readRecord X U).tensor (readRecord Y V)).map ρ) ((da.tensor db).map τ)) :
    Close δ (((discardRecord X U).tensor (discardRecord Y V)).map ρ)
      ((((discardRecord X U).comp da).tensor ((discardRecord Y V).comp db)).map τ) := by
  have hc := h.map hδ ((discardRecord X U).tensor (discardRecord Y V))
  rw [discard_read_pair] at hc
  rwa [map_tensor_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
