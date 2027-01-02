module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Projection

/-! A cropped record acts on every smaller supported test by the same operator. It suffices that the original and restricted inputs agree on tests in the crop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ} {η θ : Wide} {B : ℝ}
    {X U Z : Finset Site} {D : Record F W η θ B Z}
    {sites : W → Finset Site} {w : W} (d : Crops D sites w)

theorem Crops.inside_scope (hU : U ⊆ Z) (hX : X ⊆ U) :
    Scope D (d.trim U hU) sites sites id X where
  measurable := measurable_id
  graph := (d.scope U hU).graph
  position := (d.scope U hU).position
  outside := (d.scope X (hX.trans hU)).outside
  run a ha hb i f hf := (d.scope U hU).run a ha hb i f
    (fun w hn => hf w fun hw => hn (hw.trans hX))

theorem Crops.restricted_activation (hU : U ⊆ Z) (hX : X ⊆ U)
    {x y : ℕ → N W} (hv : ∀ l, Equivalent sites U id measurable_id (x l) (y l))
    (hd : D.closed) (hs : Measurable sites) (n : ℕ) :
    D.activation x sites hs X n = (d.trim U hU).activation y sites hs X n := by
  have he : ∀ l, Equivalent sites X id measurable_id (x l) (y l) :=
    fun l f hf => hv l f (fun w hn => hf w fun hw => hn (hw.trans hX))
  rw [(d.inside_scope hU hX).project he hd (d.closed _ _) hs hs n,N.reindex_id]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
