module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Inner.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Column

/-! Lower the price of the same repaired columns. The support product and the unweighted measurement are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Support (toSlot toSingle toSingle_slot)
open Precision.Chart.Child (drop_local)
open Translation.Reversal.Origin (lower_product)

variable {κ A : Type} {F : Frame κ} {U r : ℝ} {θ χ : Wide}
    {V : Finset Site} (b₀ : Zoom.Columns A F U r χ) (b₁ : Zoom.Columns A F U r θ)
    (hw : θ.val ≤ χ.val)

theorem lower (hl : ∀ w, b₁.column w = Start.drop F (r/2) r {0} hw (b₀.column w))
    (x : ↥V → A) :
    Start.drop F U r V hw (b₀.placed V x) = b₁.placed V x := by
  let e := V.equivFin.symm
  let z := fun i => toSlot r (b₀.column (x (e i)))
  have hp := lower_product (Start.layout F b₀.pos b₀.lower e) b₀.protect b₀.small hw z
  simp only [Function.comp_def,z,toSingle_slot,← drop_local,← hl] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
