module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Signal

/-! The local signal at zero equals the physical law without observing or dividing by the full-domain vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset Network Network.Flow MeasureTheory Filter
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Real (exp)
open Activation.Record (series charge ceiling vacuum Reading)
open Activation (Record)
open Pairing (exponent)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {δ c y t α : ℝ} {g : (I → Z) → ℝ}
    {D : Record F W η θ B X} {T : Reading W} {w : W} {n : ℕ}

open Scaling.Selection.Letter.Period.Magnetic.Placement (price_empty)
open Scaling.Selection.Letter.Period.Magnetic (N)

theorem observed_zero (h : D.Decoupled T c μ Q g)
    (hw : D.used w = 0) (he : D.graph w = empty) :
    series T θ (vacuum θ w) 0 = ∫ ω, (Law.array (Q ω)).mean g ∂μ := by
  have ht := h.initial w hw he
  rw [h.scaled.scale η θ le_rfl D.room.le le_rfl,he,price_empty] at ht
  rw [Activation.Record.zero_value,vacuum,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
