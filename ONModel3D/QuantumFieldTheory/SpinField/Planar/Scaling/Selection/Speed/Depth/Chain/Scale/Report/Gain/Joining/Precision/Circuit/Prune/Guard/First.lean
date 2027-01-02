module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Layout

/-! At the first mark the remaining inner test passes directly to the children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Chain.Scale.Report.Gain.Joining
open Network
open Precision.Forest (value)
open Shield.Raw.Gate (discount discount_value)
open Reference Recovery.Letter
open Real (exp)
open scoped Classical

variable {μ : FieldLaw 2} {U S T : Set Volume.Space} {X Y H : Field 2 → ℝ}
    {x : Point 2} {r : Spacing} {L M : ℝ}

variable {B : Type} [Fintype B] {V : Reader (B × Tag.Bits)}
    {δ t K s η a b d : ℝ} {ht : 100 ≤ s} {R : Spot → Prop} {A : Field 2 → ℝ}

local notation "P" => guardedLayout R μ V δ t K ht η a
local notation "ν" => discount μ.toMeasure d
local notation "O" => Metric.ball (Volume.center x) (2*L)

theorem Markov.guard_first (hμ : Markov μ) (hL : 0 < L)
    (hsub : U ⊆ Metric.ball (Volume.center x) (L/2))
    (hY : (P).test U Y) (hX : (P).test O X) (hA : Precision.Forest.Bound P ν O A b)
    (hstep : X ≤ᵐ[μ.toMeasure] A + μ.toMeasure[Y | info (band x L)]) :
    Precision.Forest.Step P ν O U X Y b 1 := by
  have hle := (half_le_self hL.le).trans (le_mul_of_one_le_left hL.le one_le_two)
  refine Precision.Forest.first_step hX (hsub.trans (Metric.ball_subset_ball hle)) hA ?_
  intro S H hd hH
  exact hμ.guard_compare hL hsub hd hY hX.1 hA.test.1 hH hstep d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
