module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Run

/-! Assemble the whole forest at any rate that pays for twice the retained gap factor. Every branch uses the same underlying field and discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining
open Network
open Network.Diagram (Shape Chain Branch Data first last size positive)
open Precision.Forest (room region reading cap budget Control)
open MeasureTheory Reference Recovery.Letter
open Letter.Packet.Field.Annulus (band)
open Recovery.Strong.Magnetic (info)
open Precision.Forest (Bound Run value)
open Shield.Raw.Gate (discount)
open scoped Classical

variable {s : Shape} {A B L C K ρ γ : ℝ} {x : Data s} {i : Chain s}
    {D : Type} [Fintype D] {V : Reader (D × Tag.Bits)}
    {R : Spot → Prop} {μ : FieldLaw 2} {δ t cost T ε a d : ℝ} {ht : 100 ≤ T}
    {X : Branch s → Field 2 → ℝ}

local notation "P₀" => guardedLayout R μ V δ t cost ht ε a
local notation "ν₀" => discount μ.toMeasure d

theorem guarded_tree (hμ : Markov μ) (hvalid : Diagram.Valid A B x)
    (hc : Precision.Forest.Control A B L C K ρ γ)
    (hε : 0 < ε) (hB : T^32 ≤ B) (ha : 0 < a) (hρ : 2*a ≤ ρ)
    (hleg : ∀ i : Diagram.Leg s, Precision.Forest.Bound P₀ ν₀ (room B L x (.inl i)) (X (.inl i)) C)
    (hchain : ∀ i : Chain s, GuardChain R μ V δ t cost ht ε a d A B L C K ρ γ x X i) :
    Precision.Forest.Tree P₀ ν₀ A B L C K ρ γ x X :=
  ⟨hvalid,hleg,fun i h => (hchain i).run hμ hc hε hB ha hρ h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
