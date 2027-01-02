module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Spacing
import Mathlib.Tactic.Linarith

/-! Record each mark at its actual reading radius. The first opens the child word. A later mark needs a first moment only for its immediate predecessor. -/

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

def GuardChain (R : Spot → Prop) (μ : FieldLaw 2) (V : Reader (D × Tag.Bits))
    (δ t cost : ℝ) (ht : 100 ≤ T) (ε a d A B L C K ρ γ : ℝ) (x : Data s)
    (X : Branch s → Field 2 → ℝ) (i : Chain s) : Prop :=
  let P := guardedLayout R μ V δ t cost ht ε a
  let b := budget A B L C ρ γ x (.inr i)
  let z := (x.2 i).1
  let q := guardRadius B L x i
  ∃ (Y Z : ℕ → Field 2 → ℝ) (p M : ℕ → ℝ),
    Y 0 = reading A B x X (some (.inr i)) ∧ Y (s.2.2 i + 1) = X (.inr i) ∧
    (∀ n ≤ s.2.2 i,
      P.test (Metric.ball (Volume.center z) (2*q n)) (Y (n+1)) ∧
      Precision.Forest.Bound P (discount μ.toMeasure d) (Metric.ball (Volume.center z) (2*q n)) (Z n) (p n) ∧
      p n ≤ K/2 * ρ^n * b ∧
      Y (n+1) ≤ᵐ[μ.toMeasure] Z n + μ.toMeasure[Y n | info (band z (q n))]) ∧
    ∀ n < s.2.2 i,
      (∀ h : 0 < q n, R (gapSpot ht z (gapSpacing ht h))) ∧
      value μ.toMeasure (Y (n+1)) ≤ M n ∧ M n ≤ ε/2 * (K/2 * ρ^(n+1) * b)

theorem guard_cost {p M b : ℝ} {n : ℕ} (hε : 0 < ε)
    (hp : p ≤ K/2 * ρ^n * b) (hm : M ≤ ε/2 * (K/2 * ρ^n * b)) :
    p + M/(ε/2) ≤ K * ρ^n * b := by
  have hs := (div_le_iff₀ (half_pos hε)).mpr (hm.trans_eq (mul_comm _ _))
  linarith only [hp,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
