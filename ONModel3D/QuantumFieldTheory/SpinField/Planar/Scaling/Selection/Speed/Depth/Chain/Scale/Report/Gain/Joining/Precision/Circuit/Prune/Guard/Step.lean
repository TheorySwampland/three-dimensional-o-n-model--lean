module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Spacing

/-! At a later mark, the stopped term pays for the prediction and its overflow is retained as a gap of the same forest. -/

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
local notation "W" => Precision.Circuit.Prune.Nest.Ring.shell s (gapRing x r)

theorem Markov.guard_step (hμ : Markov μ)
    (hsub : U ⊆ Metric.ball (Volume.center x) (r.val/2))
    (hr : r.val ≤ L) (hd : Disjoint W U) (hw : W ∪ U ⊆ O)
    (hR : R (gapSpot ht x r)) (hη : 0 < η) (ha : 0 < a)
    (hY : (P).test U Y) (hX : (P).test O X) (hA : Precision.Forest.Bound P ν O A b)
    (hM : 0 ≤ M) (hm : value μ.toMeasure Y ≤ M)
    (hstep : X ≤ᵐ[μ.toMeasure] A + μ.toMeasure[Y | info (band x L)]) :
    Precision.Forest.Step P ν O U X Y (b + M/(η/2)) a := by
  have hz : Precision.Forest.Residue P W (gapOverflow μ x r M η a Y) :=
    .single (.inr (overflow_guard hR hη ha hY.2.1 hm))
  refine Precision.Forest.step_of_cut hX hz hd hw hA
    (div_nonneg hM (half_pos hη).le) ha.le ?_
  intro S H hS hH
  have hr₀ : 0 < r.val := r.property
  have h₁ := hμ.guard_compare (hr₀.trans_le hr)
    (hsub.trans (Metric.ball_subset_ball (div_le_div_of_nonneg_right hr zero_le_two)))
    hS hY hX.1 hA.test.1 hH hstep d
  have h₂ := hμ.guard_split hsub hr hS hη ha hY hH hM d
  rw [add_assoc]
  exact h₁.trans (add_le_add le_rfl h₂)


variable {L₀ β : ℝ}

theorem Markov.gap_step (hμ : Markov μ) (h : 0 < L₀) (hB : s^32 ≤ β)
    (hR : R (gapSpot ht x (gapSpacing ht h))) (hη : 0 < η) (ha : 0 < a)
    (hY : (P).test (Metric.ball (Volume.center x) (2*L₀)) Y)
    (hX : (P).test (Metric.ball (Volume.center x) (2*(L₀*β))) X)
    (hA : Precision.Forest.Bound P ν (Metric.ball (Volume.center x) (2*(L₀*β))) A b)
    (hM : 0 ≤ M) (hm : value μ.toMeasure Y ≤ M)
    (hstep : X ≤ᵐ[μ.toMeasure] A + μ.toMeasure[Y | info (band x (L₀*β))]) :
    Precision.Forest.Step P ν (Metric.ball (Volume.center x) (2*(L₀*β)))
      (Metric.ball (Volume.center x) (2*L₀)) X Y (b + M/(η/2)) a := by
  obtain ⟨hi,hr,hd,hw⟩ := gap_room ht h hB x
  exact hμ.guard_step hi hr hd hw hR hη ha hY hX hA hM hm hstep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
