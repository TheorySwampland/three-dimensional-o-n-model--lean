module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Band.Predict
import Mathlib.Tactic.Linarith

/-! An exterior test only sees the prediction on the intervening annulus. Passing to that prediction keeps the exact forest bound under the original common discount. -/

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

open Precision.Forest (Bound Allow)
local notation "P₀" => guardedLayout R μ V δ t K ht η a
local notation "ν₀" => discount μ.toMeasure d

theorem Markov.project_bound (hμ : Markov μ) (hL : 0 < L)
    (hA : Precision.Forest.Bound P₀ ν₀ (Metric.ball (Volume.center x) (L/2)) A b) :
    Precision.Forest.Bound P₀ ν₀ (Metric.ball (Volume.center x) (2*L))
      (μ.toMeasure[A | info (band x L)]) b := by
  have ha : GuardTest μ (Metric.ball (Volume.center x) (L/2)) A := hA.test
  have hle : L ≤ 2*L := by linarith only [hL]
  have hsub : Metric.ball (Volume.center x) (L/2) ⊆ Metric.ball (Volume.center x) (2*L) :=
    Metric.ball_subset_ball ((half_le_self hL.le).trans hle)
  refine ⟨hA.nonneg,⟨ha.1.conditional (info_le _),condExp_nonneg ha.2.1,?_⟩,?_⟩
  · refine stronglyMeasurable_condExp.measurable.mono (info_mono ?_) le_rfl
    intro z hz
    change Volume.center z ∈ Metric.ball (Volume.center x) (2*L)
    rw [Metric.mem_ball,Volume.dist_center]
    exact hz.2.trans_le hle
  intro S H u hd hh hu hu'
  have hH : GuardTest μ S H := hh
  have hm := sup_le (info_le (band x L)) (info_le (beyond x L))
  have hh' : Measurable[info (band x L) ⊔ info (beyond x L)] H := (hH.outside hd hle).mono le_sup_right le_rfl
  have hp := Precision.Portion.barrier_of_conditional (hμ x L hL)
    (ha.inside Set.Subset.rfl) ha.1.mem
  rw [discount_value,← pairs_barrier (n := info (band x L)) hm hp hh' ha.1.mem hH.1.mem,← discount_value]
  exact hA.apply (hd.mono_left hsub) hh hu (Allow.restrict hu' hsub)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
