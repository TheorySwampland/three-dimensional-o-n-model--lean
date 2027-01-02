module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Survey
import Mathlib.Tactic.Ring

/-! Test the original and reflected child families together using each child's available bound twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong.Exterior (Cylinder)
open Equator.Rigid (normalizedLaw)
open Stress.Fixed
open Stress.Fixed.Gap.Compact (ProductControl productControl)
open Shield.Cascade
open Real (exp)
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ}
local notation "μ" => normalizedLaw Q
local notation "m₀" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

variable {ι : Type} [Fintype ι] {s : Radial.System Q Δ}
    {x y : ι → Point 2} {r r' R R' : ι → Spacing} {X Y : ι → Field 2 → ℝ} {u : ι → ℝ}

theorem Plan.paired (b : Plan s D n)
    (h : ∀ i, b.source.Read (x i) (r i) (R i) (X i) (u i))
    (h' : ∀ i, b.source.Read (y i) (r' i) (R' i) (Y i) (u i))
    (hd : Pairwise fun i j => 30*((R i).val + (R j).val) <
      Critical.Interaction.radius (x i - x j))
    (hd' : Pairwise fun i j => 30*((R' i).val + (R' j).val) <
      Critical.Interaction.radius (y i - y j))
    (hm : ∀ i j, 30*((R i).val + (R' j).val) < Critical.Interaction.radius (x i - y j)) :
    (∫ ω, (∏ i, X i) ω * (∏ i, Y i) ω ∂m₀) ≤ (b.K^Fintype.card ι * ∏ i, u i)^2 := by
  have hr (i : ι ⊕ ι) : b.source.Read (Sum.elim x y i) (Sum.elim r r' i)
      (Sum.elim R R' i) (Sum.elim X Y i) (Sum.elim u u i) := by
    cases i with
    | inl i => exact h i
    | inr i => exact h' i
  have hs : Pairwise fun i j : ι ⊕ ι => 30*((Sum.elim R R' i).val + (Sum.elim R R' j).val) <
      Critical.Interaction.radius (Sum.elim x y i - Sum.elim x y j) := by
    rintro (i|i) (j|j) hij
    · exact hd (fun he => hij (congrArg Sum.inl he))
    · exact hm i j
    · have hp : 30*((R' i).val + (R j).val) < QFTInfra.Foundation.radius (y i - x j) := by
        rw [add_comm,Network.Diagram.radius_distance_comm]
        exact hm j i
      exact hp
    · exact hd' (fun he => hij (congrArg Sum.inr he))
  have hh := b.source.separated b.product hr hs
  simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.card_sum,pow_add] at hh
  simp only [product_value]
  exact hh.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
