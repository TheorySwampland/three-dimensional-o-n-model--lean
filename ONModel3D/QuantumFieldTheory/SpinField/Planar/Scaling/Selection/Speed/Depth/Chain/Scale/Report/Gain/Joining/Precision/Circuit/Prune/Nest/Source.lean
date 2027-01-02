module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Islands
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Predict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Keep one and the same approximating field mesh and pay both separated groups and each enclosing shell on that mesh. -/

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

structure Source (Q : FieldLaw 2) where
  ν : ProbabilityMeasure (SpinConfiguration 2)
  state : IsFreeBoundaryState betaChi ν
  S : LatticeFamily
  raw : IsRawField S
  z : Spacing → Spacing
  mesh : ℕ → Spacing
  small : Vanishing mesh
  limit : Tendsto (fun k => law ν S z (mesh k)) atTop (𝓝 (normalizedLaw Q))

namespace Source

variable (d : Source Q)

def predicted (x : Point 2) (R : Spacing) (X : Field 2 → ℝ) (u : ℝ) : Prop :=
  ∀ᶠ j in atTop, prediction (Joint.island d.S d.z (d.mesh j) x X)
    (Joint.extent (d.mesh j) R) ≤ u

structure Read (x : Point 2) (r R : Spacing) (X : Field 2 → ℝ) (u : ℝ) : Prop where
  room : r.val < R.val
  inside : Cylinder {z | Critical.Interaction.radius (z-x) < r.val} X
  unit : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1
  estimate : d.predicted x R X u

theorem separated {K : ℝ} (hp : ProductControl d.ν K)
    {ι : Type} [Fintype ι] {x : ι → Point 2} {r R : ι → Spacing}
    {X : ι → Field 2 → ℝ} {u : ι → ℝ}
    (h : ∀ i, d.Read (x i) (r i) (R i) (X i) (u i))
    (hd : Pairwise fun i j => 30*((R i).val + (R j).val) <
      Critical.Interaction.radius (x i - x j)) :
    (∫ ω, ∏ i, X i ω ∂m₀) ≤ K^Fintype.card ι * ∏ i, u i :=
  Joint.islands hp d.raw d.small d.limit (fun i => (h i).room) (fun i => (h i).inside)
    (fun i => (h i).unit) hd (fun i => (h i).estimate)

def Transfer (K p B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : ι → Point 2} {r R : ι → Spacing}
    {X : ι → Field 2 → ℝ} {u : ι → ℝ}
    {c : Point 2} {v V : Spacing} {F : Field 2 → ℝ},
    (∀ i, d.Read (x i) (r i) (R i) (X i) (u i)) →
    v.val < V.val → Cylinder {w | Critical.Interaction.radius (w-c) < v.val} F →
    (∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) →
    (Pairwise fun i j => 30*((R i).val + (R j).val) <
      Critical.Interaction.radius (x i - x j)) →
    (∀ i, Critical.Interaction.radius (x i - c) + 8*(R i).val < V.val) →
    ∀ L : Spacing, ∀ t ≥ (1:ℝ), 2*V.val < L.val → t*V.val < L.val →
    ∀ δ : ℝ, 0 < δ*(K^Fintype.card ι * ∏ i, u i) →
    Real.sqrt (∫ ω, (F * ∏ i, X i) (Annulus.move (-c) ω) *
      (F * ∏ i, X i) (Annulus.move (-c) (Joint.reflect V.val ω)) ∂m₀)
      ≤ δ*(K^Fintype.card ι * ∏ i, u i) →
    d.predicted c L (F * ∏ i, X i)
      (B * (t^(-p) + 2*δ) * (K^Fintype.card ι * ∏ i, u i))

theorem match_cost (ht : Current.BoundedTwist) {p B : ℝ}
    (hp : 0 < p) (hB : 0 ≤ B) (hu : Shell.Transfers d.ν p B) :
    ∃ K > (0:ℝ), ProductControl d.ν K ∧ d.Transfer K p B := by
  obtain ⟨A,hA,ha⟩ := productControl d.state ht
  obtain ⟨C,hC,h⟩ := Joint.island_bound ht
  let K := max A C
  refine ⟨K,hA.trans_le (le_max_left _ _),?_,?_⟩
  · intro m x q X hq hx hb hs
    exact (ha hq hx hb hs).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le (le_max_left _ _) _)
        (Finset.prod_nonneg fun _ _ => prediction_nonneg ..))
  intro ι hι x r R X u c v V F hR hv hf hf' hsep hi L t ht' hL htL δ hδ hm
  exact h K (le_max_right ..) d.state hp hB hu d.raw d.small d.limit
    (fun i => (hR i).room) (fun i => (hR i).inside) (fun i => (hR i).unit)
    hv hf hf' hsep hi L t ht' hL htL u (fun i => (hR i).estimate) δ hδ hm

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
