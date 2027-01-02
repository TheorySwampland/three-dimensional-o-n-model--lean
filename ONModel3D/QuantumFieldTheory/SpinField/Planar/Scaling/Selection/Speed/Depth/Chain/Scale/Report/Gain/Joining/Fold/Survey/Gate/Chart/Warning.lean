module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Panel

/-! Package each local warning as an alarm on the same raw state and estimate its expectation without charging for other windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics MeasureTheory NonGaussian
open Experiment (Layout)
open Shield.Layer (Issue Sensor Bias Target)
open Shield.Layer.Sensor (board)
open Shield.Layer.Spot (probes Priced)
open Shield.Raw (Weight Draw hits)
open History (Stage Disclosure)
open Recovery.Letter (Word)
open Frontier (Ordered Batch moment)
open Real (exp)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m} {o : Space} {z : Site}
    {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {σ : Sensor L} {b : U → B}
    {s : List (Stage (Word B m × U))} {mask : Issue L s.length → Prop}
    {d k m₀ : ℕ} {α δ β : ℝ}
    {μ ν : Weight L.region (L.State B U)} {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)} {fee : Bias (board σ b)}
    {h e : ℕ}

namespace Scene

open Raw.Gate (Bundle)
open Frontier (reading total)
open Joining.Projection (costAt)

variable {g : Scene L ℓ N v R o σ} {c : Choice R (ranks s.length R) m₀ α δ β}
    {t₀ : ℕ}

def alerts (g : Scene L ℓ N v R o σ) (s : List (Stage (Word B m × U))) (b : U → B)
    (c : Choice R (ranks s.length R) m₀ α δ β) (p : g.Plan c k d e t₀)
    (μ ν : Weight L.region (L.State B U)) : Bundle (Draw L.region (L.State B U)) where
  T := Query L s.length ℓ N v R o
  hit := hits (probeAt g s b c (maskAt L s.length) k d μ ν) (theta R)
  lists := g.choices c p
  q := gain R δ
  gain := c.rates.2.1.le
  bounded i := by
    have := Menu.generated_chart (Λ := L.region) (W := L.State B U)
    exact (probeAt g s b c (maskAt L s.length) k d μ ν i).bounded_hit _

variable {p : g.Plan c k d e t₀}

omit [Nonempty B] [Nonempty U] in
theorem alerts_total (g : Scene L ℓ N v R o σ) (s : List (Stage (Word B m × U))) (b : U → B)
    (c : Choice R (ranks s.length R) m₀ α δ β) (p : g.Plan c k d e t₀)
    (μ ν : Weight L.region (L.State B U)) :
    total (g.alerts s b c p μ ν).lists (g.alerts s b c p μ ν).q ≤
      costAt (decay R (ranks s.length R) m₀) (coefficient α) v :=
  g.total_choices c p

omit [Nonempty B] [Nonempty U] in
theorem Stable.one [IsProbabilityMeasure μ.law]
    (h : g.Stable s b c (maskAt L s.length) k d μ ν)
    (p : g.Plan c k d e t₀) (hv : 512*span R (ranks s.length R) m₀ ≤ v) :
    (∫ x, (g.alerts s b c p μ ν).score x ∂μ.law) ≤
      costAt (decay R (ranks s.length R) m₀) (coefficient α) v := by
  let B₀ := g.alerts s b c p μ ν
  exact (Frontier.alarm_mean B₀.bounded B₀.lists).trans
    ((sum_le_sum (fun _ hI => h (g.choice_batch c p hv hI))).trans
      (g.alerts_total s b c p μ ν))

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
