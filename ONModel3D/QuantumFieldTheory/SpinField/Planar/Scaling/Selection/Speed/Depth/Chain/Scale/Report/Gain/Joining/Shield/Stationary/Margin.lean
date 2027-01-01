module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Menu
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! For a fixed physical menu choose one amplification and one open
interval of permissible history costs. Neither depends on the
annulus radius, the chart, or the prefix length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace Stationary

variable {η : Pattern 2 L.region}

open Critical Shield.Zoom
open Experiment.Reading (regroup)
open TreeLaw (Rules topRule markedValue stops)
open Physical.Window (region bridge chosen touching)
open Physical.Ancestor (names)
open Initial (Margin goal)
open Shield.Lattice (Space Scene Choice Query ranks Menu)
open Shield.Layer (Issue)

variable {n j a ℓ N R v m₀ extra d₀ i : ℕ} {o : Space}
    {η c ε κ B₀ r₀ y : ℝ}
    {P₀ P₁ : Reference.Sensor (Field 2) B} {μ : ProbabilityMeasure (Field 2)}
    {K : Rules B m} {price : Experiment.PricesAt B m L.leaf}

open TreeLaw (charts chartPrice)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Translation.Placement (Outer Decoder Index finer install bundle tests)
open Experiment.Reading (groupedReader)
open Recovery.Smooth.Exterior.Ball (values)
open Filter
open scoped Topology

variable {s : List (History.Stage (Word B m × U))}
    {Q : FieldLaw 2} {W : Reader B} {Δ δ' D₁ t' : ℝ}
    {T₀ : Tilt (Word B m)} {decoder : Decoder Index B} {Λ : Finset Site} {z : Site}
    (g : Menu ν m s.length η χ c)



omit [Fintype B] [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
  [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem allowance (d₀ extra : ℕ) (hb : 0 ≤ B₀) :
    ∃ y : ℝ, 1 ≤ y ∧ ∃ r > (0:ℝ), ∀ r₀ ∈ Set.Ico (0:ℝ) r,
      Margin d₀ (amount g + extra) B₀ (Initial.goal c g.error) y r₀ ∧
      exp r₀ ≤ 3/2 := by
  have hp : 0 < amount g := Shield.Zoom.cost_pos ..
  have he : 0 < g.error := Real.exp_pos _
  obtain ⟨y,hy,hm⟩ := Initial.margin d₀ (F := amount g + extra) (by positivity)
    hb (Initial.goal_pos g.cost he)
  have hx : ∀ᶠ x in 𝓝 (0:ℝ), exp x ≤ 3/2 :=
    Real.continuous_exp.continuousAt.eventually_le_const (by norm_num)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hm.and hx)
  refine ⟨y,hy,r,hr,fun x hv => ?_⟩
  have hs := hh (show dist x 0 < r from (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hv.1]; exact hv.2))
  exact ⟨hs.1 hv.1,hs.2⟩

end Stationary

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
