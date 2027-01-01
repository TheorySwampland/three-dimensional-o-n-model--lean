module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Above
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Checks

/-! Both geometric cases in the charged menu use the same free
field and the same small parameter. The outer word sensor is split
once for the upper case and at the chosen prefix for the lower. -/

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

def amount (g : Menu ν m n η χ c) := Shield.Zoom.cost n m g.R g.m₀ g.d


set_option maxHeartbeats 1800000 in
theorem checks
    (t : Balance.Track B ρ J b G)
    (h : T₀.Disk δ' D₁) (ht : |t'| < δ')
    {d : Outer (normalizedLaw Q) (groupedReader W Δ m) N R T₀.zone}
    (ha : ∀ ω, decoder.law (values Translation.Placement.tests ω) = W.law ω)
    (hd : ∀ z hz ho, (d z hz ho).decoder = bundle Δ m decoder)
    (hb : T₀.base = (install d).draw (normalizedLaw Q))
    (hκ : 0 < κ) (hu : κ ≤ 1) (hρ : ∀ w z, κ ≤ (ρ.kernel w).mass z)
    (hm : Margin d₀ (amount g + extra) B₀ (Initial.goal c g.error) y r₀)
    (hc : exp r₀ ≤ 3/2)
    (hj : 2*g.width*a+g.d ≤ j)
    (h₁ : Shallow (charts T₀ R N) (normalizedLaw Q) (finer Δ m 1 d decoder)
      ρ.kernel K (chartPrice h ht R N) (core m i v g.R (Shield.Lattice.axis 1 z)) κ χ B₀ r₀ y d₀ extra)
    (h₂ : Deep (charts T₀ R N) (normalizedLaw Q) (finer Δ m (j+2) d decoder)
      ρ.kernel (chartPrice h ht R N) j (core m i v g.R (Shield.Lattice.axis 1 z)) κ χ B₀ r₀ y d₀ extra) :
    g.checks (s := s) ρ.kernel K h ht R N (finer Δ m (j+2) d decoder) Q k j a v i z Λ := by
  intro ℓ σ a₁ mask hz hi
  rw [hb,sensor_eq ha hd]
  have hl : (charts T₀ R N).Separate := Experiment.Layout.forest_separate
  intro I δ hr ha' F A₁
  constructor
  · intro _
    exact above_test (E := g.trailEpoch a₁ k mask) (hr := g.ample) (ha := ha')
      a₁ g.step mask t hl (by omega) (by omega) hi hκ hu hρ hm hc h₁ hr
  intro hs
  exact below_test (E := g.trailEpoch a₁ k mask) (hr := g.ample) (ha := ha')
    a₁ g.step mask t hl (by omega) (by omega) hi hj hz hκ hu hρ hm hc h₂ hr hs

end Stationary

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
