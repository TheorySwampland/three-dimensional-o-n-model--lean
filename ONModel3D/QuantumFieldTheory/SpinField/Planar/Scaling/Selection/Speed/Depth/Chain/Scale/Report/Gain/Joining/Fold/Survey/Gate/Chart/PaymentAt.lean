module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Supported

/-! Turn the declared prices and screened restart tables into estimates for the raw and tilted laws at all admissible epochs. The physical sensor is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Sample Profile Layout Rows PricesAt)
open Shield.Layer (Issue Sensor)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open Frontier.Letter.Physical (indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (Rules)
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable

variable {m n ℓ N R i j k v h : ℕ} {L : Layout m} {z : Site}
    {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ χ c : ℝ} {b₀ : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {s : List (Stage (Word B m × U))} {τ : Balance.Track B ρ J b₀ G}
    {hν : IsFreeBoundaryState betaChi ν} {g : Menu ν m s.length δ χ c}

namespace Menu

open Scene (Certified maskAt)
open Shield.Raw (Weight Draw)
open Shield.Layer.Sensor (board)
variable {a : Sample B m} {x : Profile ν ρ κ δ a.depth}
    {D : Rules B m} {σ : Sensor L} {rows : Rows L B} {y₀ : Profile ν ρ κ δ k}
    {Z : Finset Site} {price : PricesAt B m Z}

set_option maxHeartbeats 1900000 in
theorem certify [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]
    (g : Menu ν m s.length δ χ c)
    (f : Source rows y₀ (k+1+i) v g.R (axis 1 z) σ)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (hk : g.bound i v Z.card ≤ k)
    (ha : Source.Fund (s := s) f hν τ price (maskAt L s.length)
      (Zoom.ledger f.scene g.step (maskAt L s.length) k g.d)
      g.d g.r₀ c g.error χ) :
    f.scene.Certified s b₀ g.step k g.d
      (rows.restart τ price k hν).weight (rows.restart τ price k hν).base := by
  let mask := maskAt L s.length
  let G₀ := Zoom.ledger f.scene g.step mask k g.d
  have hm : G₀.pivot = i+2 := by
    change k+1+i+1-k = _
    omega
  have hl : g.threshold i v Z.card ≤ G₀.last := by
    change _ ≤ k+1+i+1+1-g.d
    unfold Menu.bound at hk
    omega
  have hu := ha.estimates hc hs g.read (g.grant_at i v Z.card)
    hm rfl hl (ha.order.count hm.le)
  have h₁ : IsProbabilityMeasure (Weight.law (Λ := L.region) (W := L.State B U)
      (rows.restart τ price k hν).weight) := (rows.restart τ price k hν).weight_prob
  have h₂ : IsProbabilityMeasure (Weight.law (Λ := L.region) (W := L.State B U)
      (rows.restart τ price k hν).base) := (rows.restart τ price k hν).base_prob
  have he := Sensor.feeds rows τ f.reads
  refine ⟨?_,hc,ν,_,_,hν,he,
    ⟨Sensor.neutrality rows τ price hν σ ha.sites (by omega : k+2 ≤ k+1+i+1)⟩,ha.priced⟩
  exact f.scene.stable g.step g.jump hc hν he ha.priced hu

set_option maxHeartbeats 1800000 in
theorem Supported.certified (h : g.Supported (s := s) a x hν τ D i v z)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s) :
    h.source.scene.Certified s b₀ g.step a.depth g.d
      ((a.restart ρ.kernel D).volume τ a.prices hν).weight
      ((a.restart ρ.kernel D).volume τ a.prices hν).base := by
  have := generated_chart (Λ := (a.layout.grow (a.depth+1)).region)
    (W := (a.layout.grow (a.depth+1)).State B U)
  exact certify (s := s) (τ := τ) (price := a.prices.atLayer) (Z := a.layout.leaf)
    (i := i) (hν := hν) g h.source hc hs h.depth
    (Screened.fund (g := g) (s := s) h.tables h.cost h.source _ (fun z hz => (a.layout.priced a.depth z).mpr hz))

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
