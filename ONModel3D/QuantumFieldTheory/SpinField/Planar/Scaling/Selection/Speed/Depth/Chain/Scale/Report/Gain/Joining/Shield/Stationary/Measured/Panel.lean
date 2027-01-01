module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Menu

/-! Pass both measured continuations to every finite panel, including the initial one-screen window. -/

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

namespace Stationary.Measured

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


variable {T : ℕ → Tilt (Word B m)} {S : ℕ → ℕ}
    {outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {h₀ : ∀ n, (T n).Disk δ' D₁} {ht : |t'| < δ'}
    {depth : ℕ × ℕ → ℕ} {pixels : ℕ × ℕ → Experiment.Pixels B}
    {K₀ : ℕ → Rules B m}


def LowerSeries (μ : FieldLaw 2) (ρ : Tier.Route B (Word B m))
    (outer₀ : ∀ n, Outer μ (groupedReader W Δ m) n (S n) (T n).zone)
    (decoder : Decoder Index B) (h₀ : ∀ n, (T n).Disk δ' D₁) (ht : |t'| < δ')
    (κ χ B₀ r₀ y : ℝ) (d₀ extra : ℕ) :=
  ∀ s : ℕ, ∀ᶠ n in atTop, ∀ j : ℕ,
    Deep (charts (T n) (S n) n) μ (finer Δ m (j+2) (outer₀ n) decoder)
      ρ.kernel (chartPrice (h₀ n) ht (S n) n) j s κ χ B₀ r₀ y d₀ extra

def UpperSeries (μ : FieldLaw 2) (ρ : Tier.Route B (Word B m)) (K₀ : ℕ → Rules B m)
    (outer₀ : ∀ n, Outer μ (groupedReader W Δ m) n (S n) (T n).zone)
    (decoder : Decoder Index B) (h₀ : ∀ n, (T n).Disk δ' D₁) (ht : |t'| < δ')
    (κ χ B₀ r₀ y : ℝ) (d₀ extra : ℕ) :=
  ∀ s : ℕ, ∀ᶠ n in atTop,
    Shallow (charts (T n) (S n) n) μ (finer Δ m 1 (outer₀ n) decoder)
      ρ.kernel (K₀ n) (chartPrice (h₀ n) ht (S n) n) s κ χ B₀ r₀ y d₀ extra

set_option maxHeartbeats 1200000 in
theorem panel (t : Balance.Track B ρ J b G)
    (ha : ∀ ω, decoder.law (values Translation.Placement.tests ω) = W.law ω)
    (hd : ∀ n z hz ho, (outer₀ n z hz ho).decoder = bundle Δ m decoder)
    (hb : ∀ n, (T n).base = (install (outer₀ n)).draw (normalizedLaw Q))
    (hκ : 0 < κ) (hu : κ ≤ 1) (hρ : ∀ w z, κ ≤ (ρ.kernel w).mass z)
    (hm : Margin d₀ (amount g + extra) B₀ (Initial.goal c g.error) y r₀)
    (hc : exp r₀ ≤ 3/2)
    (h₁ : UpperSeries (normalizedLaw Q) ρ K₀ outer₀ decoder h₀ ht κ χ B₀ r₀ y d₀ extra)
    (h₂ : LowerSeries (normalizedLaw Q) ρ outer₀ decoder h₀ ht κ χ B₀ r₀ y d₀ extra) :
    g.Tested (s := s) ρ K₀ outer₀ decoder h₀ ht depth pixels := by
  intro i z v _
  let u := core m i v g.R (Shield.Lattice.axis 1 z)
  filter_upwards [h₁ u,h₂ u] with n h₁ h₂
  intro a _ _ j
  exact .of_forall fun _ =>
    checks g t (h₀ n) ht ha (hd n) (hb n) hκ hu hρ hm hc le_rfl h₁ (h₂ j)

end Stationary.Measured

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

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

namespace Stationary.Measured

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


variable {T : ℕ → Tilt (Word B m)} {S : ℕ → ℕ}
    {outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {h₀ : ∀ n, (T n).Disk δ' D₁} {ht : |t'| < δ'}
    {depth : ℕ × ℕ → ℕ} {pixels : ℕ × ℕ → Experiment.Pixels B}
    {K₀ : ℕ → Rules B m}


set_option maxHeartbeats 1300000 in
theorem single (t : Balance.Track B ρ J b G)
    (hκ : 0 < κ) (hu : κ ≤ 1) (hρ : ∀ w z, κ ≤ (ρ.kernel w).mass z)
    (hm : Margin d₀ (amount g + extra) B₀ (Initial.goal c g.error) y r₀)
    (hc : exp r₀ ≤ 3/2)
    (he : LowerSeries (normalizedLaw Q) ρ outer₀ decoder h₀ ht κ χ B₀ r₀ y d₀ extra) :
    Seed.Single.Tested (s := s) g ρ outer₀ decoder h₀ ht depth pixels := by
  intro z v _
  filter_upwards [he (core m 0 v g.R (Shield.Lattice.axis 1 z))] with n h
  intro a _ j
  refine .of_forall fun l => ?_
  intro ℓ σ a₁ mask hz hi I δ hr ha
  have hl : (charts (T n) (S n) n).Separate := Experiment.Layout.forest_separate
  refine below_test (E := Seed.Single.epoch g a₁ mask) (hr := g.ample) (ha := ha)
    a₁ g.step mask t hl (by omega) (by omega) hi le_rfl hz hκ hu hρ hm hc (h j) hr ?_
  intro i _
  change depth (n,l)+1-depth (n,l) ≤ (Shield.Lattice.folder g.step a₁.positive a₁.raised mask).level i + g.d
  have := a₁.positive_level g.step mask i
  omega

end Stationary.Measured

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
