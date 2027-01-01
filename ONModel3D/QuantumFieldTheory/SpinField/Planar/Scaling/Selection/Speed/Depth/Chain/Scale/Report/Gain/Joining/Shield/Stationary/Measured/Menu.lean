module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Requests

/-! The full set of comparisons combines the shallow and deep requests with the original geometric budget. -/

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
open Shield.Lattice (Space Scene Choice Query ranks)
open Shield.Layer (Issue)

variable {n j a ℓ N R v m₀ extra d₀ i : ℕ} {o : Space}
    {η c ε κ B₀ r₀ y : ℝ}
    {P₀ P₁ : Reference.Sensor (Field 2) B} {μ : ProbabilityMeasure (Field 2)}
    {K : Rules B m} {price : Experiment.PricesAt B m L.leaf}

variable {Λ : Finset Site} {r₁ d : ℕ} {σ : Layer.Sensor ((region L Λ).grow (k+1))}
    (g : Scene ((region L Λ).grow (k+1)) ℓ N v R o σ)
    {α β γ : ℝ} (C₀ : Choice R (ranks n R) m₀ α β γ)
    (mask : Issue ((region L Λ).grow (k+1)) n → Prop)
    {I : Finset (Query ((region L Λ).grow (k+1)) n ℓ N v R o)}
    {hr : r₁ ≤ R}
    {E : Epoch _ (g.dossier d mask) (ledger g C₀ mask k d) N k d}
    {ha : (I : Set (Query ((region L Λ).grow (k+1)) n ℓ N v R o)).Pairwise
      (ledger g C₀ mask k d).apart}

local notation "D₀" => ledger g C₀ mask k d
local notation "O₀" => ledger_order g C₀ mask k d
local notation "F₀" => Frames.slice (frames (Scene.room g d O₀ hr) E) I ha
local notation "L₁" => Experiment.Layout.grow L (j+1)
local notation "L₂" => Experiment.Layout.grow (region L Λ) (k+1)


set_option maxHeartbeats 1250000 in
theorem above_test (t : Balance.Track B ρ J b G) (hl : L.Separate)
    (hk : k+1 ≤ N) (hn : N ≤ k+2+i) (ht : j < k)
    (hκ : 0 < κ) (hu : κ ≤ 1) (hρ : ∀ w z, κ ≤ (ρ.kernel w).mass z)
    (hm : Margin d₀ (Shield.Zoom.cost n m R m₀ d + extra) B₀ (Initial.goal c ε) y r₀)
    (hc : exp r₀ ≤ 3/2)
    (he : Shallow L μ P₀ ρ.kernel K price (core m i v R o) κ χ B₀ r₀ y d₀ extra)
    (hi : Cut.Request D₀ a c ε I δ) :
    TreeLaw.Upper (L := L) ρ.kernel (entries ((regroup P₀ m).draw μ) L.leaf)
      (fun z => topRule ρ.kernel K z.val) price (Subset.refl _)
      (chosen (L.embedding j) (chosen (L := region L₁ Λ) (bridge L Λ ht) (F₀).bottom))
      (δ/8) χ := by
  obtain ⟨l,hh,hp,hcnt⟩ := Shield.Zoom.coverage g C₀ mask
    (ho := O₀) (hr := hr) (E := E) (ha := ha) (Nat.le_of_succ_le hk) hi
  obtain ⟨hc₀,hcnt₀⟩ := Shield.Zoom.upper hk hh hp
  let h := (region L Λ).embedding k
  have hd := Window.disjoint (L := L) (Λ := Λ) h ((F₀).disjoint_bottom g.separate)
  have ho := Window.only_nodes h (F₀).bottom
  have hh' := inside (L := L) (Λ := Λ) g mask (ho := O₀) (E := E) (ha := ha) (hr := hr) hn
  rw [Window.natural L Λ ht]
  refine high P₀ μ t hl ho hd hκ hu hρ hm hi
    (overhead (card_pos.mpr hi.nonempty) hcnt hcnt₀ extra) hc ?_
  exact he (by omega) hc₀ ho hd hh'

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

end Stationary.Measured

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
