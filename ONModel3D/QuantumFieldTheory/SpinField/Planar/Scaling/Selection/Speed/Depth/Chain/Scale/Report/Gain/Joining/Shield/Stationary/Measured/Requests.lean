module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Below
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Observation

/-! Use the decoupled observation on the continuation below the priced level, retaining the finite set of touched ancestors. -/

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


def Shallow (L : Experiment.Layout m) (μ : ProbabilityMeasure (Field 2))
    (P₀ : Reference.Sensor (Field 2) B) (H : Word B m → Law B)
    (K : Rules B m) (price : Experiment.PricesAt B m L.leaf)
    (s : ℕ) (κ χ B₀ r₀ y : ℝ) (d₀ extra : ℕ) :=
  ∀ {ℓ N l} {A : Finset L.Index},
    1 ≤ l → Cluster L ℓ N A l →
    ∀ ha : ∀ x ∈ A, ∃ z, x = Sum.inr z,
    (A : Set L.Index).Pairwise (fun i j => Disjoint (below L i) (below L j)) →
    Interior A s →
    Evaluation P₀ μ H A
      (fun g => markedValue μ (regroup P₀ m) H K price (g ∘ stops A ha))
      κ χ B₀ r₀ y d₀ ((names L ℓ l A).card + extra)

def Deep (L : Experiment.Layout m) (μ : ProbabilityMeasure (Field 2))
    (P₀ : Reference.Sensor (Field 2) B) (H : Word B m → Law B)
    (price : Experiment.PricesAt B m L.leaf)
    (j s : ℕ) (κ χ B₀ r₀ y : ℝ) (d₀ extra : ℕ) :=
  let M := L.grow (j+1)
  let hz : ∀ z ∈ L.leaf, (j+1,z) ∈ M.nodes := fun z h => (L.priced j z).mpr h
  ∀ {ℓ N l} {A : Finset M.Index},
    j+2 ≤ l → Cluster M ℓ N A l →
    (∀ x ∈ A, ∃ z, x = Sum.inr z) →
    (A : Set M.Index).Pairwise (fun i j => Disjoint (below M i) (below M j)) →
    A ⊆ earlier M j → (∀ z ∈ touching hz A, z.val ∈ box s) →
    Evaluation P₀ μ H A
      (TreeLaw.external P₀ μ H price hz (touching hz A) A)
      κ χ B₀ r₀ y d₀ ((names M ℓ l A).card + extra)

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
theorem below_test (t : Balance.Track B ρ J b G) (hl : L.Separate)
    (hk : k ≤ N) (hn : N ≤ k+2+i) (ht : j < k)
    (hj : 2*(D₀).width*a+d ≤ j)
    (hz : ∀ z ∈ L.leaf, (k+1,z) ∈ (L₂).nodes)
    (hκ : 0 < κ) (hu : κ ≤ 1) (hρ : ∀ w z, κ ≤ (ρ.kernel w).mass z)
    (hm : Margin d₀ (Shield.Zoom.cost n m R m₀ d + extra) B₀ (Initial.goal c ε) y r₀)
    (hc : exp r₀ ≤ 3/2)
    (he : Deep L μ P₁ ρ.kernel price j (core m i v R o) κ χ B₀ r₀ y d₀ extra)
    (hi : Cut.Request D₀ a c ε I δ)
    (hs : ∀ i ∈ I, (D₀).pivot ≤ (D₀).level i + d) :
    TreeLaw.Lower (L := L₁) P₁ μ ρ.kernel price (k := j)
      (fun z h => (L.priced j z).mpr h) ((F₀).removed (shadows hz))
      (chosen (L := region L₁ Λ) (bridge L Λ ht) (F₀).bottom) (δ/8) χ := by
  obtain ⟨l,hh,hp,hcnt⟩ := Shield.Zoom.coverage g C₀ mask
    (ho := O₀) (hr := hr) (E := E) (ha := ha) hk hi
  obtain ⟨hc₀,hcnt₀⟩ := Shield.Zoom.lower ht hk hh hp
  let h := bridge L Λ ht
  let hz₀ : ∀ z ∈ L.leaf, (j+1,z) ∈ (L₁).nodes := fun z h => (L.priced j z).mpr h
  have hstep : k-j-1+1+j = k := by omega
  have hd := Window.disjoint h ((F₀).disjoint_bottom g.separate)
  have hdel := Window.deleted (g := g.room d O₀ hr) (E := E) (ha := ha) h hstep hz₀ hz hi hk hj hs
  have hsmall := Window.early (g := g.room d O₀ hr) (E := E) (ha := ha) h hstep hk hs
  dsimp only at hdel
  rw [hdel]
  have ho := Window.only_nodes h (F₀).bottom
  refine low P₁ μ t (L.grow_separate hl _) ho hd hκ hu hρ hm hi
    (overhead (card_pos.mpr hi.nonempty) hcnt hcnt₀ extra) hc ?_
  refine he (by omega) hc₀ ho hd hsmall ?_
  intro z hz'
  rw [← hdel] at hz'
  exact removed g mask (E := E) (ha := ha) (hr := hr) (ho := O₀) hn hz hz'

end Stationary.Measured

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
