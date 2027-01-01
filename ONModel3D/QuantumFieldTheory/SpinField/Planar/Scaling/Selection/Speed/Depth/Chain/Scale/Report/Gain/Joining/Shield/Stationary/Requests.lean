module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cluster

/-! A stationary expansion is used only on a central, separated
collection of true stopping letters. On the lower side the omitted
prices are determined by that collection alone. -/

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

theorem overhead {F : ℝ} {h w : ℕ} (hi : 0 < i)
    (hh : (h:ℝ)+1 ≤ F*i) (hw : w ≤ h) (extra : ℕ) :
    ((w+extra:ℕ):ℝ)+1 ≤ (F+extra)*i := by
  rw [Nat.cast_add,add_mul,add_right_comm]
  exact add_le_add ((add_le_add (Nat.cast_le.mpr hw) le_rfl).trans hh)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hi))

end Stationary

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
