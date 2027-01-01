module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Reading

/-! Read the two real comparisons from the decoupled bounds, keeping the original normalized free means. -/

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

open Critical
open Experiment.Reading (regroup)
open TreeLaw (signals sensor_pos)
open Initial (Margin goal)

variable {σ : Type} {M : Layout σ} {J₀ : Finset σ}
    {m₀ n d a : ℕ} {c ε r₀ y κ B₀ : ℝ}
    (P₀ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))

def Evaluation (P₀ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (H : Word B m → Law B) (A : Finset L.Index)
    (u : ((↥A → B) → ℝ) → ℝ) (κ χ B₀ r₀ y : ℝ) (d n : ℕ) :=
  ∀ g : (↥A → B) → ℝ, (∀ z, g z ∈ Set.Icc 0 1) →
    Evaluated μ.toMeasure (signals P₀ L H A) g (u g) (mean P₀ μ H A g) κ χ B₀ r₀ y d n

theorem observe (t : Balance.Track B ρ J b G) (hl : L.Separate)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (hd : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ w z, κ ≤ (ρ.kernel w).mass z)
    (hr : Margin d C B₀ (goal c ε) y r₀) (hi : Cut.Request M a c ε J₀ δ)
    (hn : (n:ℝ)+1 ≤ C*J₀.card) (hc : exp r₀ ≤ 3/2)
    {u : ((↥A → B) → ℝ) → ℝ} (he : Evaluation P₀ μ ρ.kernel A u κ χ B₀ r₀ y d n)
    (g : (↥A → B) → ℝ) (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    |u g - mean P₀ μ ρ.kernel A g| ≤ δ/8 * (mean P₀ μ ρ.kernel A g)^χ := by
  have hq := TreeLaw.base P₀ μ hl t ha hd hκ hu hk
  have hh := he g hg
  rw [mean,hq.table] at hh ⊢
  exact hh.result hr hi hn hc hq hg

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

open Critical
open Experiment.Reading (regroup)
open TreeLaw (signals sensor_pos Rules topRule markedValue bareValue stops)
open Initial (Margin goal)

variable {σ : Type} {M : Layout σ} {J₀ : Finset σ}
    {n d a : ℕ} {c ε r₀ y κ B₀ : ℝ}
    (P₀ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (t₀ : Balance.Track B ρ J b G)


variable (hl : L.Separate) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (hd : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ w z, κ ≤ (ρ.kernel w).mass z)
    (hr : Margin d C B₀ (goal c ε) y r₀) (hi : Cut.Request M a c ε J₀ δ)
    (hn : (n:ℝ)+1 ≤ C*J₀.card) (hc : exp r₀ ≤ 3/2)

include t₀ hl ha hd hκ hu hk

include hr hi hn hc

theorem high {K : Rules B m} {price : Experiment.PricesAt B m L.leaf}
    (he : Evaluation P₀ μ ρ.kernel A
      (fun g => markedValue μ (regroup P₀ m) ρ.kernel K price (g ∘ stops A ha))
      κ χ B₀ r₀ y d n) :
    TreeLaw.Upper (L := L) ρ.kernel (entries ((regroup P₀ m).draw μ) L.leaf)
      (fun i => topRule ρ.kernel K i.val) price (Subset.refl _) A (δ/8) χ := by
  refine TreeLaw.compare_upper μ (regroup P₀ m) ρ.kernel K price ha ?_
  intro g hg
  dsimp only
  rw [bare P₀ μ t₀ hl ha hd hκ hu hk]
  exact observe P₀ μ t₀ hl ha hd hκ hu hk hr hi hn hc he g hg

theorem low {hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes}
    (he : Evaluation P₀ μ ρ.kernel A (TreeLaw.external P₀ μ ρ.kernel p hz D A)
      κ χ B₀ r₀ y d n) :
    TreeLaw.Lower P₀ μ ρ.kernel p hz D A (δ/8) χ :=
  observe P₀ μ t₀ hl ha hd hκ hu hk hr hi hn hc he

end Stationary.Measured

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
