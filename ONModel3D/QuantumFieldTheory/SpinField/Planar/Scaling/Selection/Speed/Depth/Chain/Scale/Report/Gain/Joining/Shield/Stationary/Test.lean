module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Observation

/-! Turn expansions of the true priced readings into the two
normalized tests, using the free integral on precisely the same
stopping antichain in each comparison. -/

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

theorem bare (g : (↥A → B) → ℝ) :
    bareValue μ (regroup P₀ m) ρ.kernel (g ∘ stops A ha) =
      mean P₀ μ ρ.kernel A g := by
  rw [free P₀ μ t₀ hl ha hd hκ hu hk,bareValue,← TreeLaw.bare_eq,← TreeLaw.bare_eq]
  simp only [TreeLaw.stop_eq ha,Function.comp_apply]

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

end Stationary

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
