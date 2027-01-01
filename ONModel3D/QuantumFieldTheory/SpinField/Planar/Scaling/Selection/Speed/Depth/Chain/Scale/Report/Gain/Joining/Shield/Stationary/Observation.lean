module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Stops

/-! Identify both free readings with the conditional private product.
Use an arbitrary signed quantity as the numerator so that the
same estimate applies to the undersampled and the upper cases. -/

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
open TreeLaw (signals sensor_pos)
open Initial (Margin goal)

variable {σ : Type} {M : Layout σ} {J₀ : Finset σ}
    {m₀ n d a : ℕ} {c ε r₀ y κ B₀ : ℝ}
    (P₀ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))

def mean (P₀ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (H : Word B m → Law B) (A : Finset L.Index) (g : (↥A → B) → ℝ) :=
  ∫ ω, (Law.array (signals P₀ L H A ω)).mean g ∂μ.toMeasure

def Evaluation (P₀ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (H : Word B m → Law B) (A : Finset L.Index)
    (u : ((↥A → B) → ℝ) → ℝ) (κ χ B₀ r₀ y : ℝ) (d n : ℕ) :=
  ∀ g : (↥A → B) → ℝ, (∀ z, g z ∈ Set.Icc 0 1) →
    Evaluated μ.toMeasure (signals P₀ L H A) g (u g) (mean P₀ μ H A g) κ χ B₀ r₀ y d n

theorem free (t : Balance.Track B ρ J b G) (hl : L.Separate)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (hd : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ w z, κ ≤ (ρ.kernel w).mass z)
    (g : (↥A → B) → ℝ) :
    mean P₀ μ ρ.kernel A g =
      TreeLaw.value (entries ((regroup P₀ m).draw μ) L.leaf) (fun _ => ρ.kernel)
        (fun w => g (A.restrict w)) /
      TreeLaw.value (L := L) (entries ((regroup P₀ m).draw μ) L.leaf)
        (fun _ => ρ.kernel) (fun _ => 1) := by
  have hh := (TreeLaw.base P₀ μ hl t ha hd hκ hu hk).table g
  rw [TreeLaw.law_mean] at hh
  simpa only [one_mul,mean] using hh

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

end Stationary

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
