module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Base

/-! The lower branch is a tilted scalar spin integral paired with
one independent product of real base sensors. The normalizer
always includes the prices at the sites reserved for the test. -/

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

namespace Cut

variable {η : Pattern 2 L.region} {T : Type} {I : Finset T} {F : Slice L I}

def lowerMean (ν : ProbabilityMeasure (SpinConfiguration 2)) (H : Word B m → Law B)
    (r : Experiment.Rows L B) (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (F : Slice L I) (f : (↥F.bottom → B) → ℝ) :=
  (∫ σ, (∏ z ∈ (F.removed (shadows hz))ᶜ, activity H r p (read L.region σ) hz z) *
    (testLaw H r (read L.region σ) F.bottom).mean f ∂ν.toMeasure) / normalizer ν r H p hz

def freeMean (ν : ProbabilityMeasure (SpinConfiguration 2)) (H : Word B m → Law B)
    (r : Experiment.Rows L B) (A : Finset L.Index) (f : (↥A → B) → ℝ) :=
  ∫ σ, (testLaw H (restore r ∅ H) (read L.region σ) A).mean f ∂ν.toMeasure

theorem lower_exact (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (F : Slice L I)
    (f : (↥F.bottom → B) → ℝ) :
    let D := F.removed (shadows hz)
    ratio (r.restart t p k hν).base ((retain p D).tilt L b k) (p.tilt L b k) *
      (law t F.bottom (r.restart t (retain p D) k hν).weight).mean f =
        lowerMean ν ρ.kernel r p hz F f := by
  refine (weighted_mean hν hl t r p hz _ _ f).trans (congrArg (· / normalizer ν r ρ.kernel p hz)
    (integral_congr_ae (.of_forall fun σ => ?_)))
  exact factor hl t r p (read L.region σ) hz F f

theorem deep (hl : L.Separate) {hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes}
    (h : ∀ f : (↥F.bottom → B) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
      |lowerMean ν ρ.kernel r p hz F f - freeMean ν ρ.kernel r F.bottom f| ≤
        δ * (freeMean ν ρ.kernel r F.bottom f)^χ) :
    estimate hν t r (restore r ∅ ρ.kernel) p k (F.removed (shadows hz)) F.bottom δ χ := by
  intro f hf
  have hu := h f hf
  have hh : freeMean ν ρ.kernel r F.bottom f =
      (law t F.bottom ((restore r ∅ ρ.kernel).restart t p k hν).base).mean f :=
    reference_mean hν hl t _ p k F f
  rw [hh,← lower_exact hν hl t r p hz F f] at hu
  exact hu

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
