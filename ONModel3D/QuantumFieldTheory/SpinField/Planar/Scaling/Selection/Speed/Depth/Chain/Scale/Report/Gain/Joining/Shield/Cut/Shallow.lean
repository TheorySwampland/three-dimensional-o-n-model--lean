module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Push

/-! Read a shallow stopped vector in the tilted price-layer table,
then use the finite channel of the later rows. The reference test
is evaluated on the same coordinates under the uncorrected chain. -/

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

private theorem after_bound {T : Type} {I : Finset T} {F : Slice L I}
    (ha : ∀ i ∈ I, k+1 ≤ F.cut i) : ∀ i ∈ F.bottom, k+1 ≤ L.level i := by
  intro i hi
  obtain ⟨x,hx,hc⟩ := mem_biUnion.mp hi
  exact (ha x hx).trans_eq (mem_filter.mp hc).2.symm

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace Cut

variable {η : Pattern 2 L.region} {T : Type} {I : Finset T} {F : Slice L I}

def upperMean (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : Balance.Track B ρ J b G)
    (r : Experiment.Rows L B) (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (A : Finset L.Index) (f : (↥A → B) → ℝ) :=
  (∫ σ, (testLaw ρ.kernel r (read L.region σ) (plane L k)).mean
    (fun y => onPlane p hz y * transport t r k A f y) ∂ν.toMeasure) /
      normalizer ν r ρ.kernel p hz

theorem upper_exact (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (ha : ∀ i ∈ A, k+1 ≤ L.level i) (f : (↥A → B) → ℝ) :
    ratio (r.restart t p k hν).base ((retain p ∅).tilt L b k) (p.tilt L b k) *
      (law t A (r.restart t (retain p ∅) k hν).weight).mean f =
        upperMean ν t r p hz A f := by
  refine (weighted_mean hν hl t r p hz _ _ f).trans (congrArg (· / normalizer ν r ρ.kernel p hz)
    (integral_congr_ae (.of_forall fun σ => ?_)))
  have he : marked (retain p ∅) b k A f = marked p b k A f := by
    funext x
    simp only [marked,PricesAt.value,retain,notMem_empty,ite_false]
  rw [he]
  exact push hl t r p _ hz ha f

theorem shallow (hl : L.Separate) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (ha : ∀ i ∈ I, k+1 ≤ F.cut i)
    (h : ∀ f : (↥F.bottom → B) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
      |upperMean ν t r p hz F.bottom f - freeMean ν ρ.kernel r F.bottom f| ≤
        δ * (freeMean ν ρ.kernel r F.bottom f)^χ) :
    estimate hν t r (restore r ∅ ρ.kernel) p k ∅ F.bottom δ χ := by
  have ht := after_bound ha
  intro f hf
  have hu := h f hf
  have hh : freeMean ν ρ.kernel r F.bottom f =
      (law t F.bottom ((restore r ∅ ρ.kernel).restart t p k hν).base).mean f :=
    reference_mean hν hl t _ p k F f
  rw [hh,← upper_exact hν hl t r p hz ht f] at hu
  exact hu

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
