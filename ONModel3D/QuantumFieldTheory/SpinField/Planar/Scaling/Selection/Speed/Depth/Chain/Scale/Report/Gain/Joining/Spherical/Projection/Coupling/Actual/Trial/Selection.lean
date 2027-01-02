module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Reserve

/-! The hard choice is measurable jointly in the input data and the
point at which a cell is requested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical


variable {I A Z : Type} [LinearOrder I] [Countable I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable A] [MeasurableSpace Z]
    {s : I → Set Atlas.Space} {x : Z → Atlas.Space}
    {d : Z → A → Set Atlas.Space} {r : Z → A → ℝ} {c : Z → A → I}

theorem measurable_reserve (hs : ∀ i, MeasurableSet {z | x z ∈ s i})
    (hd : ∀ a, MeasurableSet {z | x z ∈ d z a})
    (hr : ∀ a, Measurable fun z => r z a)
    (hc : ∀ a, Measurable fun z => c z a) (i : I) :
    MeasurableSet {z | x z ∈ reserve s (d z) (r z) (c z) i} := by
  have hle (a b : A) : MeasurableSet {z | c z a ≤ c z b} :=
    (Set.to_countable {q : I × I | q.1 ≤ q.2}).measurableSet.preimage
      ((hc a).prodMk (hc b))
  have hw (a) : MeasurableSet {z | Winner (d z) (r z) (c z) a (x z)} := by
    simp only [Winner,imp_iff_not_or,Set.ofPred_and,Set.ofPred_or,Set.ofPred_forall]
    exact (hd a).inter (.iInter fun b => (hd b).compl.union
      ((measurableSet_le (hr a) (hr b)).inter
        ((measurableSet_eq_fun (hr a) (hr b)).compl.union (hle a b))))
  simp only [mem_reserve,Set.ofPred_or,Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
  exact ((hs i).inter (.iInter fun a => (hd a).compl)).union
    (.iUnion fun a => ((measurableSet_singleton i).preimage (hc a)).inter (hw a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
