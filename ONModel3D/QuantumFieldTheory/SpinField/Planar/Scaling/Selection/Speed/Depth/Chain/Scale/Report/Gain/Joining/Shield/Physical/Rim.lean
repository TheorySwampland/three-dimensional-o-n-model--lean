module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe

/-! A reading outside a smaller raw rim cannot increase the mean
cost beyond the cost of revealing that rim. First fix a witness
for each discrete history, then average over its posterior before
using stationarity. No measurable selection of the witness is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics ProbabilityTheory
open Raw (Probe Evidence)
open scoped ProbabilityTheory

namespace Physical

variable {W : Type} {Λ : Finset Site} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (V : Probe Λ W)

def rimCost (x : Pattern 2 Λ × W) :=
  V.read.distance (V.ref.posterior V.wall x) (V.ref.posterior V.known x)

omit [Fintype W] [MeasurableSingletonClass W] in
private theorem more : V.fixed.Adds (V.extra.join V.wall) := by
  constructor
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union_right _ (mem_union_left _ h)
    exact mem_union_left _ h
  exact fun _ _ h => ⟨h.2.1,h.1⟩

variable [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)]

theorem pointwise
    (he : ∀ z f, Bounded f → Reads V.read.view f →
      (∫ y, f y ∂V.ref.posterior (V.extra.join V.wall) z) = ∫ y, f y ∂V.ref.posterior V.wall z)
    (x : Pattern 2 Λ × W) :
    V.first x ≤ ∫ z, rimCost V z ∂V.ref.posterior V.fixed x := by
  obtain ⟨f,hf,hr,h⟩ := V.read.witness (μ := V.ref.posterior V.fixed x)
    (ν := V.ref.posterior V.known x)
  let c := ∫ y, f y ∂V.ref.posterior V.known x
  have hb : Bounded (rimCost V) := V.read.bounded_distance
  rw [Raw.Probe.first,h,sub_le_iff_le_add']
  have hi := hb.integrable (V.ref.posterior V.fixed x)
  have hu := hf.invariant (V.ref.posterior (V.extra.join V.wall)) (V.ref.keep (more V) x)
  rw [← hu]
  refine le_trans ?_ (show (∫ z, c + rimCost V z ∂V.ref.posterior V.fixed x) =
      c + ∫ z, rimCost V z ∂V.ref.posterior V.fixed x by
        rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]).le
  refine integral_mono_ae ((hf.average _).integrable _) ((integrable_const _).add hi) ?_
  filter_upwards [V.ref.stay V.fixed x] with z hz
  change (∫ y, f y ∂V.ref.posterior (V.extra.join V.wall) z) ≤ c + rimCost V z
  rw [he z f hf hr]
  unfold c
  rw [V.ref.same V.known ((V.known.left V.extra).same hz)]
  exact V.read.compare f hf hr

theorem mean_rim [IsProbabilityMeasure V.ref.law]
    (he : ∀ z f, Bounded f → Reads V.read.view f →
      (∫ y, f y ∂V.ref.posterior (V.extra.join V.wall) z) = ∫ y, f y ∂V.ref.posterior V.wall z) :
    (∫ x, V.first x ∂V.ref.law) ≤ ∫ x, rimCost V x ∂V.ref.law := by
  have hb : Bounded (rimCost V) := V.read.bounded_distance
  exact (integral_mono (V.bounded_first.integrable _)
    ((hb.average _).integrable _) (pointwise V he)).trans_eq
      (hb.invariant (V.ref.posterior V.fixed) (V.ref.stationary V.fixed))

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
