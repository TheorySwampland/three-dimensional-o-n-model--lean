module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Test

/-! For the canonical readout the discrete observation added to
the prefix is itself fixed by the reading. Recover the entire
finite conditional cost, with the half-variation convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics
open Raw (Weight Evidence Probe)

namespace Physical

variable {W X Y A : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype A]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {Λ : Finset Site}
    [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)]
    {P : Probe Λ W} [IsProbabilityMeasure P.ref.law]
    {H : W → X} {E : W → Y} {U : W → A}

theorem recover (hk : P.known = Evidence.record H) (he : P.extra = Evidence.record E)
    (hu : ∀ x y : Pattern 2 Λ × W, P.read.view x = P.read.view y → U x.2 = U y.2) :
    Trace.cost univ (atom P.ref (fun x => ((H x,E x),U x))) Prod.fst Prod.snd Prod.fst ≤
      2 * ∫ x, P.first x ∂P.ref.law := by
  let f := fun x => ((H x,E x),U x)
  have hf : P.fixed = Evidence.record (fun x => (H x,E x)) := by
    rw [Raw.Probe.fixed,hk,he,join_record]
  exact dual_cost (display P.ref f) (a := Prod.snd) (f := Prod.fst) (g := Prod.fst)
    P.read hu (fun x => P.ref.posterior P.fixed x) (fun x => P.ref.posterior P.known x)
    P.bounded_first
    (fun x => by rw [hf]; exact P.ref.slice f Prod.fst x)
    (fun x => by rw [hk]; exact P.ref.slice f (Prod.fst ∘ Prod.fst) x)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
