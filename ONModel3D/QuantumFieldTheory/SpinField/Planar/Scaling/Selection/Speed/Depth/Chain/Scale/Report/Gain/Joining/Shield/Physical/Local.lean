module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Recover

/-! Use the real trial density to compare the two raw posteriors.
With no prices present, their angular parts and private histories
are exchanged by the same subtree operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian
open Layer (Sensor Spot)
open Raw (Evidence Weight)
open Raw.Exchange (Carries)
open Recovery.Letter (Word)

namespace Physical

attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {s : List (History.Stage (Word B m × U))} {b : U → B}
    {q : Spot L s.length} {a : ℕ} {σ : Sensor L}
    {S : Finset Site} {R : Finset L.Index}
    {w : Weight L.region (L.State B U)} [IsProbabilityMeasure w.law]
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]

theorem table_cost (h : q.Above a) :
    Trace.cost univ (atom w (fields σ b s q)) Prod.fst Prod.snd Prod.fst ≤
      2 * ∫ x, (q.probe σ b s w).first x ∂w.law := by
  have : IsProbabilityMeasure (q.probe σ b s w).ref.law :=
    (inferInstance : IsProbabilityMeasure w.law)
  refine recover (P := q.probe σ b s w) (H := (q.known σ b s).represent.choose)
    (E := stopped q.middle b) (U := (acquired σ b s q).represent.choose)
    (known_record h w) rfl ?_
  intro x y he
  exact (acquired σ b s q).represent.choose_spec.2 _ _ (Evidence.view_eq.mp he).atom

variable [Nonempty B] [Nonempty U]
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}

theorem Inner.mean (h : Inner q σ b S R) (hν : IsFreeBoundaryState betaChi ν)
    (hk : (Sensor.board σ b).Feeds K)
    (hw : Carries w ν K (fun _ => 1)) :
    (∫ x, (q.probe σ b s w).first x ∂w.law) ≤
      ∫ x, rimCost (probe q σ b w S) x ∂w.law := by
  have : IsProbabilityMeasure (probe q σ b w S).ref.law :=
    (inferInstance : IsProbabilityMeasure w.law)
  refine mean_rim (probe q σ b w S) (fun z f hf hr => ?_)
  have hm := (h.box (w := w) hk).trade (a := (probe q σ b w S).read.view)
    h.free hν hw hw (fun _ _ _ => rfl) (fun _ _ => h.observe) z
  exact hm.equal hf hr

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
