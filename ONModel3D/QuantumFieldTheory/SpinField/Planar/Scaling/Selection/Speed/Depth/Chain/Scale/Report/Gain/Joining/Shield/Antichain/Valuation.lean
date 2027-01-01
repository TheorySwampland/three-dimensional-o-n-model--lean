module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Pairing

/-! Use the same chart valuation as for a full fixed layer, with
the arbitrary stopped test relayed to the first letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision.Chart (valuation price represents exposed)
open Translation (Tilt Positive)

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace Ω] {T : Tilt (Word B m)} {s : ℝ}
    (μ : ProbabilityMeasure Ω) (P : Sensor Ω (Word B m)) (H : Word B m → Law B)
    (K : Rules B m)

omit [MeasurableSingletonClass B] in
theorem chart (f : (↥L.nodes → B) → ℝ) :
    response μ P (fun i : ↥L.leaf => Precision.Chart.price T s i.val) H K f =
      Precision.Chart.read μ P L.leaf T s H (relay K f) :=
  integral_congr_ae (.of_forall fun ω => collect (L := L) (Precision.Chart.inputs P L.leaf ω)
    (fun i => Precision.Chart.price T s i.val) H K f)

variable {E : ↥L.leaf → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (O : ContinuousMultilinearMap ℝ E ℝ) (q : ∀ i, Word B m → E i) (G : ∀ i, B → E i)
    (hp : Positive T s) (hv : T.zone ⊆ L.leaf) (he : T.base = P.draw μ)
    (hr : represents O H q (fun i => Precision.Chart.price T s i.val) G)
    (hq : ∀ x : ↥L.leaf → Word B m, O (fun i => q i (x i)) = exposed T s L.leaf x)

include hp hv he hr hq in
theorem evaluate [Nonempty B] (f : (↥L.nodes → B) → ℝ) :
    response μ P (fun i : ↥L.leaf => Precision.Chart.price T s i.val) H K f =
      valuation O G (relay K f) := by
  rw [chart,← Precision.Chart.observe hp hv he,Precision.Chart.valuation_eq O H q G hp hr hq]

include hp hv he hr hq in
theorem evaluate_quotient [Nonempty B] {p : Experiment.PricesAt B m L.leaf}
    (h : ∀ i, p.factor i = Precision.Chart.price T s i.val) (f : (↥L.nodes → B) → ℝ) :
    markedValue μ P H K p f = valuation O G (relay K f) / valuation O G (fun _ => 1) := by
  have hu : relay K (fun _ : ↥L.nodes → B => 1) = fun _ => 1 :=
    funext fun x => relay_one (H Classical.ofNonempty) K x
  rw [markedValue,funext h,evaluate μ P H K O q G hp hv he hr hq,
    evaluate μ P H K O q G hp hv he hr hq,hu]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
