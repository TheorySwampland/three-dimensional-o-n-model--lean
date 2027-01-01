module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Valuation

/-! Apply the complete exterior equivalence only to the central box.
All the other prices stay inside the exterior test, including those
on the second chart of the sphere. -/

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

variable [Fintype B] [Nonempty B] {s : ℕ} (K : Rules B m)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (hi : Stationary.Interior A s)

def central (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ) (y : ↥(box s) → B) :=
  relay K (g ∘ stops A ha) (fun i => if h : i.val ∈ box s then y ⟨i.val,h⟩ else Classical.ofNonempty)

include hi in
theorem restriction (H : Word B m → Law B) (hv : box s ⊆ L.leaf)
    (g : (↥A → B) → ℝ) (w : Site → Word B m) :
    (Law.array fun i => H (L.leaf.restrict w i)).mean (relay K (g ∘ stops A ha)) =
      (Law.array fun i => H ((box s).restrict w i)).mean (central K ha g) := by
  let e : ↥(box s) ↪ ↥L.leaf :=
    ⟨fun i => ⟨i.val,hv i.property⟩,
      fun _ _ he => Subtype.ext (congrArg (fun i : ↥L.leaf => i.val) he)⟩
  refine Eq.trans ?_ ((Precision.restrict_array (fun i => H (L.leaf.restrict w i)) e).mean
    (central K ha g))
  refine congrArg _ (funext fun x => support K ha hi g ?_)
  intro i hi
  simp only [dite_eq_left hi,Function.comp_apply]
  rfl

open Precision.Chart (valuation represents exposed)
open Translation (Tilt Positive)

variable [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace Ω]
    {T : Tilt (Word B m)} {t : ℝ} {μ : ProbabilityMeasure Ω} {P : Sensor Ω (Word B m)}
    (H : Word B m → Law B)
    {E : ↥(box s) → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (O : ContinuousMultilinearMap ℝ E ℝ) (q : ∀ i, Word B m → E i) (G : ∀ i, B → E i)

include hi in
theorem local_ratio (hp : Positive T t) (hv : T.zone ⊆ L.leaf) (hc : box s ⊆ L.leaf)
    (he : T.base = P.draw μ)
    (hr : represents O H q (fun i => Precision.Chart.price T t i.val) G)
    (hq : ∀ x : ↥(box s) → Word B m, O (fun i => q i (x i)) = exposed T t (box s) x)
    {p : Experiment.PricesAt B m L.leaf}
    (h : ∀ i, p.factor i = Precision.Chart.price T t i.val) (g : (↥A → B) → ℝ) :
    markedValue μ P H K p (g ∘ stops A ha) =
      valuation O G (central K ha g) / valuation O G (fun _ => 1) := by
  have hu : relay K (fun _ : ↥L.nodes → B => 1) = fun _ => 1 :=
    funext fun x => relay_one (H Classical.ofNonempty) K x
  rw [markedValue,funext h,chart,chart,hu,← Precision.Chart.denominator hp hv he,
    ← Precision.Chart.observe hp hv he,Precision.Chart.valuation_one O H q G hp hr hq,
    Precision.Chart.valuation_eq O H q G hp hr hq]
  simp_rw [restriction K ha hi H hc]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
