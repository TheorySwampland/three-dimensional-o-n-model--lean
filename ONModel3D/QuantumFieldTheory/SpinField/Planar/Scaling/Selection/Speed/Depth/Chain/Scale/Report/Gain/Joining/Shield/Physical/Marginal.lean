module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Result

/-! A surjective discrete readout of a trial has positive atoms.
Indeed every discrete slice at a realized value is a probability
kernel. This gives a strict finite law without a uniform atom bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics ProbabilityTheory
open UniqueCFT.Report (Law)
open Raw (Weight)
open scoped ENNReal ProbabilityTheory

namespace Physical

variable {W X : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {Λ : Finset Site}
    (w : Weight Λ W) [IsProbabilityMeasure w.law] {r : W → X}

def atom (w : Weight Λ W) (r : W → X) (x : X) :=
  (w.law.map (r ∘ Prod.snd)).real {x}

theorem evaluate (r : W → X) (f : X → ℝ) :
    (∫ y, f (r y.2) ∂w.law) = ∑ x, atom w r x * f x := by
  have hm : Measurable (r ∘ (Prod.snd : Pattern 2 Λ × W → W)) :=
    (measurable_of_finite _).comp measurable_snd
  change (∫ x, f ((r ∘ Prod.snd) x) ∂w.law) = _
  rw [← integral_map hm.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype .of_finite]
  simp only [atom,smul_eq_mul]

omit [Fintype X] in
theorem atom_pos (hr : Function.Surjective r) (x : X) : 0 < atom w r x := by
  have hm : Measurable (r ∘ (Prod.snd : Pattern 2 Λ × W → W)) :=
    (measurable_of_finite _).comp measurable_snd
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  obtain ⟨z,rfl⟩ := hr x
  obtain ⟨η⟩ := nonempty_of_isProbabilityMeasure (StatisticalMechanics.reference 2 Λ)
  intro he
  have hs := w.slice r id (η,z)
  change w.law (cell (r ∘ Prod.snd) id (id (r z))) = 0 at he
  rw [slice,Measure.restrict_eq_zero.mpr he,smul_zero] at hs
  have hu := congrArg (fun m : Measure (Pattern 2 Λ × W) => m Set.univ) hs
  simp at hu

def readout (hr : Function.Surjective r) : Law X where
  mass := atom w r
  positive := atom_pos w hr
  total := by simpa using (evaluate w r (fun _ => 1)).symm

theorem readout_mean (hr : Function.Surjective r) (f : X → ℝ) :
    (∫ x, f (r x.2) ∂w.law) = (readout w hr).mean f :=
  evaluate w r f

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
