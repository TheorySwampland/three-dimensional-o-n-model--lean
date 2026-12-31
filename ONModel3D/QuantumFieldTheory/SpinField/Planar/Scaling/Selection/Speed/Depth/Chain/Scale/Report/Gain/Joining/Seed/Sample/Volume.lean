module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Positive

/-! Extend an actual finite ordered experiment by the unseen spins,
keeping the original private law and the entire normalized tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (continuous_read)
local notation "Check" => Stress.Fixed.Gap.Report.Test
open Seed.Sample (joint tape measurable_tape)
open scoped Classical ENNReal
local notation "Ω" => SpinConfiguration 2

variable {B U : Type} [Fintype B] [Fintype U] {ν : ProbabilityMeasure Ω} {m : ℕ}
    (a : Volume ν B U m)

def priorLaw : Measure (Ω × a.State) := joint ν (a.book.law ∘ LayerBridge.Exterior.read a.region)

instance priorLaw_prob : IsProbabilityMeasure a.priorLaw :=
  Seed.Sample.probability ν fun w =>
    (Shield.Raw.measurable_law a.rows w).comp (continuous_read _).measurable

theorem prior_map : a.priorLaw.map (tape a.region) = a.base.law :=
  Seed.Sample.projection a.free (Shield.Raw.measurable_law a.rows)

def paid : Measure (Ω × a.State) :=
  a.priorLaw.tilted ((fun x => Real.log (a.tilt.factor x)) ∘ tape a.region)

theorem paid_map : a.paid.map (tape a.region) = a.weight.law := by
  have ht : Measurable (fun x => Real.log (a.tilt.factor x)) := a.tilt.measurable.log
  rw [paid,Translation.map_tilt _ (measurable_tape _) ht,a.prior_map,weight,a.tilt.law]

instance paid_prob : IsProbabilityMeasure a.paid := by
  have hi := IsProbabilityMeasure.measure_univ (μ := a.weight.law)
  rw [← a.paid_map,Measure.map_apply (measurable_tape _) MeasurableSet.univ,
    Set.preimage_univ] at hi
  exact ⟨hi⟩

theorem paid_display : Shield.Frontier.Display a.paid Prod.snd (Shield.Raw.marginal a.weight) := by
  refine ⟨fun s => measurable_snd (Set.toFinite s).measurableSet,fun f => ?_⟩
  have hm : Measurable (fun z : Pattern 2 a.region × a.State => f z.2) :=
    (measurable_of_finite f).comp measurable_snd
  exact (integral_map (μ := a.paid) (measurable_tape a.region).aemeasurable
    hm.aestronglyMeasurable).symm.trans (by rw [a.paid_map]; exact (Shield.Raw.display a.weight).law f)

theorem normalizer : (∫ x, a.tilt.factor (tape a.region x) ∂a.priorLaw) =
    ∫ z, a.tilt.factor z ∂a.base.law := by
  rw [← a.prior_map,integral_map (measurable_tape _).aemeasurable
    a.tilt.measurable.aestronglyMeasurable]

theorem paid_mean {F : Ω × a.State → ℝ} {C : ℝ} (hF : Check F C) :
    (∫ x, F x ∂a.paid) =
      ∫ σ, (a.book.law (LayerBridge.Exterior.read a.region σ)).mean
        (fun w => a.tilt.factor (tape a.region (σ,w)) /
          (∫ z, a.tilt.factor z ∂a.base.law) * F (σ,w)) ∂ν.toMeasure := by
  have hd := a.tilt.mean_pos a.base
  have ht : Check (fun x : Ω × a.State => a.tilt.factor (tape a.region x) /
      (∫ z, a.tilt.factor z ∂a.base.law)) (a.right / (∫ z, a.tilt.factor z ∂a.base.law)) := by
    refine ⟨(a.tilt.measurable.comp (measurable_tape _)).div_const _,fun x => ?_⟩
    rw [abs_of_pos (div_pos (a.tilt.positive _) hd)]
    exact div_le_div_of_nonneg_right (a.tilt.bounds _).2 hd.le
  rw [paid,integral_tilted]
  simp only [Function.comp_apply,Real.exp_log (a.tilt.positive _),smul_eq_mul,a.normalizer]
  exact Seed.Sample.mean ν (K := a.book.law ∘ LayerBridge.Exterior.read a.region)
    (fun w => (Shield.Raw.measurable_law a.rows w).comp (continuous_read _).measurable) (ht.mul hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume
end
