module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Point

/-! Measurability of posterior derivatives as functions of the true state and the report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

def atOutput (S : K → Ω → ℝ) (p : Sample Ω K) : Sample Ω K := (p.1, report S p)

omit [Fintype K] in
theorem measurable_atOutput (hS : ∀ i, Measurable (S i)) :
    Measurable (atOutput S) :=
  measurable_fst.prodMk (measurable_report hS)

def driftAt (μ : ProbabilityMeasure Ω) (S V : K → Ω → ℝ) (z : Sample Ω K) : ℝ :=
  drift (post μ S z.2) S V z.2 z.1

def gainSlopeAt (μ : ProbabilityMeasure Ω) (S V : K → Ω → ℝ) (X : Ω → ℝ)
    (z : Sample Ω K) : ℝ :=
  gainSlope (post μ S z.2) S V X z.2 z.1

theorem measurable_slope (hS : ∀ i, Measurable (S i)) (hV : ∀ i, Measurable (V i)) :
    Measurable fun q : Sample Ω K × Ω => slope S V q.1.2 q.1.1 q.2 :=
  Finset.measurable_fun_sum _ fun i _ =>
    (((measurable_pi_apply i).comp measurable_fst.snd).sub ((hS i).comp measurable_snd)).mul
      (((hV i).comp measurable_snd).sub ((hV i).comp measurable_fst.fst))

theorem measurable_driftAt (μ : ProbabilityMeasure Ω)
    (hS : ∀ i, Measurable (S i)) (hV : ∀ i, Measurable (V i)) :
    Measurable (driftAt μ S V) :=
  measurable_post_mean μ hS measurable_snd (F := fun z => slope S V z.2 z.1)
    (measurable_slope hS hV)

theorem measurable_gainSlopeAt (μ : ProbabilityMeasure Ω)
    (hS : ∀ i, Measurable (S i)) (hV : ∀ i, Measurable (V i)) (hX : Measurable X) :
    Measurable (gainSlopeAt μ S V X) := by
  have hm : Measurable (fun p : Sample Ω K => ∫ x, X x ∂post μ S p.2) :=
    measurable_post_mean μ hS measurable_snd (F := fun _ => X) (hX.comp measurable_snd)
  have hc : Measurable (fun p : Sample Ω K => centered (post μ S p.2) X p.1) :=
    (hX.comp measurable_fst).sub hm
  refine measurable_const.mul (hc.mul ?_)
  exact measurable_post_mean μ hS measurable_snd
    (F := fun p x => centered (post μ S p.2) X x * slope S V p.2 p.1 x)
    (((hX.comp measurable_snd).sub (hm.comp measurable_fst)).mul (measurable_slope hS hV))

theorem measurable_logOutput (μ : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i)) :
    Measurable (logOutput μ S) :=
  ((Heat.continuous_density μ.toMeasure (measurable_signal hS) 1).measurable.comp
    (measurable_report hS)).log

theorem measurable_gain (μ : ProbabilityMeasure Ω)
    (hS : ∀ i, Measurable (S i)) (hX : Measurable X) :
    Measurable (gain μ S X) := by
  have hm := measurable_mean μ hS hX
  exact ((measurable_const.mul (hX.comp measurable_fst)).mul hm).sub (hm.pow_const 2)

theorem measurable_cov (μ : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (cov μ S X Y) :=
  (measurable_mean μ hS (hX.mul hY)).sub
    ((measurable_mean μ hS hX).mul (measurable_mean μ hS hY))

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
