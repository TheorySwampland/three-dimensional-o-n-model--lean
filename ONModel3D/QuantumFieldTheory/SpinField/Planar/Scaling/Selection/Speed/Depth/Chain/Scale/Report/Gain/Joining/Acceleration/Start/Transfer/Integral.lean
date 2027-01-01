module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral

/-! Integrating a test action in an auxiliary variable preserves normality. The geometric integral includes the empty chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

variable {μ : Measure Q} [SFinite μ] {s : P × Q → ℝ} {C : ℝ}

theorem normal_fiber (hs : Measurable s) (hC : 0 ≤ C)
    (hi : ∀ p, Integrable (fun y => s (p,y)) μ) (hb : ∀ p, ∫ y, |s (p,y)| ∂μ ≤ C) :
    Normal (fiber μ s hs hC hi hb) := by
  intro x
  let ν := N.weighted (hi x) (Prod.mk x) measurable_prodMk_left
  have he : atRow x (fiber μ s hs hC hi hb) = N.eval _ ν :=
    ContinuousLinearMap.ext fun f =>
      (N.eval_weighted (hi x) (Prod.mk x) measurable_prodMk_left f).symm
  rw [he]
  exact ν.property

def lengthWeight (p : P × ℕ) := (1/2:ℝ)^p.2

theorem measurable_lengthWeight : Measurable (lengthWeight : P × ℕ → ℝ) :=
  (measurable_from_nat (f := fun n : ℕ => (1/2:ℝ)^n)).comp measurable_snd

def lengths (P : Type) [MeasurableSpace P] : Map P (P × ℕ) :=
  fiber Measure.count lengthWeight measurable_lengthWeight zero_le_two
    (fun _ => Frame.half_integrable) (fun _ => Frame.half_integral)

theorem normal_lengths (P : Type) [MeasurableSpace P] : Normal (lengths P) :=
  normal_fiber measurable_lengthWeight zero_le_two
    (fun _ => Frame.half_integrable) (fun _ => Frame.half_integral)

theorem lengths_eval (f : Table.Map (P × ℕ)) (x : P) :
    lengths P f x = ∑' n : ℕ, (1/2:ℝ)^n * f (x,n) := by
  have hi : ∀ p : P, Integrable (fun y => lengthWeight (p,y)) Measure.count :=
    fun _ => Frame.half_integrable
  change (∫ n : ℕ, lengthWeight (x,n) * f (x,n) ∂Measure.count) = _
  rw [integral_countable (fiber_integrable measurable_lengthWeight hi f x)]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,lengthWeight]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
