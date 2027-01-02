module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component
import Mathlib.Tactic.Positivity

/-! A common pointwise majorant for the true magnetic density controls
both the full integral and the discarded part of each coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Filter MeasureTheory Finset
open Atlas (Cell Resolution)
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel)
open Letter.Period.Magnetic
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical

variable {A α σ B C t : ℝ} {n : ℕ} {K : Kernel 2} {f : SpinTest 2}

structure Envelope (K : Kernel 2) (f : SpinTest 2) (B C α : ℝ) : Prop where
  constant : 0 < B
  price : 0 < C
  exponent : 0 ≤ α
  regular : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x}
  bound : ∀ n (c : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    |Moment.density K (fun _ => f) c x| ≤ B * C^n * cover α x

namespace Envelope

variable (h : Envelope K f B C α)
include h

theorem measurable (c : Fin n → Fin 2) :
    AEStronglyMeasurable (Moment.density K (fun _ => f) c) volume := by
  have hh := (Mixed.Borel.Raw.kernel h.regular n).comp
    (measurable_const (a := c) |>.prodMk (measurable_id (α := Config 2 n)))
  have hg : Continuous (fun x : Config 2 n => ∏ i, f (x i) (c i)) :=
    continuous_finsetProd _ fun i _ =>
      (Critical.projectTest (N := 2) (c i) f).continuous.comp (continuous_apply i)
  refine (hh.mul hg.measurable).aestronglyMeasurable.congr ?_
  filter_upwards [ae_injective_config n] with x hx
  exact congrArg (· * ∏ i, f (x i) (c i)) (ite_eq_left hx)

theorem integrable (hα : 2*α < 3) (c : Fin n → Fin 2) :
    Integrable (Moment.density K (fun _ => f) c) := by
  refine ((integral_bound h.exponent hα n).1.const_mul (B*C^n)).mono'
    (h.measurable c) ?_
  filter_upwards [ae_injective_config n] with x hx
  exact h.bound n c x hx

variable (s : Resolution) (N : ℕ)

theorem kept (hα : 2*α < 3) (A : ℝ) (c : Fin n → Fin 2) :
    Integrable (fun x => mask s N A x * Moment.density K (fun _ => f) c x) := by
  refine (h.integrable hα c).norm.mono'
    (((continuous_mask s N A).aestronglyMeasurable).mul (h.measurable c)) ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul,Real.norm_of_nonneg (bounds s N A x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (bounds s N A x).2

theorem discarded (ha : 0 ≤ A) (hs : 0 ≤ σ) (c : Fin n → Fin 2)
    (x : Config 2 n) (hx : Function.Injective x) :
    |Moment.density K (fun _ => f) c x - mask s N A x * Moment.density K (fun _ => f) c x| ≤
      (cutoff s N A)^σ * (B*C^n) * cover (α+σ) x := by
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (bounds s N A x).2)]
  refine (mul_le_mul_of_nonneg_left (h.bound n c x hx)
    (sub_nonneg.mpr (bounds s N A x).2)).trans ?_
  rw [mul_left_comm,mul_comm ((cutoff s N A)^σ),mul_assoc (B*C^n) ((cutoff s N A)^σ)]
  exact mul_le_mul_of_nonneg_left (error s N ha hs α hx) (mul_nonneg h.constant.le
    (pow_nonneg h.price.le _))

end Envelope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
