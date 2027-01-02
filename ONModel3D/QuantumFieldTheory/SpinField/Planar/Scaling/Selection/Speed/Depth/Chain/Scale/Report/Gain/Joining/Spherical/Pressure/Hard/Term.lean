module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true and restricted coefficients have one geometric majorant.
Only the discarded coefficient pays the cutoff power. -/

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

namespace Envelope

variable (h : Envelope K f B C α)
include h

theorem original (hs : 0 ≤ σ) (hu : 2*(α+σ) < 3) (n : ℕ) :
    |(n.factorial:ℝ)⁻¹ * Moment.diagonal K f n| ≤ B * (cost C (α+σ))^n := by
  refine coefficient (add_nonneg h.exponent hs) hu h.constant.le h.price.le
    (fun c => Moment.density K (fun _ => f) c) ?_
  intro c
  filter_upwards [ae_injective_config n] with x hx
  exact (h.bound n c x hx).trans (mul_le_mul_of_nonneg_left (larger hs hx)
    (mul_nonneg h.constant.le (pow_nonneg h.price.le _)))

variable (s : Resolution) (N : ℕ)

theorem difference (ha : 0 ≤ A) (hs : 0 ≤ σ) (hu : 2*(α+σ) < 3) (n : ℕ) :
    |(n.factorial:ℝ)⁻¹ * Moment.diagonal K f n - (n.factorial:ℝ)⁻¹ * masked s N A K f n| ≤
      ((cutoff s N A)^σ * B) * (cost C (α+σ))^n := by
  let a := fun (c : Fin n → Fin 2) x => Moment.density K (fun _ => f) c x -
    mask s N A x * Moment.density K (fun _ => f) c x
  have hα : 2*α < 3 := by linarith only [hu,hs]
  have he : Moment.diagonal K f n - masked s N A K f n = ∑ c, ∫ x, a c x := by
    rw [Moment.diagonal,Moment.mixed,masked,← sum_sub_distrib]
    exact sum_congr rfl fun c _ => (integral_sub (h.integrable hα c) (h.kept s N hα A c)).symm
  rw [← mul_sub,he]
  have hp : 0 ≤ (cutoff s N A)^σ := Real.rpow_nonneg (by unfold cutoff; positivity) _
  refine coefficient (add_nonneg h.exponent hs) hu (mul_nonneg hp h.constant.le)
    h.price.le a ?_
  intro c
  filter_upwards [ae_injective_config n] with x hx
  rw [mul_assoc ((cutoff s N A)^σ) B]
  exact h.discarded s N ha hs c x hx

end Envelope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
