module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Power
import Mathlib.Tactic.Positivity

/-! # Adding one independent pair to a signed polynomial -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

theorem affine_bound (r : ℕ) (a b c : ℝ) :
    (∫⁻ z, ENNReal.ofReal (affine a b c z ^ 2) ^ (2 ^ r) ∂fair) ≤
      ENNReal.ofReal (a ^ 2 + price r * (b ^ 2 + c ^ 2)) ^ (2 ^ r) := by
  have hp := price_pos r
  have ht := ENNReal.ofReal_le_ofReal (pair r a b c)
  rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun _ => pow_nonneg (sq_nonneg _) _)] at ht
  simp only [ENNReal.ofReal_pow (sq_nonneg _)] at ht
  rw [← ENNReal.ofReal_pow (by positivity)]
  exact ht

theorem fresh {r : ℕ} {f g t u : Draw → ℝ} {a b c : ℝ} {j : Tag} (hf : Measurable f)
    (h : ∀ y z, f (Function.update y j z) = affine (g y) (t y) (u y) z)
    (hg : Power r (fun y => g y ^ 2) a)
    (ht : Power r (fun y => t y ^ 2) b)
    (hu : Power r (fun y => u y ^ 2) c) :
    Power r (fun y => f y ^ 2) (a + price r * (b + c)) := by
  have hp := hg.add ((ht.add hu).scale (price_pos r).le)
  have hm : Measurable fun y => ENNReal.ofReal (f y ^ 2) ^ (2 ^ r) :=
    (hf.pow_const _).ennreal_ofReal.pow_const _
  refine ⟨hf.pow_const _,fun _ => sq_nonneg _,hp.pos,?_⟩
  have hr := White.refresh fair j
  have hn : Measurable fun w : Draw × Relay.Bit =>
      ENNReal.ofReal (f (Function.update w.1 j w.2) ^ 2) ^ (2 ^ r) := hm.comp hr.measurable
  rw [← hr.lintegral_comp hm,lintegral_prod _ hn.aemeasurable]
  apply le_trans _ hp.bound
  refine lintegral_mono fun y => ?_
  simp only [h]
  exact affine_bound ..

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
