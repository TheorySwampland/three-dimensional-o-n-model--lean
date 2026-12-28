module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit.Spin
import Mathlib.Tactic.Linarith

/-! Control the first harmonic by the peak excess over the angle average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge.Twist
open MeasureTheory
open Thermal.Ring (identify harmonic_le_pow)
open Thermal.Ring.Patch (root τ)
open Thermal.Length.Wire

namespace Rotation

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (g : NonGaussian.Bridge.Graph V E) (S T : Finset V)
open Stress.Fixed.Construction.WallGate

private theorem mean_cosine : (∫ z : Circle, XY.re z ∂XY.uniform) = 0 := by
  have he := integral_mul_left_eq_self XY.re (-1) (μ := XY.uniform)
  have h (z : Circle) : XY.re (-1 * z) = -XY.re z := by simp [XY.re]
  simp only [h, integral_neg] at he
  exact neg_eq_self.mp he

private theorem excess {P : Circle → ℝ} (hp : Continuous P) (h : ∀ z, P z ≤ P 1) :
    (Pole.mode P 1).re ≤ P 1 - ∫ z, P z ∂XY.uniform := by
  have hc : Continuous fun z : Circle => (↑(z⁻¹ ^ 1) : ℂ) * (P z : ℂ) := by fun_prop
  have he : (Pole.mode P 1).re = ∫ z : Circle, XY.re z * P z ∂XY.uniform := by
    refine (integral_re (μ := XY.uniform)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans ?_
    simp only [pow_one, Circle.coe_inv_eq_conj, XY.re, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, Complex.conj_re]
  have hi := hp.integrable_of_hasCompactSupport (μ := XY.uniform) (.of_compactSpace _)
  have hj := XY.continuous_re.integrable_of_hasCompactSupport (μ := XY.uniform)
    (.of_compactSpace _)
  have hu (z : Circle) : XY.re z * P z ≤ XY.re z * P 1 + (P 1 - P z) := by
    linarith only [mul_le_mul_of_nonneg_right (Hole.re_interval z).1 (sub_nonneg.mpr (h z))]
  have hd := integral_mono (μ := XY.uniform)
    ((XY.continuous_re.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hj.mul_const (P 1)).add ((integrable_const (P 1)).sub hi)) hu
  rw [he]
  refine hd.trans_eq ?_
  change (∫ z : Circle, XY.re z * P 1 + (P 1 - P z) ∂XY.uniform) = _
  have hs : Integrable (fun z => P 1 - P z) XY.uniform := (integrable_const (P 1)).sub hi
  rw [integral_add (hj.mul_const (P 1)) hs,
    integral_sub (integrable_const (P 1)) hi, integral_mul_const, mean_cosine,
    zero_mul, zero_add, integral_const, probReal_univ, one_smul]

/-- Haar averaging in the auxiliary unit-indexed table is exactly
integration over the relative rotation. -/
theorem wired_mean :
    wiredMass S T (graphWeight g.left g.right g.coupling) (fun _ => ()) 1 =
      ∫ z, Pole.law g S T z ∂XY.uniform := by
  have hW : graphWeight g.left g.right g.coupling =
      XY.angleWeight g.charge g.coupling 1 := graphWeight_eq _ _ _
  have hp := measurePreserving_eval (fun _ : Unit => XY.uniform) ()
  rw [hW, ← hp.map_eq, integral_map hp.aemeasurable
    (Pole.continuous_law g S T).aestronglyMeasurable]
  rfl

theorem mean_formula :
    (∫ z, Pole.law g S T z ∂XY.uniform) =
      XY.partition (identify g (root S T)).charge g.coupling 1 := by
  have h := Pole.mode_eq g S T 0
  simp only [Pole.mode, pow_zero, Circle.coe_one, one_mul,
    integral_complex_ofReal, XY.coefficient_one] at h
  exact Complex.ofReal_injective h

theorem excess_bound (h : ∀ z, Pole.law g S T z ≤ Pole.law g S T 1) :
    τ g S T * (∫ z, Pole.law g S T z ∂XY.uniform) ≤
      Pole.law g S T 1 - ∫ z, Pole.law g S T z ∂XY.uniform := by
  have he := excess (Pole.continuous_law g S T) h
  rw [Pole.mode_eq, pow_one, Complex.ofReal_re] at he
  refine le_trans (le_of_eq ?_) he
  rw [mean_formula, Thermal.Ring.Patch.τ, XY.fourier,
    div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne']
  rfl

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
