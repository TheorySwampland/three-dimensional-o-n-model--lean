module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Weight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Decompose the special plate integral into time, opposite time
and the first spatial moment, on a common cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open QFTInfra.Foundation
open QFTInfra.CFT (axis)
open Axis.Purity.Insert (Rotation.π)
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open MeasureTheory
open scoped Topology InnerProductSpace

theorem combine {q : ℝ} (hq : 0 < q) {f : Fin 3 → ℂ → ℂ} (hf : ∀ k, Continuous (f k))
    (s : ℝ) :
    (∫ z, plateAt q z • weight (velocity 1) s f z) =
      s^2 • (∫ z, plateAt q z • f 0 z) -
        (∫ z, (plateAt q z * ‖z‖^2) • f 0 z) +
      (2 * Complex.I * s) * (∫ z : ℂ, plateAt q z • (z.re • f 1 z + z.im • f 2 z)) := by
  have h₀ : Integrable (fun z => plateAt q z • f 0 z) :=
    ((plateAt_smooth q).continuous.smul (hf 0)).integrable_of_hasCompactSupport
      (plateAt_compact hq).smul_right
  have h₁ : Integrable (fun z => (plateAt q z * ‖z‖^2) • f 0 z) :=
    (((plateAt_smooth q).continuous.mul (continuous_norm.pow 2)).smul (hf 0))
      |>.integrable_of_hasCompactSupport (plateAt_compact hq).mul_right.smul_right
  have h₂ : Integrable (fun z : ℂ => plateAt q z • (z.re • f 1 z + z.im • f 2 z)) :=
    ((plateAt_smooth q).continuous.smul ((Complex.continuous_re.smul (hf 1)).add
      (Complex.continuous_im.smul (hf 2)))).integrable_of_hasCompactSupport
        (plateAt_compact hq).smul_right
  rw [← integral_smul,← integral_const_mul]
  have ha : Integrable (fun z => s^2 • plateAt q z • f 0 z) := h₀.smul (s^2)
  have hb : Integrable (fun z => s^2 • plateAt q z • f 0 z -
      (plateAt q z * ‖z‖^2) • f 0 z) := ha.sub h₁
  rw [← integral_sub ha h₁,← integral_add hb (h₂.const_mul (2 * Complex.I * s))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [weight_velocity,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
