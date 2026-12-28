module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Jump.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Jump.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Angular
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! The first log-angle derivative is bounded by four times the
one-band endpoint increment. The constant works for every power
exponent in the interval (0, 1/2]. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {M U : ℝ → ℝ → ℝ → ℝ} {B p s : ℝ}

theorem price_le_jump (h : Sector M U B) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hi : Inner M (law p) B)
    (hm : Measurable (fun w : (ℝ × ℝ) × ℝ => M w.2 w.1.1 w.1.2))
    (hs : Real.exp s < B) (x y : ℝ) :
    p * (M (Real.exp s) x y - mixture M (law p) (Real.exp s) x y) ≤
      4 * Jump.cost U p (Real.exp s) x y :=
  (Jump.price_le h hp hi hm hs x y).trans (Jump.contract h hp hp' hi hs.le x y)

/-- The one-band force estimate can be integrated in both physical
labels without asking for a measurable choice of angular jumps. -/
theorem Label.price_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x y W : Ω → ℝ} {R : ℝ}
    (h : Label M B μ x y R) (hsector : Sector M U B) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hi : Inner M (law p) B) (hs : Real.exp s < B) (t : ℝ)
    (hw : Integrable W μ)
    (hj : ∀ᵐ r ∂μ, Jump.cost U p (Real.exp s) (t + x r) (t + y r) ≤ W r) :
    price M p μ x y t s ≤ 4 * ∫ r, W r ∂μ := by
  let _ := probability hp
  have hb : Real.exp s ∈ Ioc 0 B := ⟨Real.exp_pos s, hs.le⟩
  have hu := h.section_integrable t hb
  have hv : Integrable (fun r => mixture M (law p) (Real.exp s) (t + x r) (t + y r)) μ :=
    (h.joint hp hb t).integral_prod_left
  rw [price, table, raw, raw, ← integral_sub hu hv, ← integral_const_mul,
    ← integral_const_mul (4 : ℝ)]
  apply integral_mono_ae ((hu.sub hv).const_mul p) (hw.const_mul (4 : ℝ))
  filter_upwards [hj] with r hr
  exact (price_le_jump hsector hp hp' hi h.meas hs (t + x r) (t + y r)).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
