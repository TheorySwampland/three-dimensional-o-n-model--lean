module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Triangle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An affine test for the entropy density controls a restricted
part of the prior without normalizing the exceptional event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set

/-- The affine functional dual to the compensated entropy density. -/
def test (a b u : ℝ) := a * u + b * (1 - Real.exp u)

theorem test_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    test a b u ≤ delta a b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (u + Real.log b - Real.log a)) ha.le
  rw [Real.exp_sub, Real.exp_add, Real.exp_log ha, Real.exp_log hb,
    mul_div_cancel₀ _ ha.ne'] at h
  unfold test delta
  linarith only [h]

theorem test_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    test a b (Real.log a - Real.log b) = delta a b := by
  unfold test delta
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb, mul_sub b, mul_div_cancel₀ _ hb.ne']
  ring

theorem delta_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ delta a b := by
  simpa only [test, Real.exp_zero, sub_self, mul_zero, add_zero] using test_le ha hb 0

theorem delta_scale {a b f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (hg : 0 < g) :
    delta (a * f) (b * g) = a * delta f g +
      (a * (Real.log a - Real.log b) * f + (b - a) * g) := by
  unfold delta
  rw [Real.log_mul ha.ne' hf.ne', Real.log_mul hb.ne' hg.ne']
  ring

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {f g : Z → ℝ}

omit [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem continuous_delta (hf : Continuous f) (hg : Continuous g)
    (ha : ∀ z, 0 < f z) (hb : ∀ z, 0 < g z) : Continuous fun z => delta (f z) (g z) :=
  ((hf.mul ((hf.log fun z => (ha z).ne').sub (hg.log fun z => (hb z).ne'))).sub hf).add hg

theorem integral_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ z, 0 < f z) (hq : ∀ z, 0 < g z)
    (h₁ : (∫ z, f z ∂ρ) = 1) (h₂ : (∫ z, g z ∂ρ) = 1) :
    (∫ z, delta (a * f z) (b * g z) ∂ρ) = a * divergence ρ f g + delta a b := by
  have hi {u : Z → ℝ} (hu : Continuous u) : Integrable u ρ :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  have i : Integrable (fun z => a * delta (f z) (g z)) ρ :=
    (hi (continuous_delta hf hg hp hq)).const_mul _
  simp_rw [delta_scale ha hb (hp _) (hq _)]
  rw [integral_add i (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul a,
    integral_const_mul (a * _), integral_const_mul (b - a), h₁, h₂]
  unfold divergence delta
  ring

omit [TopologicalSpace Z] [CompactSpace Z] [BorelSpace Z] [IsFiniteMeasure ρ] in
theorem divergence_nonneg (hf : ∀ z, 0 < f z) (hg : ∀ z, 0 < g z) :
    0 ≤ divergence ρ f g := integral_nonneg fun z => delta_nonneg (hf z) (hg z)

theorem bitCost_nonneg {u w : Fin 2 → ℝ} (hu : ∀ i, |u i| ≤ 1 / 4)
    (hw : ∀ i, |w i| ≤ 1 / 4) : 0 ≤ bitCost u w := by
  have h := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (magnetic_lower hu hw)
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
