module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparing the angle of two boxes through their common exterior.
Fix the angle minimizing the joint density and turn both readings.
The two first differences cancel at this minimum, leaving the
product of the individual oscillations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation

open MeasureTheory StatisticalMechanics PhaseDiagram
open Relay Relay.Angle

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D S T : Finset Site}

variable {F G : Circle → SpinConfiguration 2 → ℝ} {a b : ℝ}

def price (μ : ProbabilityMeasure (SpinConfiguration 2)) (F G : Circle → SpinConfiguration 2 → ℝ)
    (x y : Circle) : ℝ := ∫ σ, F x σ * G y σ ∂μ.toMeasure

def Oscillates (F : Circle → SpinConfiguration 2 → ℝ) (a : ℝ) : Prop :=
  (∀ x, Continuous (F x)) ∧ (∀ x σ, 0 ≤ F x σ) ∧
    ∀ x y σ, |F x σ - F y σ| ≤ 16 * F y σ * a

theorem price_nonneg (hf : Oscillates F a) (hg : Oscillates G b) (x y : Circle) :
    0 ≤ price μ F G x y :=
  integral_nonneg fun σ => mul_nonneg (hf.2.1 x σ) (hg.2.1 y σ)

theorem mixed (hf : Oscillates F a) (hg : Oscillates G b) (x y z : Circle) :
    price μ F G 1 z - price μ F G 1 y - (price μ F G x z - price μ F G x y) ≤
      256 * a * b * price μ F G 1 y := by
  have hi (u v : Circle) : Integrable (fun σ => F u σ * G v σ) μ.toMeasure :=
    ((hf.1 u).mul (hg.1 v)).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold price
  erw [← integral_sub (hi 1 z) (hi 1 y), ← integral_sub (hi x z) (hi x y),
    ← integral_sub ((hi 1 z).sub (hi 1 y)) ((hi x z).sub (hi x y)), ← integral_const_mul]
  refine integral_mono (((hi 1 z).sub (hi 1 y)).sub ((hi x z).sub (hi x y)))
    ((hi 1 y).const_mul _) fun σ => ?_
  have hc := mul_le_mul (hf.2.2 x 1 σ) (hg.2.2 z y σ) (abs_nonneg _)
    ((abs_nonneg _).trans (hf.2.2 x 1 σ))
  rw [abs_sub_comm (F x σ), ← abs_mul] at hc
  simp only [Pi.sub_apply]
  linarith only [(le_abs_self _).trans hc]

theorem pair (hf : Oscillates F a) (hg : Oscillates G b)
    (hc : Continuous (price μ F G 1))
    (hi : ∀ x y, price μ F G x y = price μ F G 1 (y / x)) (z : Circle) :
    price μ F G 1 z ≤ Real.exp (256 * a * b) * price μ F G 1 1 := by
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hr (w : Circle) : price μ F G 1 u ≤ price μ F G 1 w :=
    hu (Set.mem_univ w)
  have he := mixed (μ := μ) hf hg (z / u) u z
  rw [hi (z / u) z, hi (z / u) u, div_div_cancel] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr 1) (Real.exp_pos (256 * a * b)).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
    (price_nonneg hf hg 1 u))
  linarith only [he, hr (u / (z / u))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation
end
