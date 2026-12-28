module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The angular input to the square-root estimate holds for the true
lattice response whenever the first aligned harmonic is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Length.Wire

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D V : Finset Site}

theorem constant_mode (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    Pole.mode (profile β μ D C σ y) 0 = (ground β μ D C σ y : ℂ) := by
  simp only [Pole.mode, pow_zero, Circle.coe_one, one_mul, integral_complex_ofReal,
    profile, ground_eq]

theorem remainder (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (ht : harmonic β μ D C 1 ≤ 1 / 8)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) (u : Circle) :
    |channel β μ D C (turn u σ) y - ground β μ D C σ y -
      2 * (Pole.mode (profile β μ D C σ y) 1 * (u : ℂ)).re| ≤
      4 * ground β μ D C σ y * harmonic β μ D C 2 := by
  rw [mul_assoc 4]
  apply series (continuous_profile β μ D C σ y) (constant_mode _ _ _ _ _ _)
  intro n
  rw [mul_assoc]
  exact (norm_mode_le hβ μ h σ y (n + 2)).trans
    (mul_le_mul_of_nonneg_left (geometric hβ μ h ht n) (ground_pos _ _ _ _ _ _).le)

theorem second_small (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (ht : harmonic β μ D C 1 ≤ 1 / 8) :
    harmonic β μ D C 2 ≤ 1 / 64 :=
  (second_le hβ μ h).trans ((pow_le_pow_left₀ (harmonic_nonneg hβ μ h 1) ht 2).trans_eq
    (by norm_num))

theorem modes (hβ : 0 ≤ β) (hμ : Invariant β μ C) (h : C ⊆ D)
    (ht : 0 < harmonic β μ D C 1) (hu : harmonic β μ D C 1 ≤ 1 / 8) (σ : SpinConfiguration 2) :
    Modes β μ D C σ := by
  refine ⟨ht, by linarith only [hu, second_small hβ μ h hu],
    fun y => real_le hβ μ h σ y 1, fun y => ?_, fun y => (determinant hβ hμ h ht σ y).2⟩
  simpa only [turn_one, Circle.coe_one, mul_one, real_mode] using remainder hβ μ h hu σ y 1

theorem signal_bound (hβ : 0 ≤ β) (hμ : Invariant β μ C)
    (hr : ResamplesWindow β C μ) (h : C ⊆ D)
    (ht : 0 < harmonic β μ D C 1) (σ : SpinConfiguration 2) (i : Fin 2) :
    |signal β μ D C σ i| ≤ 1 := by
  have hk := peak_pos β μ D C
  have hs : ground β μ D C σ (aligned C) ≤ peak β μ D C :=
    (div_le_one hk).mp (fraction_le_one hβ hμ hr h ht σ)
  have hd := mul_pos hk ht
  fin_cases i
  · change |signal β μ D C σ 0| ≤ 1
    rw [hμ.signal_first, abs_div, abs_of_pos hd, div_le_one hd]
    exact (real_le hβ μ h σ (aligned C) 1).trans (mul_le_mul_of_nonneg_right hs ht.le)
  · change |signal β μ D C σ 1| ≤ 1
    rw [hμ.signal_second, abs_div, abs_neg,
      abs_of_pos hd, div_le_one hd]
    exact (imaginary_le hβ μ h σ (aligned C)).trans (mul_le_mul_of_nonneg_right hs ht.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
