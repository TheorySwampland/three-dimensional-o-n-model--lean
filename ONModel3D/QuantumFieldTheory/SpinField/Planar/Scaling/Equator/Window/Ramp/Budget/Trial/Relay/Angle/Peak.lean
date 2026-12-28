module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Marginal
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The orthogonally pinned event has no first harmonic. Its upper
bound controls the excess of the aligned peak by the second harmonic,
and hence the entire wired trial by the first harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D : Finset Site}
open LayerBridge.Twist (quarter coe_quarter)

theorem one_le_peak (hβ : 0 ≤ β) (hi : Invariant β μ C) (hu : InRegion β D μ)
    (h : C ⊆ D) (ht : 0 < harmonic β μ D C 1) :
    1 ≤ peak β μ D C := by
  have hz := integral_mono
    ((continuous_fraction β μ D C).integrable_of_hasCompactSupport
      (μ := μ.toMeasure) (.of_compactSpace _))
    (integrable_const (1 : ℝ)) (fraction_le_one hβ hi (hu _ h).window h ht)
  rw [hi.fraction_average (hu D le_rfl), integral_const, probReal_univ, one_smul] at hz
  exact (div_le_one (peak_pos _ _ _ _)).mp hz

theorem peak_upper (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2)) (h : C ⊆ D)
    (ht : harmonic β μ D C 1 ≤ 1 / 8)
    (hq : channel β μ D C (turn quarter XY.aligned) (aligned C) ≤ 1) :
    peak β μ D C ≤ 2 ∧ peak β μ D C ≤ 1 + 8 * harmonic β μ D C 2 := by
  have he := (abs_le.mp (remainder hβ μ h ht XY.aligned (aligned C) quarter)).1
  rw [coe_quarter, Complex.mul_I_re, aligned_real hβ μ h, neg_zero, mul_zero, sub_zero,
    ← peak] at he
  have hb := mul_le_mul_of_nonneg_left (second_small hβ μ h ht) (peak_pos β μ D C).le
  have hu : peak β μ D C ≤ 2 := by linarith only [he, hq, hb]
  exact ⟨hu, by linarith only [he, hq,
    mul_le_mul_of_nonneg_right hu (harmonic_nonneg hβ μ h 2)]⟩

theorem wire_harmonic (hβ : 0 ≤ β) (hi : Invariant β μ C) (hu : Updates β D μ)
    (h : C ⊆ D) (ht : harmonic β μ D C 1 ≤ 1 / 8)
    (hq : channel β μ D C (turn quarter XY.aligned) (aligned C) ≤ 1)
    (y : Pattern 2 C) (i : Fin 2) :
    |wire β μ D C y i| ≤ 4 * harmonic β μ D C 1 := by
  have hr := harmonic_nonneg hβ μ h 1
  have hb : ground β μ D C XY.aligned y * harmonic β μ D C 1 ≤
      2 * harmonic β μ D C 1 := by
    rcases hr.eq_or_lt with he | hp
    · simp only [← he, mul_zero, le_refl]
    exact mul_le_mul_of_nonneg_right
      ((ground_le_peak hβ hi hu h hp y).trans (peak_upper hβ μ h ht hq).1) hr
  fin_cases i
  · change |wire β μ D C y 0| ≤ _
    rw [wire_first, abs_mul, abs_of_pos two_pos]
    linarith only [(real_le hβ μ h XY.aligned y 1).trans hb]
  · change |wire β μ D C y 1| ≤ _
    rw [wire_second, abs_mul, abs_of_pos two_pos]
    linarith only [(imaginary_le hβ μ h XY.aligned y).trans hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
