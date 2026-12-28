module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Harmonic
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment

/-! The two aligned harmonics control all interiors and exteriors.
The first-order bound is on the complex coefficient, so it applies
to either Cartesian component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Length.Wire
open scoped ComplexConjugate

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D V : Finset Site}

theorem peel (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (n : ℕ) :
    harmonic β μ D C (n + 1) ≤ harmonic β μ D C n * harmonic β μ D C 1 := by
  have hd : Disjoint C (D \ C) := Finset.disjoint_sdiff
  have he := Thermal.Ring.harmonic_step (graph C (D \ C) hβ) (some none) none n
  have hu : harmonic β μ (C ∪ (D \ C)) C (n + 1) ≤
      harmonic β μ (C ∪ (D \ C)) C n * harmonic β μ (C ∪ (D \ C)) C 1 := by
    simp only [harmonic_eq hβ μ hd, pow_one]
    exact he
  simpa only [Finset.union_sdiff_of_subset h] using hu

theorem second_le (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) :
    harmonic β μ D C 2 ≤ harmonic β μ D C 1 ^ 2 := by
  rw [sq]
  exact peel hβ μ h 1

theorem geometric (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (ht : harmonic β μ D C 1 ≤ 1 / 8) (n : ℕ) :
    harmonic β μ D C (n + 2) ≤ harmonic β μ D C 2 * (1 / 8 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + 2 = n + 2 + 1 by omega, pow_succ, ← mul_assoc]
    exact (peel hβ μ h _).trans (mul_le_mul ih ht (harmonic_nonneg hβ μ h 1)
      ((harmonic_nonneg hβ μ h _).trans ih))

theorem real_le (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (σ : SpinConfiguration 2) (y : Pattern 2 C) (n : ℕ) :
    |mode β μ D C n σ y| ≤ ground β μ D C σ y * harmonic β μ D C n := by
  rw [← real_mode]
  exact (Complex.abs_re_le_norm _).trans (norm_mode_le hβ μ h σ y n)

theorem imaginary_le (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    |quadrature β μ D C σ y| ≤ ground β μ D C σ y * harmonic β μ D C 1 := by
  rw [← abs_neg, ← imaginary_mode]
  exact (Complex.abs_im_le_norm _).trans (norm_mode_le hβ μ h σ y 1)

theorem aligned_real (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (n : ℕ) :
    (Pole.mode (profile β μ D C XY.aligned (aligned C)) n).im = 0 := by
  apply XY.im_eq_zero_of_norm_le
  refine (norm_mode_le hβ μ h _ _ n).trans_eq ?_
  rw [real_mode, harmonic, ← peak, mul_div_cancel₀ _ (peak_pos _ _ _ _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
