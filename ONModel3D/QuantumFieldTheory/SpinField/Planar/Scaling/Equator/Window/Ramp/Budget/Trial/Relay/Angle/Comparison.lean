module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Angle
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power

/-! Fixed-angle comparison of all complex Fourier coefficients to
the aligned harmonics. The reference density is the same on both
sides of the inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Length.Wire
open scoped ComplexConjugate

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D V : Finset Site}

def profile (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) (z : Circle) : ℝ :=
  channel β μ D C (turn z σ) y

theorem continuous_profile (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    Continuous (profile β μ D C σ y) :=
  (LayerBridge.Exterior.continuous_ratio β D C μ).comp
    ((continuous_turn.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)

private theorem compare_test (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint C V) (σ : SpinConfiguration 2) (y : Pattern 2 C) (n : ℕ) (u : Circle) :
    (∫ z : Circle, XY.re (z ^ n * u) * profile β μ (C ∪ V) C σ y z ∂XY.uniform) ≤
      ground β μ (C ∪ V) C σ y * harmonic β μ (C ∪ V) C n := by
  have hf : Continuous fun z : Circle => XY.re (z ^ n * u) :=
    XY.continuous_re.comp ((continuous_id.pow n).mul continuous_const)
  simp only [profile]
  rw [test_integral hβ μ h σ y hf, ground_formula hβ μ h,
    harmonic_eq hβ μ h, XY.fourier_eq, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (scale_pos _ _ _ _ _ _).le
  rw [mul_comm (XY.partition _ _ _), ← div_le_iff₀ (XY.partition_pos _ _ _)]
  have ht := XY.comparison (graph C V hβ).charge (graph C V hβ).nonneg (fun _ => le_rfl)
    (near C V y * far C V σ) (dipole V ^ n) u
  simpa only [XY.angleAverage, XY.realTest, ContinuousMap.coe_mk,
    ContinuousMonoidHom.pow_apply] using ht

theorem conjugate_mode (P : Circle → ℝ) (n : ℕ) :
    conj (Pole.mode P n) = ∫ z : Circle, (↑(z ^ n) : ℂ) * (P z : ℂ) ∂XY.uniform := by
  simp only [Pole.mode, ← integral_conj, map_mul, Complex.conj_ofReal, inv_pow,
    Circle.coe_inv_eq_conj, starRingEnd_self_apply]

private theorem real_test {P : Circle → ℝ} (hP : Continuous P) (n : ℕ) (u : Circle) :
    (conj (Pole.mode P n) * (u : ℂ)).re =
      ∫ z : Circle, XY.re (z ^ n * u) * P z ∂XY.uniform := by
  have hc : Continuous fun z : Circle => (↑(z ^ n) : ℂ) * (P z : ℂ) * (u : ℂ) := by
    fun_prop
  rw [conjugate_mode, ← integral_mul_const]
  refine (integral_re (μ := XY.uniform)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans ?_
  change (∫ z, ((↑(z ^ n) : ℂ) * (P z : ℂ) * (u : ℂ)).re ∂XY.uniform) = _
  simp only [XY.re, Circle.coe_mul, mul_right_comm _ (↑(P _) : ℂ) (↑u : ℂ), Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem norm_mode_le (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (σ : SpinConfiguration 2) (y : Pattern 2 C) (n : ℕ) :
    ‖Pole.mode (profile β μ D C σ y) n‖ ≤
      ground β μ D C σ y * harmonic β μ D C n := by
  obtain ⟨u,hu⟩ := XY.exists_align (conj (Pole.mode (profile β μ D C σ y) n))
  rw [Complex.norm_conj] at hu
  have he := real_test (continuous_profile β μ D C σ y) n u
  rw [hu, Complex.ofReal_re] at he
  rw [he]
  have hd : Disjoint C (D \ C) := Finset.disjoint_sdiff
  simpa only [Finset.union_sdiff_of_subset h] using compare_test hβ μ hd σ y n u

theorem real_mode (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) (n : ℕ) :
    (Pole.mode (profile β μ D C σ y) n).re = mode β μ D C n σ y := by
  simpa only [Circle.coe_one, mul_one, Complex.conj_re, mode, profile] using
    real_test (continuous_profile β μ D C σ y) n 1

theorem imaginary_mode (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    (Pole.mode (profile β μ D C σ y) 1).im = -quadrature β μ D C σ y := by
  have hp := continuous_profile β μ D C σ y
  have hc : Continuous fun z : Circle => (z : ℂ) * (profile β μ D C σ y z : ℂ) := by
    fun_prop
  rw [← neg_inj, ← Complex.conj_im, conjugate_mode, neg_neg]
  simp only [pow_one]
  refine (integral_im (μ := XY.uniform)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans ?_
  change (∫ z : Circle, ((z : ℂ) * (profile β μ D C σ y z : ℂ)).im ∂XY.uniform) = _
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
