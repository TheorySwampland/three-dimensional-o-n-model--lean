module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram.Evaluate

/-! The true modes and the graph amplitudes use the same denominator.
In the ratio defining a wired harmonic the two boundary normalizations
cancel exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Length.Wire.Pole (coordinates integral_roots)

variable {β : ℝ} {C V : Finset Site}

private theorem integral_roots_real (V : Finset Site)
    {H : (Vertex V → Circle) → ℝ} (hH : Continuous H) :
    (∫ θ, H θ ∂XY.product (Vertex V)) =
      ∫ z, ∫ a, ∫ b, H (coordinates ↥V (z,a,b)) ∂XY.uniform ∂XY.product ↥V ∂XY.uniform := by
  have he := integral_roots (Complex.continuous_ofReal.comp hH)
  simp only [Function.comp_apply, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

theorem root_integral (hβ : 0 ≤ β) (h : Disjoint C V) (σ : SpinConfiguration 2)
    (y : Pattern 2 C) {f : Circle → ℝ} (hf : Continuous f) :
    (∫ θ, f (dipole V θ) *
        XY.angleWeight (graph C V hβ).charge (graph C V hβ).coupling (near C V y * far C V σ) θ
      ∂XY.product (Vertex V)) =
      ∫ z, f z * fiber β C V (turn z σ) y ∂XY.uniform := by
  let g := graph C V hβ
  let W := XY.angleWeight g.charge g.coupling (near C V y * far C V σ)
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hc : Continuous fun θ => f (dipole V θ) * W θ :=
    (hf.comp (map_continuous (dipole V))).mul hw
  rw [integral_roots_real V hc]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [← (XY.points_preserving ↥V).integral_comp (XY.points ↥V).measurableEmbedding]
  simp only [W, g, dipole_eval, weight_eval hβ h, integral_const, probReal_univ, one_smul,
    integral_const_mul, fiber]

theorem test_integral (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint C V) (σ : SpinConfiguration 2)
    (y : Pattern 2 C) {f : Circle → ℝ} (hf : Continuous f) :
    (∫ z, f z * channel β μ (C ∪ V) C (turn z σ) y ∂XY.uniform) =
      (∫ θ, f (dipole V θ) *
        XY.angleWeight (graph C V hβ).charge (graph C V hβ).coupling (near C V y * far C V σ) θ
        ∂XY.product (Vertex V)) / scale β μ (C ∪ V) C σ y := by
  simp_rw [root_integral hβ h σ y hf, channel_fiber β μ h, ← mul_div_assoc, integral_div]

theorem mode_eq (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint C V) (σ : SpinConfiguration 2) (y : Pattern 2 C) (n : ℕ) :
    mode β μ (C ∪ V) C n σ y =
      Gram.cosine (graph C V hβ).charge (graph C V hβ).coupling (near C V y * far C V σ)
        (dipole V ^ n) / scale β μ (C ∪ V) C σ y := by
  have hf : Continuous fun z : Circle => XY.re (z ^ n) :=
    XY.continuous_re.comp (continuous_id.pow n)
  rw [mode, test_integral hβ μ h σ y hf]
  simp only [Gram.cosine, ContinuousMonoidHom.pow_apply]

theorem ground_formula (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint C V) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    ground β μ (C ∪ V) C σ y =
      XY.partition (graph C V hβ).charge (graph C V hβ).coupling (near C V y * far C V σ) /
        scale β μ (C ∪ V) C σ y := by
  rw [ground, mode_eq hβ μ h, pow_zero, Gram.cosine_one]

theorem harmonic_eq (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint C V) (n : ℕ) :
    harmonic β μ (C ∪ V) C n =
      XY.fourier (graph C V hβ).charge (graph C V hβ).coupling (dipole V ^ n) := by
  rw [harmonic, peak, mode_eq hβ μ h, ground_formula hβ μ h, near_aligned, far_aligned,
    one_mul, div_div_div_cancel_right₀ (scale_pos _ _ _ _ _ _).ne']
  rfl

theorem harmonic_nonneg (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    {D : Finset Site} (h : C ⊆ D) (n : ℕ) :
    0 ≤ harmonic β μ D C n := by
  have hd : Disjoint C (D \ C) := Finset.disjoint_sdiff
  have hu : 0 ≤ harmonic β μ (C ∪ (D \ C)) C n := by
    rw [harmonic_eq hβ μ hd]
    exact XY.fourier_nonneg _ (graph _ _ hβ).nonneg _
  simpa only [Finset.union_sdiff_of_subset h] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
