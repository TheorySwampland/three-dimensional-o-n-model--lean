module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Template
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! The Cartesian contraction of the trial harmonics is the real part
of the complex product. Inversion of the inner angle accounts for the
minus sign on the imaginary coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian.Residence (re_point)
open NonGaussian.Harmonic.Magnetic (im_point)

variable {β : ℝ} {C D V : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration 2)}

/-- The imaginary part of the first outer Fourier mode. -/
def quadrature (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) : ℝ :=
  ∫ z, XY.im z * channel β μ D C (turn z σ) y ∂XY.uniform

theorem quadrature_eq (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint C V) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    quadrature β μ (C ∪ V) C σ y =
      Gram.sine (graph C V hβ).charge (graph C V hβ).coupling (near C V y * far C V σ)
        (dipole V) / scale β μ (C ∪ V) C σ y :=
  test_integral hβ μ h σ y XY.continuous_im

theorem turn_aligned (u : Spin 2) : turn (XY.point u) XY.aligned = fun _ => u := by
  funext x
  simp [turn, XY.aligned]

theorem wire_first (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (y : Pattern 2 C) :
    wire β μ D C y 0 = 2 * mode β μ D C 1 XY.aligned y := by
  rw [wire, mode, ← XY.point_preserving.integral_comp XY.point.measurableEmbedding]
  simp only [pow_one, re_point, turn_aligned]
  rfl

theorem wire_second (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (y : Pattern 2 C) :
    wire β μ D C y 1 = 2 * quadrature β μ D C XY.aligned y := by
  rw [wire, quadrature, ← XY.point_preserving.integral_comp XY.point.measurableEmbedding]
  simp only [im_point, turn_aligned]
  rfl

theorem Invariant.signal_first (h : Invariant β μ C) (D : Finset Site)
    (σ : SpinConfiguration 2) :
    signal β μ D C σ 0 = mode β μ D C 1 σ (aligned C) /
      (peak β μ D C * harmonic β μ D C 1) := by
  have he := integral_inv_eq_self
    (fun z => XY.re z * channel β μ D C (turn z σ) (aligned C)) XY.uniform
  rw [← XY.point_preserving.integral_comp XY.point.measurableEmbedding] at he
  have he' (z : Circle) : XY.re z⁻¹ = XY.re z := by simp [XY.re]
  simp only [he', re_point] at he
  simp only [signal, h.constant, mode, pow_one]
  exact congrArg (· / (peak β μ D C * harmonic β μ D C 1)) he

theorem Invariant.signal_second (h : Invariant β μ C) (D : Finset Site)
    (σ : SpinConfiguration 2) :
    signal β μ D C σ 1 = -quadrature β μ D C σ (aligned C) /
      (peak β μ D C * harmonic β μ D C 1) := by
  have he := integral_inv_eq_self
    (fun z => XY.im z * channel β μ D C (turn z σ) (aligned C)) XY.uniform
  rw [← XY.point_preserving.integral_comp XY.point.measurableEmbedding] at he
  have he' (z : Circle) : XY.im z⁻¹ = -XY.im z := by simp [XY.im]
  simp only [he', im_point, neg_mul, integral_neg] at he
  simp only [signal, h.constant, quadrature, ← he, neg_neg]
  rfl

theorem Invariant.principal (h : Invariant β μ C) (D : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    model β μ D C (signal β μ D C σ) y - 1 =
      2 * (mode β μ D C 1 XY.aligned y * mode β μ D C 1 σ (aligned C) -
        quadrature β μ D C XY.aligned y * quadrature β μ D C σ (aligned C)) /
          (peak β μ D C * harmonic β μ D C 1) := by
  rw [model, add_sub_cancel_left, Fin.sum_univ_two, wire_first, wire_second, h.signal_first,
    h.signal_second]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
