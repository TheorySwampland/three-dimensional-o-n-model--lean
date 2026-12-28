module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Magnet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Graph

/-! Orthogonal one-point comparisons on a finite tilted circle graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open Twist (graphWeight)
open FixedCenter.Large.Plane (re_points im_points)

variable {Ω : Finset Site} {E : Type} [Fintype E] (x y : E → ↥Ω)
    {J : E → ℝ} {a b : Site → ℝ}

theorem X_eq (J : E → ℝ) (a b : Site → ℝ) (i : ↥Ω) :
    Twist.average (tilt (graphWeight x y J) a b) (fun z => XY.re (z i)) =
      Plane.M x y J (values Ω a) (values Ω b) 0 i := by
  rw [average_tilt]
  simp only [re_points]
  rfl

theorem Y_eq (J : E → ℝ) (a b : Site → ℝ) (i : ↥Ω) :
    Twist.average (tilt (graphWeight x y J) a b) (fun z => XY.im (z i)) =
      Plane.M x y J (values Ω a) (values Ω b) 1 i := by
  rw [average_tilt]
  simp only [im_points]
  rfl

theorem U_eq (J : E → ℝ) (a b : Site → ℝ) (i : ↥Ω) :
    U (graphWeight x y J) (a+b) b i =
      Plane.arrival x y J (values Ω a) (values Ω b) i := by
  simp only [U, Dose.K_eq, Plane.arrival, values]
  rfl

theorem Y_le (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ↥Ω) :
    Twist.average (tilt (graphWeight x y J) a b) (fun z => XY.im (z i)) ≤
      Real.exp (2 * cross (graphWeight x y J) (a+b) a b) * U (graphWeight x y J) (a+b) b i := by
  rw [Y_eq, U_eq, cross_eq]
  exact Plane.arrival_upper x y hJ (values_nonneg ha) (values_nonneg hb) i

theorem le_Y (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ↥Ω) :
    U (graphWeight x y J) (a+b) b i ≤
      Twist.average (tilt (graphWeight x y J) a b) (fun z => XY.im (z i)) := by
  rw [Y_eq, U_eq]
  exact Plane.arrival_lower x y hJ (values_nonneg ha) (values_nonneg hb) i

theorem X_le (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ↥Ω) :
    Twist.average (tilt (graphWeight x y J) a b) (fun z => XY.re (z i)) ≤
      Dose.m (graphWeight x y J) (a+b) i := by
  refine le_trans ?_ (Dose.m_mono x y hJ le_rfl ha (le_add_of_nonneg_right hb) i)
  rw [X_eq, Dose.m_eq]
  have h := Plane.X_anti x y hJ (values_nonneg ha) le_rfl (values_nonneg hb) i
  rw [zero_add] at h
  simp only [Plane.M, Plane.action_zero] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
