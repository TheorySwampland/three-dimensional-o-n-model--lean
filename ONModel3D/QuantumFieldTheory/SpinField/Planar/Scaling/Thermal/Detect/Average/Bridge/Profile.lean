module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Calibration.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Prediction.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Prediction.Lattice

/-! One magnetic calibration up to each radius in the correlation window. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Prediction (Profile)

structure Calibration (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C γ : ℝ) : Prop where
  free : Row β μ
  one : 1 ≤ D
  window : ∀ R : ℕ, (R:ℝ) * Thermal.m β ≤ 1 →
    ∃ G : ℕ → ℝ, Profile G C γ ∧ (∀ t, Dose.arm β (box t) 0 ≤ G t) ∧
      G R = D * Equator.Window.Prediction.magnetic μ R

def Calibrated (D C γ : ℝ) : Prop :=
  ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)), Row β μ → Calibration β μ D C γ

theorem calibration_of_current (ht : Current.BoundedTwist) :
    ∃ D C γ, Calibrated D C γ := by
  obtain ⟨D,C,γ,hD,h⟩ := calibrated ht
  refine ⟨D,C,γ,fun β μ hμ => ⟨hμ,hD,?_⟩⟩
  intro R hm
  obtain ⟨G,hG,ha,he⟩ := h β μ hμ R hm
  exact ⟨G,hG,ha,he R le_rfl⟩

variable {β D C γ : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem Calibrated.base (a : Calibrated D C γ) :
    Calibration betaChi (XY.freeState betaChi) D C γ :=
  a _ _ ⟨⟨half_le_self betaChi_pos.le,le_rfl⟩,rfl⟩

theorem Calibration.constant (a : Calibration β μ D C γ) : 1 ≤ C := by
  obtain ⟨_,h,_,_⟩ := a.window 0 (by simp)
  exact h.one

theorem Calibration.tolerance_pos (a : Calibration β μ D C γ) :
    0 < Profile.tolerance C γ := by
  obtain ⟨_,h,_,_⟩ := a.window 0 (by simp)
  exact h.tolerance_pos

theorem Calibration.upper (a : Calibration β μ D C γ) (r : ℕ)
    (hr : (r:ℝ) * Thermal.m β ≤ 1) : Dose.arm β (box r) 0 ≤ D * Equator.Window.Prediction.magnetic μ r := by
  obtain ⟨_,_,ha,he⟩ := a.window r hr
  exact (ha r).trans_eq he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
