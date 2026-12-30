module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Overlap.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification
import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered

/-! The magnetic envelope is constant beyond the last controlled radius.
Monotonicity of the aligned arm extends the same bound to every larger cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

theorem calibrated (ht : Current.BoundedTwist) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)),
      Row β ν → ∀ R : ℕ, (R:ℝ) * Thermal.m β ≤ 1 →
        ∃ G : ℕ → ℝ, Equator.Window.Prediction.Profile G C γ ∧
          (∀ t, Dose.arm β (box t) 0 ≤ G t) ∧
          ∀ t ≤ R, G t = D * Equator.Window.Prediction.magnetic ν t := by
  obtain ⟨η,hη,c,hc,B,_,hg⟩ := Length.Remote.growth ht
  obtain ⟨D,C,γ,hD,_,_,_,he⟩ := Overlap.arm_profile ht hη hc hg
  refine ⟨D,C,γ,hD,?_⟩
  intro β ν hν R hR
  obtain ⟨hG,ha⟩ := he β ν hν R hR
  refine ⟨_,hG,fun t => ?_,fun t htR => ?_⟩
  · have hs := LayerBridge.Surface.box_mono (min_le_left t R)
    have h₀ : (0 : Site) ∈ box (min t R) := Critical.mem_box_norm.mpr (by simp)
    refine (Dose.arm_antitone hν.pos.le hs h₀).trans ?_
    simpa only [min_assoc,min_self] using ha (min t R) (min_le_right ..)
  · rw [min_eq_left htR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
