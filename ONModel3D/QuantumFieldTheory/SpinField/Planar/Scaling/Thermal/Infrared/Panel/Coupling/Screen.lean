module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Definition

/-! A common intermediate report predicts all tests of the left
panel. Disjoint supports let each pairing use independent noises. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {β X M ε : ℝ} {ν : ProbabilityMeasure Ω} {Y L R : Ramp.Panel}
    {r : ℕ} {d : Ramp.Rate}


open Equator.Window.Ramp
open Panel (triple)
open Panel.Coupling (report read_uses)

theorem by_panel {δ : ℝ} (hν : IsFreeBoundaryState β ν)
    (hlr : Disjoint L.support R.support) (hly : Disjoint L.support Y.support)
    (hry : Disjoint R.support Y.support) (hd : 0 < δ)
    (hc : cmi (Ramp.White.H ν X) L.read Y.read R.read ≤ δ^4/8) :
    ByPanel ν X Y R L δ := by
  intro F hf
  obtain ⟨q,hq,he⟩ := report (Panel.Coupling.panel L) hν (read_disjoint hlr) (read_disjoint hly) hd hc
    (hf.comp ((Ramp.White.measurable_panel L).comp measurable_snd)) (read_uses _ _)
  refine ⟨q,hq,fun Z hz => ?_⟩
  have h := he _ (hz.comp ((Ramp.White.measurable_panel R).comp measurable_snd)) (read_uses _ _)
  simp only [Function.comp_apply] at h
  rw [triple ν X hlr hz hf,triple ν X hry.symm hz hq] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
