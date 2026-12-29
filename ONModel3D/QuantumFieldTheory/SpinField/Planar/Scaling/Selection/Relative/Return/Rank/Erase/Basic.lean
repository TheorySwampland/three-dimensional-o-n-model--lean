module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded

import Mathlib.MeasureTheory.Integral.Prod

/-! Densities of the finite spin windows and integration over
erased coordinates against the independent reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

local notation "Ω" => SpinConfiguration 2

def density (ν : ProbabilityMeasure Ω) (A : Finset Site) (σ : Ω) : ℝ :=
  windowDensity 2 A (betaChi,ν) (read A σ)

def erase (A : Finset Site) (f : Ω → ℝ) (σ : Ω) : ℝ :=
  ∫ η, f (fillRegion A σ η) ∂reference 2 A

variable {ν : ProbabilityMeasure Ω} {A S : Finset Site} {f : Ω → ℝ}

theorem density_pos (ν : ProbabilityMeasure Ω) (A : Finset Site) (σ : Ω) :
    0 < density ν A σ := windowDensity_pos _ _ _

theorem density_cont (ν : ProbabilityMeasure Ω) (A : Finset Site) : Continuous (density ν A) :=
  (windowDensity 2 A (betaChi,ν)).continuous.comp (continuous_read A)

theorem density_depends (ν : ProbabilityMeasure Ω) (A : Finset Site) :
    DependsOn (density ν A) (A : Set Site) :=
  fun _ _ h => congrArg (windowDensity 2 A (betaChi,ν)) (funext fun i => h i.val i.prop)

theorem density_bounded (ν : ProbabilityMeasure Ω) (A : Finset Site) : Bounded (density ν A) :=
  ⟨(density_cont ν A).measurable,‖windowDensity 2 A (betaChi,ν)‖,fun σ =>
    (Real.norm_eq_abs _).symm.trans_le ((windowDensity 2 A (betaChi,ν)).norm_coe_le_norm (read A σ))⟩

theorem erase_bounded (A : Finset Site) (hf : Bounded f) : Bounded (erase A f) := by
  refine ⟨(hf.meas.comp (continuous_fillRegion A).measurable).stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨C,fun σ => ?_⟩
  simpa [erase,Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := reference 2 A)
      (f := fun η => f (fillRegion A σ η)) (C := C)
      (.of_forall fun η => by simpa only [Real.norm_eq_abs] using hC (fillRegion A σ η)))

theorem erase_depends (A : Finset Site) (h : DependsOn f (S : Set Site)) :
    DependsOn (erase A f) (↑(S \ A) : Set Site) := by
  intro σ τ he
  apply integral_congr_ae
  refine .of_forall fun η => h fun i hi => ?_
  by_cases hia : i ∈ A
  · simp only [fillRegion,dite_eq_left hia]
  · simp only [fillRegion,dite_eq_right hia]
    exact he i (mem_sdiff.mpr ⟨hi,hia⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
