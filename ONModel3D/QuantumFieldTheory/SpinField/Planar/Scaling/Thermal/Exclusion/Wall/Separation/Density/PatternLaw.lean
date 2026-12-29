module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Law
public import ONModel3D.StatisticalMechanics.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Use one product reference measure for all finite angular
observations. The reference average outside a set is the same as
restriction to the finite pattern on that set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Equator.Prior.Volume (haar integrable)
open scoped Topology

variable {S J T A B : Finset Site} {X Y Z R : Reading} {ε : ℝ}

open LayerBridge.Exterior (read continuous_read)
open Equator.Prior.Volume (reference_eq)

def density (A : Finset Site) (σ : Spin) :=
  windowDensity 2 A (betaChi,freeState betaChi) (read A σ)

theorem positive (A : Finset Site) (σ : Spin) : 0 < density A σ :=
  windowDensity_pos _ _ _

theorem continuous (A : Finset Site) : Continuous (density A) :=
  (windowDensity 2 A (betaChi,freeState betaChi)).continuous.comp (continuous_read _)

theorem local_density (A : Finset Site) : DependsOn (density A) (A : Set Site) := by
  intro σ τ h
  exact congrArg (windowDensity 2 A (betaChi,freeState betaChi))
    (show read A σ = read A τ from funext fun i => h i.val i.property)

theorem integral_density (hm : Measurable X) (hd : DependsOn X (A : Set Site)) :
    (∫ σ, X σ ∂vacuum) = ∫ σ, density A σ * X σ ∂haar := by
  let F := X ∘ fillRegion A PhaseDiagram.XY.aligned
  have hf : Measurable F := hm.comp (continuous_fill _ _).measurable
  have he (σ : Spin) : F (read A σ) = X σ := by
    refine hd fun x hx => ?_
    simp only [fillRegion,dite_eq_left (show x ∈ A from hx)]
    rfl
  have h := integral_window (resamplesWindow_of_gibbs (free_isGibbs free_at_chi) A) hf
  change (∫ σ, F (read A σ) ∂vacuum) = _ at h
  rw [← reference_eq,integral_map (continuous_read A).measurable.aemeasurable
    (hf.fun_mul (windowDensity 2 A (betaChi,freeState betaChi)).continuous.measurable).aestronglyMeasurable]
    at h
  simp_rw [he] at h
  refine h.trans (integral_congr_ae (.of_forall fun _ => mul_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
