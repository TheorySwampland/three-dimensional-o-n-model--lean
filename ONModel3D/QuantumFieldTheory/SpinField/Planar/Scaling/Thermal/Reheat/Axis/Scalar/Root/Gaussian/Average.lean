module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMoment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Average

/-! Internal averaging contracts the scalar magnetic (L^p) norm
in any spin-symmetric law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open Stress.Fixed.Construction.Mesh

theorem internal_moment {ν : Grid.Law} (hν : IsSpinSymmetric ν) {p : ℕ}
    (hp : 1 ≤ p) {X : Observable} (hm : Measurable X) (hX : MemLp X p ν.toMeasure) :
    MemLp (internalAverage X) p ν.toMeasure ∧
      lpNorm (internalAverage X) p ν.toMeasure ≤ lpNorm X p ν.toMeasure := by
  let F (g : SpinGroup 2) (σ : SpinConfiguration 2) := X (rotateConfig (spinAction g) σ)
  have hrot (g : SpinGroup 2) : MeasurePreserving (rotateConfig (spinAction g))
      ν.toMeasure ν.toMeasure := hν (spinAction g)
  have hF : Measurable (fun x : SpinGroup 2 × SpinConfiguration 2 => F x.1 x.2) :=
    hm.comp (continuous_group_config 2).measurable
  have hnorm (g : SpinGroup 2) : lpNorm (F g) p ν.toMeasure = lpNorm X p ν.toMeasure :=
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hX.aestronglyMeasurable (hrot g))
  obtain ⟨hj,hj'⟩ := Grid.joint_moment (μ := ν) (π := (uniformGroup 2).toMeasure)
    (F := F) hp lpNorm_nonneg hF
    (fun g => ⟨hX.comp_measurePreserving (hrot g),(hnorm g).le⟩)
  obtain ⟨hm',hh⟩ := Stress.Fixed.Construction.Response.Root.mean_le (μ := ν)
    (F := F) (uniformGroup 2) hp hF hj
  exact ⟨hm',hh.trans hj'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
