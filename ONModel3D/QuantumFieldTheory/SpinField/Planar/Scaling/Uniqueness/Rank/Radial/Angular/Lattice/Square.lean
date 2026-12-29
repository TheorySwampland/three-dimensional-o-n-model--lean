module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Square.Finite
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Weak convergence of the independent product laws transfers the
square inequality to every free state and every continuous reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral

open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {ν : Thermal.Bond.State}

theorem continuous_average (F : Replica.Reading Site) :
    Continuous (fun ν => average ν F) := by
  let G : C(SpinConfiguration 2 × SpinConfiguration 2,ℝ) :=
    F.comp ⟨Prod.map (XY.points Site) (XY.points Site),
      (XY.points Site).continuous.prodMap (XY.points Site).continuous⟩
  exact (ProbabilityMeasure.continuous_integral_continuousMap G).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

theorem square (hν : IsFreeBoundaryState betaChi ν) {F : Replica.Reading Site}
    (hf : Replica.Square F) : 0 ≤ average ν F := by
  rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
  have ht := XY.tendsto_freeLaw betaChi_pos.le eventually_subset_box
  exact ge_of_tendsto (((continuous_average F).tendsto _).comp ht)
    (Eventually.of_forall fun n => finite_nonneg betaChi_pos.le (box n) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
