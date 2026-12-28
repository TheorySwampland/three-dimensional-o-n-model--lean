module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Kernel

/-! Reading the punctured-box experiment as an event under the full
bond law. The background spins can have any law in the finite table
identity, in particular the free law with the central cube removed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open NonGaussian (betaChi)
open XY.Current (mem_internal)

variable {A : Finset Site}

theorem local_restrict (B : Set (Arm.BondState A)) :
    Local A (restrict A ⁻¹' B) := by
  refine ⟨measurable_restrict A (Set.to_countable B).measurableSet, fun ω ξ _ he => ?_⟩
  have heq : restrict A ω = restrict A ξ := by
    funext i e
    obtain ⟨hx, hy⟩ := mem_internal.mp e.property
    exact he i _ hx hy
  change restrict A ω ∈ B ↔ restrict A ξ ∈ B
  rw [heq]

theorem critical_mass (μ : ProbabilityMeasure (SpinConfiguration 2)) (ω : Arm.BondState A) :
    (law (fun _ => betaChi) μ).toMeasure.real (restrict A ⁻¹' {ω}) =
      ∫ σ, Arm.kernel ω σ ∂μ.toMeasure := by
  let κ := kernel (fun _ => betaChi)
  have hm := (local_restrict ({ω} : Set (Arm.BondState A))).measurable
  change (μ.toMeasure.bind κ).real _ = _
  rw [measureReal_def, Measure.bind_apply hm κ.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (Arm.kernel_nonneg ω))
      (Arm.continuous_kernel ω).measurable.aestronglyMeasurable]
  refine congrArg ENNReal.toReal (lintegral_congr fun σ => ?_)
  exact (ofReal_measureReal (μ := κ σ) (s := restrict A ⁻¹' {ω})).symm.trans
    (congrArg ENNReal.ofReal (critical σ ω))

/-- The whole four-arm failure probability, with no supremum over
bond assignments or cost from recovering the lost coordinates. -/
theorem failure (t L : ℕ) :
    (law (fun _ => betaChi) (punctured t (4 * L))).toMeasure.real
      (restrict (Arm.window t L) ⁻¹' {ω | Arm.Bad (64 * t) L ω}) = Arm.failure t L := by
  classical
  let A := Arm.window t L
  let S := Finset.univ.filter (Arm.Bad (A := A) (64 * t) L)
  have he : restrict A ⁻¹' {ω | Arm.Bad (64 * t) L ω} =
      ⋃ ω ∈ S, restrict A ⁻¹' {ω} := by
    ext z
    simp [S]
  have hd : Set.PairwiseDisjoint ↑S (fun ω => restrict A ⁻¹' {ω}) := by
    intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun z hx hy => hxy
      ((show restrict A z = x from hx).symm.trans (show restrict A z = y from hy))
  rw [he, measureReal_biUnion_finset hd (fun ω _ => (local_restrict {ω}).measurable)]
  exact Finset.sum_congr rfl fun ω _ => critical_mass _ ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
end
