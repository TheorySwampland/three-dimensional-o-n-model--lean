module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Coordinate

/-! # Covering the unit cube by minimum-coordinate regions

Every relative coordinate of a point with minimum at i lies in the
unit interval. The upper bound enlarges the minimum interval separately
from these differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

def cube (I : Type) : Set (I → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

variable {I : Type}

theorem mem_cube {x : I → ℝ} : x ∈ cube I ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [cube,Set.mem_pi,Set.mem_univ,forall_true_left]

def region (i : I) : Set (I → ℝ) := {x | x ∈ cube I ∧ ∀ j, x i ≤ x j}

variable [Fintype I]

theorem measurable_cube (I : Type) [Fintype I] : MeasurableSet (cube I) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem volume_cube (I : Type) [Fintype I] : volume (cube I) = 1 := by
  rw [cube,volume_pi,Measure.pi_pi]
  simp [Real.volume_Icc]

theorem measurable_region (i : I) : MeasurableSet (region i) := by
  have he : region i = cube I ∩ ⋂ j : I, {x : I → ℝ | x i ≤ x j} := by
    ext x
    simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  exact (measurable_cube I).inter (MeasurableSet.iInter fun j =>
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))

theorem cover [Nonempty I] : cube I = ⋃ i : I, region i := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    exact ⟨i,hx,fun j => hi j (Finset.mem_univ _)⟩
  · rintro ⟨i,hi⟩
    exact hi.1

theorem preimage_subset [DecidableEq I] (i : I) :
    fill i ⁻¹' region i ⊆ (Set.Icc (0 : ℝ) 1) ×ˢ (cube {j : I // j ≠ i}) := by
  intro p hp
  obtain ⟨hb,hmin⟩ := hp
  have hi := mem_cube.mp hb i
  rw [fill_at] at hi
  refine ⟨hi,mem_cube.mpr fun j => ?_⟩
  have hj := mem_cube.mp hb j.val
  have h := hmin j.val
  rw [fill_at,fill_other _ _ j.property] at h
  rw [fill_other _ _ j.property] at hj
  exact ⟨by linarith, by linarith [hj.2,hi.1]⟩

theorem preserving_cube (I : Type) [Fintype I] :
    MeasurePreserving (fun x : I → unitInterval => fun i => (x i).val)
      volume (volume.restrict (cube I)) := by
  rw [cube,volume_pi,volume_pi,Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ => unitInterval.measurePreserving_subtypeVal)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
