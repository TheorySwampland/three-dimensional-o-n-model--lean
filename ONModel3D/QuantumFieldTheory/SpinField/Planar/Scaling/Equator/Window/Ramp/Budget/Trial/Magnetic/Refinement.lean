module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Local

/-! # Returning to the true-spin and Gaussian coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {U : Finset Site} {D : Finset Label} {A : Finset Tag}

theorem inside_old : Inside U (old D) ↔ sites D ⊆ U := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hh := h (.inl j) (mem_old.mpr hj)
    cases j <;> exact hh (mem_singleton_self _)
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hh := h (mem_image_of_mem (Sum.elim id Prod.fst) hj)
    cases j <;> exact singleton_subset_iff.mpr hh

@[simp] theorem inside_truth {P : Finset Site} :
    Inside U (old (truth P)) ↔ P ⊆ U := by rw [inside_old,sites_truth]

theorem inside_fresh : Inside U (fresh A) ↔ ∀ j ∈ A, j.2.1 ⊆ U := by
  constructor
  · exact fun h j hj => h (.inr j) (mem_fresh.mpr hj)
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h j hj

theorem inside_labels : Inside U (labels D A) ↔ sites D ⊆ U ∧ ∀ j ∈ A, j.2.1 ⊆ U := by
  rw [← inside_old,← inside_fresh]
  exact ⟨fun h => ⟨h.mono subset_union_left,h.mono subset_union_right⟩,
    fun h => h.1.union h.2⟩

theorem restrict_old (U : Finset Site) (D : Finset Label) :
    restrict U (old D) = old (Shell.restrict U D) := by
  ext i
  rcases i with i | j
  · rw [restrict,mem_filter,mem_old,mem_old,Shell.restrict,mem_filter]
    refine and_congr_right fun _ => ?_
    cases i <;> exact singleton_subset_iff
  · simp [restrict,old]

@[simp] theorem localH_old (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Label) :
    localH ν X U (old D) = Shell.H ν X U D := by
  rw [localH,restrict_old,H_old,Shell.H]

@[simp] theorem local_cmi_old (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (P D Q : Finset Label) :
    cmi (localH ν X U) (old P) (old D) (old Q) = cmi (Shell.H ν X U) P D Q := by
  simp only [cmi,← old_union,localH_old]

theorem old_disjoint {D E : Finset Label} (h : Disjoint D E) : Disjoint (old D) (old E) := by
  refine disjoint_left.mpr fun i hi he => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact disjoint_left.mp h hj (mem_old.mp he)

theorem disjoint_truth_fresh (P : Finset Site) (A : Finset Tag) :
    Disjoint (old (truth P)) (fresh A) := old_fresh ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
