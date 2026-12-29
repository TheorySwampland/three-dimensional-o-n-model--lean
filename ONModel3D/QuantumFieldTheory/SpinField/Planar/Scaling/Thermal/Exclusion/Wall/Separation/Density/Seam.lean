module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.LocalStep

/-! Delete a small part of a separating layer by drawing it from the
vacuum conditional on the retained sites in a neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {X Y Z G H : Reading} {D A B : Set Site} {T : Finset Site} {C ε : ℝ}

variable {I : Finset Site}

variable {S J : Set Site}

/-- Only angular data in the patch, the local conditioning set, and
the rim may enter this total variation test. -/
def Defect (S J T : Set Site) (ε : ℝ) : Prop :=
  ∀ X : Reading, Valid X → DependsOn X (S ∪ J ∪ T) →
    |(∫ σ, X σ ∂vacuum) - ∫ σ, average Sᶜ J X σ ∂vacuum| ≤ ε

theorem seam (hs : S ⊆ I) (hj : J ⊆ I) (he : Defect S J (rim I) ε) :
    LocalStep I (S ∪ J ∪ rim I) (average Sᶜ J) ε where
  valid _ hx := average_valid _ _ hx
  scope _ hd := (average_scope _ _ hd).mono
    (Set.union_subset Set.inter_subset_left (Set.subset_union_right.trans Set.subset_union_left))
  compare X hx hd U hu hU := by
    have hU' : DependsOn U Sᶜ := hU.mono ((rim_out I).trans (Set.compl_subset_compl.mpr hs))
    have hu' : DependsOn U (S ∪ J ∪ rim I) := hU.mono Set.subset_union_right
    have h := he _ (hu.mul hx) (fun _ _ h => congrArg₂ (· * ·) (hu' h) (hd h))
    simp_rw [average_factor J X hU'] at h
    simp_rw [mul_comm (U _)] at h
    exact h
  exchange K hk Y X hy hY hx := by
    have hu : DependsOn X Set.univ := fun _ _ h =>
      congrArg X (funext fun x => h x (Set.mem_univ x))
    have h₁ : Set.univ ⊆ collar I ∪ Sᶜ := by
      intro x _
      by_cases h : x ∈ S
      · exact .inl (.inl (hs h))
      exact .inr h
    have h₂ : DependsOn Y Sᶜ := hY.mono (Set.compl_subset_compl.mpr hs)
    have h₃ : K ⊆ Sᶜ := (hk.trans (rim_out I)).trans (Set.compl_subset_compl.mpr hs)
    have hv : Valid (1 : Reading) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
    funext σ
    have h := tilt_commute hx hy hv hu h₁ h₂ (fun _ _ _ => rfl) h₃
      (hj.trans Set.subset_union_left) σ
    rw [tilt_plain,tilt_plain] at h
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
