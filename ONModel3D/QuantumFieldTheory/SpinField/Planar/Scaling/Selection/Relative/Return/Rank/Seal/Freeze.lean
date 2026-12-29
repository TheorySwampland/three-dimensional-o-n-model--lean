module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Seal.Density

/-! Fill a set with a fixed reference pattern. A test of the
filled configuration only reads the remaining coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Surface (InRegion inRegion_of_gibbs updates_iff)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2
local notation "Law" => ProbabilityMeasure (SpinConfiguration 2)

variable {ν π : Law} {A B D : Finset Site}

def frozen (D : Finset Site) (σ : Ω) := fillRegion D σ (read D XY.aligned)

theorem frozen_cont (D : Finset Site) : Continuous (frozen D) :=
  (continuous_fillRegion D).comp (continuous_id.prodMk continuous_const)

theorem frozen_outside {x : Site} (hx : x ∉ D) (σ : Ω) :
    frozen D σ x = σ x := by simp [frozen,fillRegion,hx]

theorem frozen_read (h : Disjoint A D) (σ : Ω) : read A (frozen D σ) = read A σ :=
  funext fun i => frozen_outside (disjoint_left.mp h i.property) σ

theorem frozen_agree {σ τ : Ω} {S : Finset Site} (ha : A ⊆ S ∪ D)
    (he : ∀ x ∈ S, σ x = τ x) (x : Site) (hx : x ∈ A) :
    frozen D σ x = frozen D τ x := by
  by_cases hd : x ∈ D
  · simp [frozen,fillRegion,hd]
  rw [frozen_outside hd,frozen_outside hd]
  exact he x ((mem_union.mp (ha hx)).resolve_right hd)

theorem frozen_depends {S : Finset Site} {F : Ω → ℝ}
    (hf : DependsOn F (A : Set Site)) (ha : A ⊆ S ∪ D) :
    DependsOn (fun σ => F (frozen D σ)) (S : Set Site) :=
  fun _ _ he => hf (frozen_agree ha he)

def frozenKernel (A D : Finset Site) (σ : Ω) :=
  conditionalDensity betaChi A (frozen D σ) (read A σ)

theorem frozenKernel_cont (A D : Finset Site) : Continuous (frozenKernel A D) :=
  (continuous_conditionalDensity 2 A).comp
    ((continuous_const.prodMk (frozen_cont D)).prodMk (continuous_read A))

theorem frozenKernel_depends (h : neighborhood A ⊆ A ∪ (B ∪ D)) :
    DependsOn (frozenKernel A D) ((A ∪ B : Finset Site) : Set Site) := by
  intro σ τ he
  have ha : read A σ = read A τ := funext fun i => he i.val (mem_union_left _ i.property)
  unfold frozenKernel
  rw [ha]
  refine kernel_local h (frozen_agree (S := A ∪ B) ?_ he) _
  exact union_subset_union subset_union_right (Subset.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
