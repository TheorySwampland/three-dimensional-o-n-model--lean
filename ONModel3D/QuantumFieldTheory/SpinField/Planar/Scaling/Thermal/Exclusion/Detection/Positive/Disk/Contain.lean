module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mean

/-! Reading a larger square after redrawing the core agrees
exactly with substitution at the corresponding embedded sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

variable {n : ℕ} (hn : h ≤ n)

theorem square_mono (hn : h ≤ n) : square h ⊆ square n := by
  intro i hi
  obtain ⟨hb,hs⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨?_,hs⟩
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc] at hb ⊢
  intro k
  specialize hb k
  omega

def grow : Patch h ↪ Patch n :=
  ⟨fun i => ⟨i.val,square_mono hn i.property⟩,fun _ _ he => Subtype.ext (congrArg (fun y : Patch n => y.val) he)⟩

def coreIn : Core S ↪ Patch n :=
  ⟨fun i => grow hn i.val,fun _ _ he => Subtype.ext ((grow hn).injective he)⟩

def small : C(Config (Patch n),Config (Patch h)) :=
  ⟨fun x i => x (grow hn i),continuous_pi fun i => continuous_apply (grow hn i)⟩

theorem small_coord (σ : SpinConfiguration 2) : small hn (coord n σ) = coord h σ := rfl

theorem view_replace (σ : SpinConfiguration 2) (x : Config (Core S)) :
    view S (replace S σ x) = ((view S σ).1,x) :=
  view_paste S (retain S σ) x

theorem embedding (σ : SpinConfiguration 2) (x : Config (Core S)) :
    coord n (replace S σ x) = substitute (coreIn S hn) (coord n σ,x) := by
  funext i
  change _ = PhaseDiagram.overwrite (coreIn S hn) (coord n σ) x i
  by_cases hi : i ∈ Set.range (coreIn S hn)
  · obtain ⟨k,rfl⟩ := hi
    rw [overwrite_at]
    exact congrArg (fun q => q.2 k) (view_replace S σ x)
  rw [overwrite_outside _ _ _ hi]
  by_cases hj : i.val ∈ square h
  · have hs : S ⟨i.val,hj⟩ := by
      by_contra hu
      exact hi ⟨⟨⟨i.val,hj⟩,hu⟩,rfl⟩
    let a : Split.Rim S := ⟨⟨i.val,hj⟩,hs⟩
    exact congrArg (fun q => q.1 a) (view_replace S σ x)
  change fillRegion (square h) σ _ i.val = σ i.val
  rw [fillRegion,dite_eq_right hj]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
