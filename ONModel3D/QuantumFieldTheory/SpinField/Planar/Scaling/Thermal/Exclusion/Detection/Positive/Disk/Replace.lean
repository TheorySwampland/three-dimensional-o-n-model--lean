module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Gate

/-! Read the rim of a true spin configuration and resample its
interior only. Replacing the same interior twice simply discards
the first replacement. -/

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

def view : C(SpinConfiguration 2,Outer S × Config (Core S)) :=
  ⟨fun σ => separate S (coord h σ),(separate S).continuous.comp (coord h).continuous⟩

def retain : C(SpinConfiguration 2,Base S) :=
  ⟨fun σ => (σ,(view S σ).1),continuous_id.prodMk (view S).continuous.fst⟩

def replace (σ : SpinConfiguration 2) : C(Config (Core S),SpinConfiguration 2) :=
  ⟨fun x => paste S (retain S σ,x),
    (paste S).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem view_paste (p : Base S) (x : Config (Core S)) :
    view S (paste S (p,x)) = (p.2,x) := by
  let y := (separate S).symm (p.2,x)
  have ha : coord h (fillRegion (square h) p.1 y) = y := by
    funext i
    change fillRegion (square h) p.1 y i.val = _
    rw [fillRegion,dite_eq_left i.property]
  change separate S (coord h (fillRegion (square h) p.1 y)) = _
  rw [ha]
  exact (separate S).apply_symm_apply _

theorem replace_paste (p : Base S) (x y : Config (Core S)) :
    replace S (paste S (p,x)) y = paste S (p,y) := by
  change fillRegion (square h) (paste S (p,x))
    ((separate S).symm ((view S (paste S (p,x))).1,y)) = _
  rw [view_paste]
  funext i
  by_cases hi : i ∈ square h <;> simp [paste,fillRegion,hi]

theorem radial_replace (F : Observable) (p : Base S) (x : Config (Core S)) :
    radial S F (retain S (paste S (p,x))) = radial S F p := by
  refine ContinuousMap.ext fun y => congrArg F (replace_paste S p x y)

theorem radial_on_plane {F : Observable} (hf : DependsOn F (plane 0)) :
    DependsOn ((radial S F).comp (retain S)) (plane 0) := by
  intro σ τ he
  refine ContinuousMap.ext fun x => hf fun i hi => ?_
  have hv : view S σ = view S τ := congrArg (separate S) (Bin.coord_depends h he)
  change fillRegion (square h) σ ((separate S).symm ((view S σ).1,x)) i =
    fillRegion (square h) τ ((separate S).symm ((view S τ).1,x)) i
  rw [hv]
  by_cases hm : i ∈ square h <;> simp [fillRegion,hm,he _ hi]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
