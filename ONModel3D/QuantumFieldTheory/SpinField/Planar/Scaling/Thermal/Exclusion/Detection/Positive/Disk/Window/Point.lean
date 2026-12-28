module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Project

/-! Identify conditional normalization and the finite Haar mean
with the corresponding magnetic fiber inner products. -/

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

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

def point (n : ℕ) (p : Base S) := coord n (paste S (p,(view S p.1).2))

theorem point_replace (p : Base S) (x : Config (Core S)) :
    substitute (coreIn S hn) (point S n p,x) = coord n (paste S (p,x)) := by
  rw [point,← embedding,replace_paste]

theorem home_on (p : Base S) (x : Config (Core S)) :
    home S hn (coord n (paste S (p,x))) = root S p.2 x := by
  change root S (separate S (small hn (coord n (paste S (p,x))))).1
    (separate S (small hn (coord n (paste S (p,x))))).2 = _
  rw [small_coord]
  change root S (view S (paste S (p,x))).1 (view S (paste S (p,x))).2 = _
  rw [view_paste]

theorem home_unit (q : Config (Patch n)) :
    mean (coreIn S hn) (home S hn * home S hn) q = 1 := by
  let τ := Classical.choice (nonempty_of_isProbabilityMeasure vacuum)
  let σ := fillRegion (square n) τ q
  have hq : coord n σ = q := by
    funext i
    change fillRegion (square n) τ q i.val = _
    rw [fillRegion,dite_eq_left i.property]
  rw [← hq]
  have hu := root_norm S (view S σ).1
  have he := congrArg (fun t : ℝ => t^2) hu
  simp only [FixedCenter.Large.Projection.norm_lift_sq,one_pow] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ContinuousMap.mul_apply,← sq]
  exact coreWeight_at S hn σ x

def observable (f : Test (Patch n)) : Observable := f.comp (coord n)

theorem on_plane (f : Test (Patch n)) : DependsOn (observable f) (plane 0) :=
  fun _ _ he => congrArg f (Bin.coord_depends n he)

theorem mean_radial (f g : Test (Patch n)) (p : Base S) :
    mean (coreIn S hn) (f*g) (point S n p) =
      ⟪lift (radial S (observable f) p),lift (radial S (observable g) p)⟫_ℝ := by
  rw [inner_lift]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [point_replace]
  rfl

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
