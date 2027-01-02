module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail.Exponential

/-! Fix the deletion radius and one common cubic price before the direction of either trial is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Kelvin (anchor)
open Real (exp log)
open scoped Classical

variable {κ : Type}

structure Provision (F : Frame κ) (M : Projection.Registration.Model F)
    (U B : ℝ) (β m K : ℕ) (C : ℝ) : Prop where
  minimum : 2 ≤ K
  depth : 2*(Lens.depth F U + 1) + (β:ℝ)^3 ≤ K
  positive : 1 ≤ C
  initial : ∀ R N n : ℕ, ∀ hn : 0 < n, n ≤ 96*width N →
      ∀ (z : Site) (V : Finset Site) (v : Lens.View F (anchor z N) (Kelvin.size m R N).val),
        ((marked hn N (deleted V z K m R) v U).card : ℝ) ≤ C * Energy.volume R
  terminal :
    let W := scope F U β K m
    ∀ R : ℕ, Occupied.terminal (Trail.endCost M B M.loss ((W*span m)^3 * Energy.volume R)) 1 *
      (exp (Trail.rate F M.loss * log W))^2 ≤ exp (C * Energy.volume R)

theorem provision (F : Frame κ) (M : Projection.Registration.Model F)
    (U B : ℝ) (β m : ℕ) : ∃ K C, Provision F M U B β m K C := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(Lens.depth F U + 1) + (β:ℝ)^3)
  let K := max 2 k
  let W := scope F U β K m
  obtain ⟨A,hA,hi⟩ := marked_count F U K m
  obtain ⟨C,_,ht⟩ := Trail.exponential M B M.loss 1 W ((W*span m)^3)
  refine ⟨K,max A C,le_max_left ..,hk.le.trans (Nat.cast_le.mpr (le_max_right ..)),
    hA.trans (le_max_left ..),?_,?_⟩
  · intro R N n hn hw z V v
    exact (hi R N n hn hw z V v).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  refine fun R => (ht R).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
