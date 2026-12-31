module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample.Region
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross.Definition
import Mathlib.Tactic.Ring

/-! The inside action after resampling. Every crossing bond has become
a linear field at the translated inner endpoint. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample

open Cut (cube)
open ShortArm.Flag (axis)
open ExternalField (Profile action axial)
open Directional (adjacent)

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ}

theorem source_inside (β : ℝ) (j : Fin N) (h : ℝ) (hi : cube z r ⊆ Λ)
    {w : Profile N} (hw : ∀ x ∈ cube z r, w x = axial j h x) (σ : Pattern N Λ)
    (τ : Pattern N (box r)) :
    (∑ x ∈ cube z r, sourceAt w (put hi σ τ) x) +
      β * (∑ x ∈ cube z r, ∑ y ∈ adjacent x ∩ (Λ \ cube z r), pair (put hi σ τ) x y) =
      ∑ x ∈ box r, sourceAt (Cross.full β j h z r σ) τ x := by
  rw [sum_cube, sum_cube, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hu : z+x ∈ cube z r := Finset.mem_image_of_mem _ hx
  simp only [sourceAt, hw _ hu, Cross.full, Cross.neighbors, axial, axis_in _ hi σ τ x hx,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  refine congrArg (_ + ·) (congrArg (β * ·) ?_)
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have ho := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [axis_in _ hi σ τ x hx, axis_out _ hi σ τ y ho, mul_comm]

theorem action_put (β : ℝ) (j : Fin N) (h : ℝ) (hi : cube z r ⊆ Λ)
    {w : Profile N} (hw : ∀ x ∈ cube z r, w x = axial j h x) (σ : Pattern N Λ)
    (τ : Pattern N (box r)) :
    action β Λ w 0 (put hi σ τ) =
      outside β w z r σ + action β (box r) (Cross.full β j h z r σ) 0 τ := by
  rw [action_region, region_split β w hi, region_out, action_region, region, region, sum_inside,
    ← source_inside β j h hi hw]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample
