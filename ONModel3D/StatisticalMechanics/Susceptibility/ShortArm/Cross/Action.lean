module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross.Sign
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample.Action
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip.Action

/-! Remove the axial crossing term from the inner action. The external
field itself lies along the perpendicular axis and is left intact. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross

open ExternalField (Profile axial action)
open Resample (put put_in axis_out)
open Cut (cube)

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ}

theorem axial_sum (β : ℝ) (a j : Fin N) (h : ℝ) (haj : a ≠ j) (hi : cube z r ⊆ Λ)
    (σ : Pattern N Λ) (τ : Pattern N (box r)) :
    crossing β a (cube z r) (put hi σ τ) =
      ∑ x : ↥(box r), full β j h z r σ x.val a * (τ x).val a := by
  rw [cube_eq β a hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [put_in, full, axial, ite_eq_right haj, zero_add]
  refine congrArg (· * (τ x).val a) (congrArg (β * ·) (Finset.sum_congr rfl fun y hy => ?_))
  exact axis_out a hi σ τ y (outside hy).2

theorem action_put (β : ℝ) (a j : Fin N) (h : ℝ) (haj : a ≠ j) (hi : cube z r ⊆ Λ)
    {w : Profile N} (hw : ∀ x ∈ cube z r, w x = axial j h x) (σ : Pattern N Λ)
    (τ : Pattern N (box r)) :
    action β Λ w 0 (put hi σ τ) - crossing β a (cube z r) (put hi σ τ) =
      Resample.outside β w z r σ + action β (box r) (profile β a j h z r σ) 0 τ := by
  rw [Resample.action_put β j h hi hw σ τ, axial_sum β a j h haj hi σ τ,
    Flip.strip β a (full β j h z r σ) τ, add_sub_assoc, add_sub_cancel_right]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross
