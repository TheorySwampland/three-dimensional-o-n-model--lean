module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Triple.Fee
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Track the squared radii in the physical three-dimensional chart. The horizontal pole coordinates live in the time-zero plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple

open Set Metric Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (factor turn)
open Stress.Geometry (interaction_radius radius_sq)

variable {p q w z : ℂ} {r b a : ℝ} {x : Point 2}

theorem lift_sub (p q : ℂ) : planeLift (p-q) = planeLift p-planeLift q := by
  ext i
  fin_cases i <;> simp [planeLift,Complex.sub_re,Complex.sub_im]

theorem lift_affine (p q : ℂ) (a : ℝ) :
    planeLift (p+a • (q-p)) = planeLift p+a • (planeLift q-planeLift p) := by
  ext i
  fin_cases i <;> simp [planeLift]

theorem radial (f g : ℝ) (u v : Point 2) :
    radius (f • u + g • v)^2 = f^2*radius u^2 + f*g*(2*(u ⬝ᵥ v)) + g^2*radius v^2 := by
  simp only [interaction_radius,radius_sq,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm v u]
  ring

theorem first (f : ℝ) (u v : Point 2) :
    radius (f • u-v)^2 = f^2*radius u^2-f*(2*(u ⬝ᵥ v))+radius v^2 := by
  have h := radial f (-1) u v
  rw [neg_one_smul,← sub_eq_add_neg] at h
  exact h.trans (by ring)

theorem second (f g : ℝ) (u v : Point 2) :
    radius (g • (f • u-v)+v)^2 = g^2*radius (f • u-v)^2 +
      g*(f*(2*(u ⬝ᵥ v))-2*radius v^2)+radius v^2 := by
  have h := radial g 1 (f • u-v) v
  rw [one_smul] at h
  refine h.trans ?_
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,interaction_radius v,radius_sq v]
  ring

theorem final (a : ℝ) (u v : Point 2) :
    radius (u-a • v)^2 = radius u^2-a*(2*(u ⬝ᵥ v))+a^2*radius v^2 := by
  have h := radial 1 (-a) u v
  rw [one_smul,neg_smul,← sub_eq_add_neg] at h
  exact h.trans (by ring)

theorem price (p : ℂ) (r : ℝ) (hx : x ∈ future) :
    factor p r x * radius (x - planeLift p)^2 = r^2 :=
  div_mul_cancel₀ _ (sq_pos_of_pos (Disk.centre_pos p hx)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple
end
