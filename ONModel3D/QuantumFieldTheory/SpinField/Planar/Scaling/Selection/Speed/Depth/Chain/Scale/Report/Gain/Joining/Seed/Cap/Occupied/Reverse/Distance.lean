module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare squared distances before and after inversion in the cap sphere. All formulas use the original centred coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open QFTInfra.Foundation (Point)
open Matrix
open Stress.Geometry (radius_pos radius_sq)
open UniqueCFT.Kelvin (inv)

variable {x a : Point 2} {r : ℝ}

def turn (r : ℝ) (x : Point 2) := r^2 • inv x

def offset (r : ℝ) (a x : Point 2) :=
  (r^2-QFTInfra.Foundation.radius a^2) • inv (x-a) - a

def image (r : ℝ) (a x : Point 2) := (2/r) • offset r a x

theorem square (u v : Point 2) (s : ℝ) :
    QFTInfra.Foundation.radius (s • u - v)^2 = s^2 * QFTInfra.Foundation.radius u^2 - 2*s*(u ⬝ᵥ v) + QFTInfra.Foundation.radius v^2 := by
  rw [radius_sq,radius_sq,radius_sq]
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm v u]
  ring

theorem difference (x a : Point 2) :
    QFTInfra.Foundation.radius (x-a)^2 = QFTInfra.Foundation.radius x^2 - 2*(x ⬝ᵥ a) + QFTInfra.Foundation.radius a^2 := by
  simpa only [one_smul,one_pow,one_mul,mul_one] using square x a 1

theorem turn_eq (r : ℝ) (x : Point 2) :
    turn r x = (r^2/QFTInfra.Foundation.radius x^2) • x := by
  change r^2 • ((QFTInfra.Foundation.radius x^2)⁻¹ • x) = _
  rw [smul_smul,div_eq_mul_inv]

theorem distance (hx : x ≠ 0) (r : ℝ) (a : Point 2) :
    QFTInfra.Foundation.radius x^2 * QFTInfra.Foundation.radius (turn r x-a)^2 =
      r^4 - 2*r^2*(x ⬝ᵥ a) + QFTInfra.Foundation.radius x^2*QFTInfra.Foundation.radius a^2 := by
  have hp := radius_pos hx
  rw [turn_eq,square]
  field_simp

theorem identity (hx : x ≠ 0) (r : ℝ) (a : Point 2) :
    QFTInfra.Foundation.radius x^2 * QFTInfra.Foundation.radius (turn r x-a)^2 =
      r^2*QFTInfra.Foundation.radius (x-a)^2 - (r^2-QFTInfra.Foundation.radius a^2)*(QFTInfra.Foundation.radius x^2-r^2) := by
  rw [distance hx,difference]
  ring

theorem offset_eq (r : ℝ) (a x : Point 2) :
    offset r a x = ((r^2-QFTInfra.Foundation.radius a^2)/QFTInfra.Foundation.radius (x-a)^2) • (x-a) - a := by
  change (r^2-QFTInfra.Foundation.radius a^2) • ((QFTInfra.Foundation.radius (x-a)^2)⁻¹ • (x-a)) - a = _
  rw [smul_smul,div_eq_mul_inv]

theorem offset_square (hx : x ≠ 0) (ha : x ≠ a) (r : ℝ) :
    QFTInfra.Foundation.radius (offset r a x)^2 = QFTInfra.Foundation.radius x^2 * QFTInfra.Foundation.radius (turn r x-a)^2 / QFTInfra.Foundation.radius (x-a)^2 := by
  have hp := radius_pos (sub_ne_zero.mpr ha)
  rw [offset_eq,square,sub_dotProduct,← radius_sq,distance hx]
  field_simp
  rw [difference]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
