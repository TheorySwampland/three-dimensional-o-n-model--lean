module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Bearing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The moving band is contained in a thin radial annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase

open Set Metric Real
open Bow.Fan (Chart)
open scoped ComplexConjugate RealInnerProductSpace

variable {g : Chart} {r a b j φ χ u : ℝ} {z : ℂ}

def inBand (g : Chart) (r b : ℝ) (z : ℂ) := |level g r z| ≤ 2*b*|ordinate g r z|

theorem local_norm (v : Sites g r) (z : ℂ) : ‖localPoint g r z‖ = dist z (g.center r) := by
  rw [localPoint,norm_mul,Complex.norm_conj,ray_unit v.pos v.start,mul_one,dist_eq_norm]

theorem radius (v : Sites g r) (hb : 0 < b) (hz : inBand g r b z) :
    |dist z (g.center r) - g.radius r| ≤ 2*b := by
  have hh : |ordinate g r z| ≤ dist z (g.center r) := by
    rw [ordinate_eq,← local_norm v z]
    exact Complex.abs_im_le_norm _
  have hp : 0 < dist z (g.center r) + g.radius r := add_pos_of_nonneg_of_pos dist_nonneg v.pos
  rw [inBand,level,sq_sub_sq,abs_mul,abs_of_pos hp] at hz
  rw [← mul_le_mul_iff_left₀ hp,mul_comm |dist z (g.center r) - g.radius r|]
  exact hz.trans (mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_right v.pos.le))
    (by positivity))

theorem radial_range (v : Sites g r) (hb : b ∈ Ioc (0:ℝ) (1/10^6)) (hz : inBand g r b z) :
    dist z (g.center r) ∈ Ioc (0:ℝ) 1 := by
  have hh := abs_le.mp (radius v hb.1 hz)
  constructor <;> linarith only [hh.1,hh.2,v.size.1,v.size.2,hb.2]

theorem size_range (v : Sites g r) (j : ℝ) : size g r j ∈ Icc (g.radius r) (g.radius r+|j|) := by
  have hp := v.pos
  rw [size,mem_Icc,Real.le_sqrt' hp,Real.sqrt_le_iff]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _),by positivity,?_⟩
  rw [add_sq,sq_abs]
  linarith only [mul_nonneg hp.le (abs_nonneg j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase
end
