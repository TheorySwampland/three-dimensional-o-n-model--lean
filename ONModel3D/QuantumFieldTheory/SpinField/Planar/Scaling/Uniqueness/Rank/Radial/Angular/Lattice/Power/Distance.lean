module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Lattice cells introduce a bounded error in a physical separation.
The bound also applies when both points land in the same cell. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice


open Critical Filter Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open NonGaussian (betaChi twoPoint)
variable {ν : Thermal.Bond.State}

namespace Power

theorem separation {n : ℕ} (hn : 0 < n) (x y : Point 2) :
    let a := reciprocal n hn
    (n:ℝ) * radius (x-y) ≤ 2 * (‖tile a x - tile a y‖ + 2) := by
  intro a
  let X := position a (tile a x)
  let Y := position a (tile a y)
  have he : X-Y = position a (tile a x - tile a y) := by
    ext k
    simp [X,Y,position,mul_sub]
  have hx : ‖x-X‖ ≤ a.val := by
    rw [norm_sub_rev]
    exact Stress.Shear.Net.Quadrature.distance a x
  have hy : ‖Y-y‖ ≤ a.val := Stress.Shear.Net.Quadrature.distance a y
  have hd : ‖X-Y‖ = a.val * ‖tile a x - tile a y‖ := by
    rw [he]
    exact norm_sample_site a _
  have hxy : ‖x-y‖ ≤ a.val * (‖tile a x - tile a y‖ + 2) := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub x X y,
      norm_sub_le_norm_sub_add_norm_sub X Y y,hx,hy,hd]
  have hh : radius (x-y) ≤ a.val * (2 * (‖tile a x - tile a y‖ + 2)) := by
    have hl : radius (x-y) ≤ 2 * ‖x-y‖ := Collision.Ring.radius_le_two_norm _
    linarith only [hl,hxy]
  have hi : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hw : (n:ℝ) * a.val = 1 := mul_inv_cancel₀ hi.ne'
  exact (mul_le_mul_of_nonneg_left hh hi.le).trans_eq (by rw [← mul_assoc,hw,one_mul])

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
