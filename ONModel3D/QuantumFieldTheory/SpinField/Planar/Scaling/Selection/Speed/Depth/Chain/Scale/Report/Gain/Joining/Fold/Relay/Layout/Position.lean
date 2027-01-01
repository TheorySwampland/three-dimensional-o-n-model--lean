module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare an original-lattice template to the corresponding blocked
letter positions. A one-block discrepancy in the inverse mesh costs at
most six blocks at every point of the book. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Stress (position)
open QFTInfra.Foundation (Point radius)

private def coord := position (⟨1,one_pos⟩ : Spacing)

private theorem coord_dist (x y : Site) : dist (coord x) (coord y) = dist x y := by
  rw [coord,TreeJet.Layout.position_dist,dist_eq_norm x y,one_mul]

private theorem coord_center (L : ℕ) (x : Site) :
    coord (center 0 L x) = (width L:ℝ) • coord x := by
  funext i
  simp only [coord,position,center,zero_add,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,
    Int.cast_mul,Int.cast_natCast,Pi.smul_apply,smul_eq_mul,one_mul]

private theorem coord_cell (a : Spacing) (x : Point 2) :
    dist (coord (Collision.cell a x)) (a.val⁻¹ • x) ≤ 1 := by
  have he (u : Site) : coord u = a.val⁻¹ • position a u := by
    funext i
    simp only [coord,position,Pi.smul_apply,smul_eq_mul,one_mul,inv_mul_cancel_left₀ a.property.ne']
  rw [he,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr a.property).le,
    ← dist_eq_norm,inv_mul_le_iff₀ a.property,mul_one]
  exact Collision.rounded_dist a x

theorem offset {L : ℕ} {r a : Spacing} {x : Point 2} (p : Site) (hx : radius x ≤ 4)
    (ha : |(width L:ℝ)*r.val-a.val⁻¹| ≤ width L) :
    dist (center 0 L (point p r x)) (center 0 L p + Collision.cell a x) ≤ 10*width L := by
  have hw := Nat.one_le_cast (α := ℝ) |>.mpr (width_pos L)
  let w := (width L:ℝ)
  have h₀ : dist (coord (center 0 L (Collision.cell (mesh r) x))) ((w*r.val) • x) ≤ w := by
    rw [coord_center,mul_smul,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg
      (Nat.cast_nonneg _),← dist_eq_norm]
    have hr := coord_cell (mesh r) x
    rw [show (mesh r).val⁻¹ = r.val by simp only [mesh,inv_inv]] at hr
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hr
  have h₁ : dist ((w*r.val) • x) (a.val⁻¹ • x) ≤ w*4 := by
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha ((Collision.norm_le_radius _).trans hx) (norm_nonneg _) (Nat.cast_nonneg _)
  have he (z u : Site) : center 0 L (z+u) = center 0 L z + center 0 L u := by
    simp only [center,zero_add,smul_add]
  rw [point,he,dist_add_left,← coord_dist]
  exact (dist_triangle _ ((w*r.val) • x) _).trans
    ((add_le_add h₀ ((dist_triangle _ (a.val⁻¹ • x) _).trans (add_le_add h₁
      ((dist_comm ..).trans_le (coord_cell a x))))).trans (by dsimp [w]; linarith only [hw]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
