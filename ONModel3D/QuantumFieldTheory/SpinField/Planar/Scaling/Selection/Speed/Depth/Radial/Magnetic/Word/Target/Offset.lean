module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Field

/-! Remove one common lattice translation and then a separate
letter center from each true point. The residual displacement is
bounded in initial letter units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Network Network.Diagram Cut
open Magnetic.Word.Geometry (site unit loc scene Accurate Fine Allowed Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Stress (position)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s : Shape} {B L j : ℕ} {R τ : Spacing} {T A δ : ℝ} {X : Data s}
    {κ : Type} {F : Flow.Frame κ} {u : Atom s}

theorem norm_site (a : Spacing) (x : Site) :
    a.val * ‖x‖ ≤ ‖position a x‖ := by
  rw [mul_comm,← le_div_iff₀ a.property]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) a.property.le)).mpr fun i => ?_
  rw [le_div_iff₀ a.property,mul_comm,Int.norm_eq_abs]
  have hi := norm_le_pi_norm (position a x) i
  change ‖a.val * ((x i):ℝ)‖ ≤ _ at hi
  rwa [norm_mul,Real.norm_of_nonneg a.property.le,Real.norm_eq_abs] at hi

theorem difference {a b : Spacing} (ha : a.val * width L = b.val)
    (x y z : Site) :
    position a (x-y-center 0 L z) = position a x - position a y - position b z := by
  funext i
  simp only [position,Pi.sub_apply,Int.cast_sub,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,
    Int.cast_mul,Int.cast_natCast,mul_sub,← mul_assoc,ha]

def origin (T : ℝ) (B : ℕ) (X : Data s) := Collision.cell (spacing T) (Signal.shift B X)

def offset (R : Spacing) (T : ℝ) (B : ℕ) (X : Data s) (u : Atom s) (L : ℕ) (x : Site) :=
  site R T B X u - origin T B X - center 0 L x

theorem offset_bound {a : Spacing} (ha : (spacing T).val * width L = a.val)
    (h : Accurate R T δ B X u) (he : δ * unit B X u ≤ a.val) :
    ‖offset R T B X u L (Collision.cell a (Signal.place B X u))‖ ≤ 10 * width L := by
  apply le_of_mul_le_mul_left _ (spacing T).property
  refine (norm_site _ _).trans ?_
  rw [offset,difference ha,mul_left_comm (spacing T).val,ha]
  let v := loc B X u
  let y := Signal.shift B X
  let z := position (spacing T) (site R T B X u)
  let w := position (spacing T) (origin T B X)
  let t := position a (Collision.cell a (Signal.place B X u))
  have hz : ‖z-v‖ ≤ 8*δ*unit B X u := (Collision.norm_le_radius _).trans h.point
  have hw : ‖w-y‖ ≤ a.val := by
    rw [← dist_eq_norm]
    exact (Collision.rounded_dist _ _).trans (h.ambient.trans he)
  have ht : ‖v-y-t‖ ≤ a.val := by
    rw [norm_sub_rev,← dist_eq_norm]
    exact Collision.rounded_dist _ _
  have hu : ‖(z-w)-(v-y)‖ ≤ ‖z-v‖ + ‖w-y‖ := by
    rw [show z-w-(v-y) = (z-v)-(w-y) by abel]
    exact norm_sub_le ..
  refine (norm_sub_le_norm_sub_add_norm_sub (z-w) (v-y) t).trans ?_
  linarith only [hz,hw,ht,hu,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
