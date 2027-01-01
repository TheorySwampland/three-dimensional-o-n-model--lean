module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Ordinary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match the same atom in the two finite lists. Simultaneous refinement multiplies its reference distance by the block width up to one rounding residue. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Rounding

open Critical Finset Real Network Network.Diagram
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open QFTInfra.Foundation (Point)
open Stress (position)
open Magnetic.Word.Geometry (Ready scene)
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Survey (Index)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {w : Words t}
    {ε : ℝ} {m j : ℕ}

theorem mesh (hm : F.period = (width m:ℝ)) (j : ℕ) :
    (Signal.step F (j+1)).val * width m = (Signal.step F j).val := by
  change (F.period^(j+1))⁻¹ * _ = (F.period^j)⁻¹
  have hp := F.period_pos
  rw [← hm,pow_succ]
  field_simp

theorem centers {a c : Spacing} (ha : a.val * width m = c.val) (x : Point 2) :
    ‖Collision.cell a x-width m • Collision.cell c x‖ ≤ 2*(width m:ℝ) := by
  have h := Target.difference ha (Collision.cell a x) 0 (Collision.cell c x)
  rw [sub_zero,show center 0 m (Collision.cell c x) = width m • Collision.cell c x
    from zero_add _,show position a 0 = 0 by funext i; simp [position],sub_zero] at h
  have ht := (dist_triangle (position a (Collision.cell a x)) x (position c (Collision.cell c x))).trans
    (add_le_add (Collision.rounded_dist a x)
      ((dist_comm ..).trans_le (Collision.rounded_dist c x)))
  rw [dist_eq_norm,← h] at ht
  apply le_of_mul_le_mul_left _ a.property
  refine (Target.norm_site a _).trans (ht.trans ?_)
  have hw : 1 ≤ (width m:ℝ) := Nat.one_le_cast.mpr
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _)
  rw [← ha]
  linarith only [mul_le_mul_of_nonneg_left hw a.property.le]

theorem sizes {a c : Spacing} (ha : a.val * width m = c.val)
    {x : ℝ} (hx : 0 ≤ x) :
    width m * ⌊x/c.val⌋₊ ≤ ⌊x/a.val⌋₊ ∧
    ⌊x/a.val⌋₊ < width m * (⌊x/c.val⌋₊+1) := by
  have hc := div_nonneg hx c.property.le
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _)
  have he : x/a.val = (width m:ℝ)*(x/c.val) := by rw [← ha]; field_simp
  rw [he]
  refine ⟨Nat.le_floor ?_,(Nat.floor_lt (mul_nonneg hw.le hc)).mpr ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hc) hw.le
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hw

def raised (b : Book κ) (j : ℕ) (w : Words t) :
    Index (marks b t j w) ≃ Index (marks b t (j+1) w) :=
  (Target.numbering b j w).trans (Target.numbering b (j+1) w).symm

theorem atom_eq (i : Index (marks b t j w)) :
    Target.atom w (raised b j w i) = Target.atom w i := by
  simp only [Target.atom,raised,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem aligned (hm : F.period = (width m:ℝ)) (hw : Ready ε t j w)
    (i : Index (marks b t j w)) :
    let a := (marks b t j w).get i
    let a' := (marks b t (j+1) w).get (raised b j w i)
    ‖a'.1-width m • a.1‖ ≤ 2*(width m:ℝ) ∧
      width m*a.2.1 ≤ a'.2.1 ∧ a'.2.1 < width m*(a.2.1+1) ∧ a.2.2 = a'.2.2 := by
  dsimp only
  rw [Target.at_index hw i,Target.at_index (Contact.ready_next hw),atom_eq]
  let u := Target.atom w i
  have hs : 0 < Short.size b.unit F.ratio.val (scene t) u := by
    rw [← Short.size_eq b.unit F.ratio.property]
    exact (Cut.label b.unit F.ratio.val F.ratio.property (scene t) u).2.1.property
  have hh := sizes (mesh hm j) hs.le
  exact ⟨centers (mesh hm j) _,hh.1,hh.2,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Rounding
end
