module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance
import Mathlib.Tactic.Linarith

/-! Compare a translated cylinder with the original one using a
common larger ball and an exact primary energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ} (a : Observation v d w)

open Stress.Insertion.Radial (Lowest UnitRadius flow_symm)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Meet.Restart.Layer (shiftMap shiftMap_apply translate_expand)
open Annulus (Local)

variable {r R : Spacing} {H Y : Field 2 → ℝ}

include a in
theorem enlarge (h : Local r H) (hr : r.val ≤ R.val) :
    R.val^d * ⟪(h.enlarge hr).read v.system,w⟫ = r.val^d * ⟪h.read v.system,w⟫ := by
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have he : r.val = R.val * t.val := (mul_div_cancel₀ _ R.property.ne').symm
  rw [h.nested v.system he ht.2,
    flow_symm v.system.geometry.conformal v.system.geometry.bounded ht,
    a.mode _ ht,real_inner_smul_right,← mul_assoc,
    ← Real.mul_rpow R.property.le t.property.le,← he]

include a in
theorem move (hw : Lowest w) (h : Local r H) (g : Local R Y)
    (u : Point 2) (hu : r.val + radius u ≤ R.val) (hY : Y = H ∘ Annulus.move u) :
    R.val^d * ⟪g.read v.system,w⟫ = r.val^d * ⟪h.read v.system,w⟫ := by
  subst Y
  change R.val^d * ⟪(h.translate u hu).read v.system,w⟫ = _
  rw [real_inner_comm,h.read_translate v.system u hu hw,real_inner_comm _ w]
  exact a.enlarge h (Annulus.Symmetry.Physical.Translation.radius_le hu)

open StatisticalMechanics

theorem shifted {x : regular v.fixed} {n : ℕ} {f : (↥(box n) → A) → ℝ}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f) (u : Site) {k : ℕ}
    (hk : ‖u‖ ≤ (k:ℝ)) :
    ∃ g : (↥(box (n+k)) → A) → ℝ,
      (shiftMap v.fixed v.homogeneous u x).val =
        (Hilbert.tests v.q).expand (box (n+k)) g ∧
      mean v.W (n+k) g = mean v.W n f ∘ Annulus.move (embed u) := by
  have hs : StatisticalMechanics.move u (box n) ⊆ box (n+k) := by
    intro y hy
    rw [mem_move_box] at hy
    rw [Critical.mem_box_norm,Nat.cast_add]
    have hl := norm_add_le (y-u) u
    rw [sub_add_cancel] at hl
    exact hl.trans (add_le_add hy hk)
  let g := fun y => f (project hs y ∘ moveIndex u (box n))
  refine ⟨g,?_,funext fun ω => (mean_shift v.W u hs (f := f) (g := g) (fun _ => rfl) ω).symm⟩
  rw [shiftMap_apply,hx,translate_expand,(Hilbert.tests v.q).expand_refine hs]
  rfl

theorem local_shift (hw : Lowest w) (u : Site) (x : regular v.fixed)
    {n : ℕ} (hx : Localized n x) :
    a.read (shiftMap v.fixed v.homogeneous u x) = a.read x := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max ‖u‖ (radius (embed u)))
  obtain ⟨f,hf⟩ := v.representative x hx
  obtain ⟨g,hg,he⟩ := shifted hf u ((le_max_left _ _).trans hk.le)
  rw [a.local_read hg,a.local_read hf]
  apply a.move hw _ _ (embed u) _ he
  change 2*((n:ℝ)+1) + radius (embed u) ≤ 2*(((n+k:ℕ):ℝ)+1)
  rw [Nat.cast_add]
  linarith only [(le_max_right _ _).trans hk.le,Nat.cast_nonneg (α := ℝ) k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation
end
