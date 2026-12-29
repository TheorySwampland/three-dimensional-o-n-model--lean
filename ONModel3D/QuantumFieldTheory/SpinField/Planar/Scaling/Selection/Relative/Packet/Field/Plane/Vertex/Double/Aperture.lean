module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The double Kelvin identity also applies when the exterior
aperture is small. Dilate the word before applying the unit
version, then undo that dilation on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress Matrix
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Multiple.Expansion.Window (Block placeTest_apply placeTest_compact placeTest_support placeTest_comp kelvin)
open Stress.Shear.Net.Window (unitTest unit_apply unit_compact unit_support)
open Current.Lattice.Unique (Within)
open Stress.Geometry (radius_pos radius_smul reflection_apply reflection_orthogonal)
open Recovery.Layer.Match.Sphere (rev inv_scale kelvin_scale scale_good)
open Equator.Rigid.Special.Interior (twist twist_apply)

variable {Δ : ℝ} {a : Block} {x q : Point 2} {r R : Spacing}

private theorem rev_twice (r : Spacing) : rev (rev r) = r := Subtype.ext (inv_inv r.val)

private theorem place_block (Δ : ℝ) (a : Block) (s r : Spacing) (x y : Point 2) :
    (a.place Δ r x).place Δ s y = a.place Δ (Dilation.mesh s r) (s.val • x+y) := by
  exact congrArg (fun f => Block.mk a.n a.l f)
    (funext fun i => placeTest_comp Δ s r x y (a.f i))

private theorem unit_center_good (ha : a.compact) (hx : ∀ i, x ∉ tsupport ⇑(a.f i)) :
    (center Δ unit x a).good := by
  intro i
  exact ⟨unit_compact _ _ _ (ha i),fun he => hx i (by simpa using unit_support Δ unit x (a.f i) he)⟩

theorem off_remote (ha : Within (remote x r) a) : ∀ i, x ∉ tsupport ⇑(a.f i) := by
  intro i hi
  have h := (ha i).2 hi
  change r.val < radius (x-x) at h
  exact r.property.not_gt (by simpa [QFTInfra.Foundation.radius] using h)

theorem image_good_remote (ha : Within (remote x r) a) : (image Δ x a).good :=
  (unit_center_good (fun i => (ha i).1) (off_remote ha)).invert Δ

theorem image_within (ha : Within (remote x r) a) :
    Within (chamber 0 (rev r)) (image Δ x a) := by
  have hg := centered_inside (Δ := Δ) ha
  rw [unscale ha]
  intro i
  have hic := hg.1.compact i
  refine ⟨placeTest_compact _ _ _ hic,fun y hy => ?_⟩
  obtain ⟨v,hv,rfl⟩ := placeTest_support Δ (rev r) 0 hic hy
  change radius ((rev r).val • v + 0-0) < (rev r).val
  rw [sub_zero,add_zero,radius_smul (rev r).property.le]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (hg.2 i v hv) (rev r).property

private theorem unitTest_place (Δ : ℝ) (s : Spacing) (x : Point 2) (f : RealTest) :
    unitTest Δ unit (s.val • x) (Stress.Multiple.Expansion.Window.placeTest Δ s 0 f) =
      Stress.Multiple.Expansion.Window.placeTest Δ s 0 (unitTest Δ unit x f) := by
  apply SchwartzMap.ext
  intro y
  rw [unit_apply,placeTest_apply,placeTest_apply]
  change (unit.val^(Δ-3))⁻¹ * (s.val^(Δ-3) * f (s.val⁻¹ • (unit.val • y+s.val • x-0))) =
    s.val^(Δ-3) * unitTest Δ unit x f (s.val⁻¹ • (y-0))
  rw [unit_apply]
  simp only [unit,Real.one_rpow,inv_one,one_mul,one_smul,sub_zero]
  rw [smul_add,smul_smul,inv_mul_cancel₀ s.property.ne',one_smul]

theorem image_place_zero (s : Spacing) (ha : a.compact) (hx : ∀ i, x ∉ tsupport ⇑(a.f i)) :
    image Δ (s.val • x) (a.place Δ s 0) = (image Δ x a).place Δ (rev s) 0 := by
  refine congrArg (fun f => Block.mk a.n a.l f) (funext fun i => ?_)
  change kelvin Δ (unitTest Δ unit (s.val • x) (Stress.Multiple.Expansion.Window.placeTest Δ s 0 (a.f i))) =
    Stress.Multiple.Expansion.Window.placeTest Δ (rev s) 0 (kelvin Δ (unitTest Δ unit x (a.f i)))
  rw [unitTest_place]
  exact kelvin_scale Δ s (unit_center_good (Δ := Δ) ha hx i)

private theorem within_place_zero (s : Spacing) (ha : Within (remote x r) a) :
    Within (remote (s.val • x) (Dilation.mesh s r)) (a.place Δ s 0) := by
  intro i
  have hc := (ha i).1
  refine ⟨Stress.Multiple.Expansion.Window.placeTest_compact _ _ _ hc,fun u hu => ?_⟩
  obtain ⟨y,hy,rfl⟩ := placeTest_support Δ s 0 hc hu
  have ht : r.val < radius (y-x) := (ha i).2 hy
  change s.val*r.val < radius ((s.val • y+0)-s.val • x)
  rw [add_zero,← smul_sub,radius_smul s.property.le]
  exact mul_lt_mul_of_pos_left ht s.property

theorem reflection_place (s : Spacing) (x : Point 2) (hx : x ≠ 0) :
    reflection (s.val • x) = reflection x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [reflection_apply,reflection_apply,radius_smul s.property.le,smul_dotProduct,smul_eq_mul,smul_smul]
  congr 2
  field_simp [s.property.ne',(radius_pos hx).ne']

private theorem zoom_place_zero (s : Spacing) (hq : q ≠ 0)
    (ha : Within (remote q R) a) :
    zoom Δ (s.val • q) (smul_ne_zero s.property.ne' hq) (a.place Δ s 0) =
      (zoom Δ q hq a).place Δ s 0 := by
  rw [zoom,image_place_zero s (fun i => (ha i).1) (off_remote ha),place_block,zoom,place_block,
    smul_zero,zero_add,add_zero]
  have hs : (Dilation.mesh (spread (s.val • q) (smul_ne_zero s.property.ne' hq)) (rev s)) =
      Dilation.mesh s (spread q hq) := by
    apply Subtype.ext
    change (radius (s.val • q))^2*s.val⁻¹ = s.val*(radius q)^2
    rw [radius_smul s.property.le]
    field_simp [s.property.ne']
  rw [hs]

private theorem place_zero_injective (Δ : ℝ) (s : Spacing) :
    Function.Injective (fun a : Block => a.place Δ s 0) := by
  have hi (a : Block) : (a.place Δ s 0).place Δ (rev s) 0 = a := by
    rw [place_block,smul_zero,add_zero,
      show Dilation.mesh (rev s) s = unit from Subtype.ext (inv_mul_cancel₀ s.property.ne')]
    exact Block.place_id a Δ
  intro a b hh
  exact (hi a).symm.trans ((congrArg (fun a : Block => a.place Δ (rev s) 0) hh).trans (hi b))

/-- Two inversions of a magnetic word with arbitrary positive
apertures at the two poles. -/
theorem double_image_at (hq : q ≠ 0) (hg : a.good) (ha : Within (remote q R) a)
    (hb : Within (remote (inversion q) r) (image Δ 0 a)) :
    image Δ (inversion q) (image Δ 0 a) =
      (zoom Δ q hq a).map (twist (reflection_orthogonal hq)) := by
  let s := rev R
  have hs : Dilation.mesh s R = unit := Subtype.ext (inv_mul_cancel₀ R.property.ne')
  have hq' : s.val • q ≠ 0 := smul_ne_zero s.property.ne' hq
  have h₁ := within_place_zero (Δ := Δ) s ha
  rw [hs] at h₁
  have h₂ : (a.place Δ s 0).good := fun i => scale_good Δ s (hg i)
  have he : image Δ 0 (a.place Δ s 0) = (image Δ 0 a).place Δ (rev s) 0 := by
    simpa only [smul_zero] using image_place_zero (Δ := Δ) s (fun i => (hg i).1) (fun i => (hg i).2)
  have hk : inversion (s.val • q) = (rev s).val • inversion q := by
    change UniqueCFT.Kelvin.inv (s.val • q) = (rev s).val • UniqueCFT.Kelvin.inv q
    simpa only [rev_twice] using inv_scale (rev s) q
  have h₃ : Within (remote (inversion (s.val • q)) (Dilation.mesh (rev s) r))
      (image Δ 0 (a.place Δ s 0)) := by
    rw [hk,he]
    exact within_place_zero (rev s) hb
  have hh := double_image hq' h₂ h₁ h₃
  rw [he,hk,image_place_zero (rev s) (fun i => (hb i).1) (off_remote hb),rev_twice,
    zoom_place_zero s hq ha,twist_place_block] at hh
  have hframe : reflection (s.val • q) = reflection q := reflection_place s q hq
  have ht : twist (reflection_orthogonal hq') = twist (reflection_orthogonal hq) := by
    funext f
    apply SchwartzMap.ext
    intro y
    rw [twist_apply,twist_apply,hframe]
  rw [ht] at hh
  exact place_zero_injective Δ s hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
