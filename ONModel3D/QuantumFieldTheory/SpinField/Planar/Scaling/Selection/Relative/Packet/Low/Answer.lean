module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The response of a primary at an arbitrary energy is tested on
any larger aperture. Under a similarity it scales with that energy.
A far insertion is therefore twice this power of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane (chamber remote)
open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow flow_symm)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within)
open Recovery.Layer.Match.Sphere (rev)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    {z : space Q Δ} {r R : Spacing} {x : Point 2} {a : Block}
local notation "G" => magneticExtension (normalizedKernel Q)

def answer (d : ℝ) (z : space Q Δ) (R : Spacing) : Radial.Ambient Q →L[ℝ] ℝ :=
  R.val^d • (innerSL ℝ (chart s h 0 R z))

theorem answer_apply (z : space Q Δ) (R : Spacing) (F : Radial.Ambient Q) :
    answer s h d z R F = R.val^d * ⟪chart s h 0 R z,F⟫ := rfl

theorem answer_norm (z : space Q Δ) (R : Spacing) (F : Radial.Ambient Q) :
    |answer s h d z R F| ≤ R.val^d * ‖z‖ * ‖F‖ := by
  rw [answer_apply,abs_mul,abs_of_pos (Real.rpow_pos_of_pos R.property _),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans_eq
    (by rw [LinearIsometry.norm_map])) (Real.rpow_nonneg R.property.le _)

theorem answer_congr {F Y : Radial.Ambient Q}
    (he : response s h z R F = response s h z R Y) :
    answer s h d z R F = answer s h d z R Y := by
  rw [response_apply,response_apply] at he
  exact congrArg (R.val^d * ·) (mul_left_cancel₀ (pow_ne_zero 3 R.property.ne') he)

theorem answer_local (z : space Q Δ) (R : Spacing) (F : Radial.interior Q 0 R) :
    answer s h d z R F.val = R.val^d * ⟪z,Radial.inward s 0 R F⟫ := by
  have he := response_local s h z R F
  rw [response_apply] at he
  exact congrArg (R.val^d * ·) (mul_left_cancel₀ (pow_ne_zero 3 R.property.ne') he)

theorem answer_grow (hz : Eigen G Δ d z) (hr : r.val ≤ R.val)
    {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) :
    answer s h d z R F = answer s h d z r F := by
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have he : r.val = R.val*t.val := (mul_div_cancel₀ _ R.property.ne').symm
  let X : Radial.interior Q 0 R := ⟨F,Shear.Net.Law.localSpace_mono _ _ hr hF⟩
  have hX : Radial.inward s 0 R X = flow G Δ t.val (Radial.inward s 0 r ⟨F,hF⟩) :=
    Radial.nested s 0 he ht.2 ⟨F,hF⟩
  rw [answer_local s h z R X,answer_local s h z r ⟨F,hF⟩,hX,
    ← flow_symm s.geometry.conformal s.geometry.bounded ht,hz _ ht,
    real_inner_smul_left,← mul_assoc,← Real.mul_rpow R.property.le t.property.le,← he]

theorem answer_agrees (hz : Eigen G Δ d z)
    {F : Radial.Ambient Q} (hr : F ∈ Radial.interior Q 0 r)
    (hR : F ∈ Radial.interior Q 0 R) : answer s h d z R F = answer s h d z r F := by
  rcases le_total r.val R.val with h₁|h₁
  · exact answer_grow s h hz h₁ hr
  exact (answer_grow s h hz h₁ hR).symm

theorem answer_scale (z : space Q Δ) (a b : Spacing) (F : Radial.Ambient Q) :
    answer s h d z (Dilation.mesh a b) (place s 0 a F) = a.val^d * answer s h d z b F := by
  have he := response_scale s h z a b F
  rw [response_apply,response_apply] at he
  change (a.val*b.val)^3 * _ = _ at he
  rw [mul_pow,mul_assoc] at he
  have hi := mul_left_cancel₀ (pow_ne_zero 3 b.property.ne')
    (mul_left_cancel₀ (pow_ne_zero 3 a.property.ne') he)
  rw [answer_apply,answer_apply,hi]
  change (a.val*b.val)^d * _ = _
  rw [Real.mul_rpow a.property.le b.property.le,mul_assoc]

theorem answer_move (hz : Eigen G Δ d z) (hp : Lowest z)
    {F : Radial.Ambient Q} (u : Point 2) (hF : F ∈ Radial.interior Q 0 r)
    (hR : shift s u F ∈ Radial.interior Q 0 R) :
    answer s h d z R (shift s u F) = answer s h d z r F := by
  let T : Spacing := ⟨r.val + radius u,add_pos_of_pos_of_nonneg r.property (Real.sqrt_nonneg _)⟩
  have hu : r.val + Critical.Interaction.radius u ≤ T.val := le_rfl
  have ht : r.val ≤ T.val := Annulus.Symmetry.Physical.Translation.radius_le hu
  rw [answer_agrees s h hz (shifted_chamber s hu hF) hR,
    answer_congr s h (response_shift s h hp hu hF),answer_grow s h hz ht hF]

theorem answer_zoom (hz : Eigen G Δ d z) (hp : Lowest z)
    (hx : x ≠ 0) (ha : Within (remote x unit) a)
    (hR : raw s.regular.products (zoom Δ x hx a) ∈ Radial.interior Q 0 R) :
    radius x ^ (2*d) * ⟪insertion s h z x unit,raw s.regular.products a⟫ =
      answer s h d z R (raw s.regular.products (zoom Δ x hx a)) := by
  have hi := image_inside s ha
  have he : raw s.regular.products (zoom Δ x hx a) =
      shift s x (place s 0 (spread x hx) (raw s.regular.products (image Δ x a))) := by
    rw [← place_shift,place_raw]
    rfl
  have h₁ : response s h z (rev unit) (raw s.regular.products (image Δ x a)) =
      answer s h d z (rev unit) (raw s.regular.products (image Δ x a)) := by
    have hu : (rev unit).val = 1 := inv_one
    rw [response_apply,answer_apply,hu,one_pow,Real.one_rpow]
  rw [he] at hR
  rw [inversion_pair s h z ha,h₁,he,answer_move s h hz hp x (scaled_chamber s _ _ hi) hR,
    answer_scale]
  refine congrArg (· * answer s h d z (rev unit) (raw s.regular.products (image Δ x a))) ?_
  exact Real.rpow_natCast_mul (Real.sqrt_nonneg _) 2 d

theorem answer_pair (hz : Eigen G Δ d z) (hp : Lowest z)
    (hd : 2*r.val+2 < radius x) (F : Radial.interior Q 0 r) :
    radius x ^ (2*d) * ⟪insertion s h z x unit,F.val⟫ =
      answer s h d z (double r) (action s hd F) := by
  let q := radius x ^ (2*d) • insertion s h z x unit
  let v := (double r).val ^ d • chart s h 0 (double r) z
  have he (w : Window r) : ⟪reading s r w,q⟫ = ⟪moved s hd w,v⟫ := by
    unfold q v
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm (insertion ..),
      real_inner_comm (chart s h 0 (double r) z)]
    exact answer_zoom s h hz hp (away hd) (w.property.mono (separate hd))
      (zoom_inside s hd w.property)
  have ht : ⟪F.val,q⟫ = ⟪action s hd F,v⟫ :=
    Stress.Shear.Net.Packet.test (reading_dense s r) (g := reading s r)
      (fun _ _ => rfl) (moved_gram s hd) F he
  unfold q v at ht
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm (insertion ..),
    real_inner_comm (chart s h 0 (double r) z)] at ht
  exact ht

theorem answer_uniform (hz : Eigen G Δ d z) (hp : Lowest z)
    (hd : 2*r.val+2 < radius x) {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) :
    |radius x ^ (2*d) * ⟪insertion s h z x unit,F⟫| ≤ (2*r.val)^d * ‖z‖ * ‖F‖ := by
  rw [answer_pair s h hz hp hd ⟨_,hF⟩]
  refine (answer_norm s h z (double r) _).trans ?_
  exact mul_le_mul_of_nonneg_left (action_norm s hd _)
    (mul_nonneg (Real.rpow_nonneg (double r).property.le _) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
