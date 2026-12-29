module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Angle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Covariant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two punctured Kelvin actions give a returned Kelvin word
followed by reflection. The identity retains each magnetic label
and the full conformal weight of its test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress Matrix
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open Stress.Shear.Net.Window (unitTest unit_apply unit_compact unit_support)
open Current.Lattice.Unique (Within)
open Equator.Rigid.Special.Interior (twist twist_apply)
open Stress.Geometry (radius_pos radius_neg radius_sq reflection_apply reflection_symm
  reflection_orthogonal radius_reflected)
open Current.SpinOne (inversion_nonzero inversion_twice inversion_neg inversion_radius
  inversion_sub inversion_similar)

variable {Δ : ℝ} {x q y : Point 2} {r : Spacing} {a : Block}

theorem image_entry (hc : a.compact) (hx : ∀ i, x ∉ tsupport ⇑(a.f i))
    (i : Fin a.n) (u : Point 2) :
    (image Δ x a).f i u = radius u^(2*Δ-6) * a.f i (inversion u + x) := by
  have hg : UniqueCFT.Kelvin.Good (unitTest Δ unit x (a.f i)) :=
    ⟨unit_compact _ _ _ (hc i), fun hz => hx i (by simpa using unit_support Δ unit x (a.f i) hz)⟩
  change kelvin Δ (unitTest Δ unit x (a.f i)) u = _
  rw [kelvin_acts Δ _ hg,unit_apply,Geometry.interaction_radius]
  simp only [unit,Real.one_rpow,inv_one,one_mul,one_smul]
  rfl

theorem image_entry_remote (ha : Within (remote x r) a) (i : Fin a.n) (u : Point 2) :
    (image Δ x a).f i u = radius u^(2*Δ-6) * a.f i (inversion u + x) :=
  image_entry (fun j => (ha j).1) (fun j hj => by
    have ht := (ha j).2 hj
    change r.val < radius (x-x) at ht
    exact r.property.not_gt (by simpa [QFTInfra.Foundation.radius] using ht)) i u

private theorem reflected_self (q : Point 2) (hq : q ≠ 0) :
    (reflection q).mulVec q = -q := by
  rw [reflection_apply,← radius_sq,div_mul_cancel₀ _ (pow_ne_zero 2 (radius_pos hq).ne'),
    two_smul,sub_add_eq_sub_sub,sub_self,zero_sub]

private theorem reflection_neg (q : Point 2) : reflection (-q) = reflection q := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  rw [reflection_apply,reflection_apply,radius_neg,neg_dotProduct,mul_neg,neg_smul,smul_neg,neg_neg]

private theorem inversion_reflect (hq : q ≠ 0) (y : Point 2) :
    inversion ((reflection q).mulVec y) = (reflection q).mulVec (inversion y) := by
  simpa only [one_smul,inv_one]
    using inversion_similar (reflection_orthogonal hq) one_pos y

/-- The pullback on coordinates of the double Kelvin action. -/
theorem double_pull (hq : q ≠ 0) (hy : y ≠ 0) (hyq : y ≠ -q) :
    inversion (inversion y + inversion q) = Compression.transform q ((reflection q).mulVec y) := by
  have h₁ : (reflection q).mulVec y - q = (reflection q).mulVec (y + q) := by
    rw [mulVec_add,reflected_self q hq,sub_eq_add_neg]
  rw [Compression.transform,h₁,inversion_reflect hq,← sub_neg_eq_add,← inversion_neg,
    inversion_sub (neg_ne_zero.mpr hq) hy hyq.symm]
  change radius (-q)^2 • (reflection (-q)).mulVec (inversion (y - -q)) - -q = _
  rw [reflection_neg,radius_neg,sub_neg_eq_add,sub_neg_eq_add]

private theorem double_weight (Δ : ℝ) (hq : q ≠ 0) (hy : y ≠ 0) :
    radius y^(2*Δ-6) * radius (inversion y + inversion q)^(2*Δ-6) =
      (Compression.factor q ((reflection q).mulVec y))^(Δ-3) := by
  have h₁ : (reflection q).mulVec y - q = (reflection q).mulVec (y + q) := by
    rw [mulVec_add,reflected_self q hq,sub_eq_add_neg]
  have h₂ : radius y * radius (inversion y + inversion q) = radius (y+q) / radius q := by
    rw [← sub_neg_eq_add,← inversion_neg,inversion_radius hy (neg_ne_zero.mpr hq),
      radius_neg,sub_neg_eq_add]
    field_simp [(radius_pos hy).ne']
  rw [← Real.mul_rpow (show 0 ≤ radius y from Real.sqrt_nonneg _)
      (show 0 ≤ radius (inversion y + inversion q) from Real.sqrt_nonneg _),h₂,Compression.factor,h₁,
    radius_reflected hq,← div_pow,
    show 2*Δ-6 = (↑(2:ℕ):ℝ)*(Δ-3) by push_cast; ring,
    Real.rpow_natCast_mul (div_nonneg (show 0 ≤ radius (y+q) from Real.sqrt_nonneg _) (radius_pos hq).le)]

theorem double_image (hq : q ≠ 0) (hg : a.good) (ha : Within (remote q unit) a)
    (hb : Within (remote (inversion q) r) (image Δ 0 a)) :
    image Δ (inversion q) (image Δ 0 a) =
      (zoom Δ q hq a).map (twist (reflection_orthogonal hq)) := by
  have he (i : Fin a.n) :
      (image Δ (inversion q) (image Δ 0 a)).f i =
        twist (reflection_orthogonal hq) ((zoom Δ q hq a).f i) := by
    apply SchwartzMap.ext
    intro y
    let v := inversion y + inversion q
    let w := (reflection q).mulVec y
    have hl : (image Δ (inversion q) (image Δ 0 a)).f i y =
        radius y^(2*Δ-6) * (radius v^(2*Δ-6) * a.f i (inversion v)) :=
      (image_entry_remote (Δ := Δ) hb i y).trans (congrArg (radius y^(2*Δ-6) * ·)
        (by simpa only [add_zero] using
          (image_entry (Δ := Δ) (x := 0) (fun j => (hg j).1) (fun j => (hg j).2) i v)))
    have hr : twist (reflection_orthogonal hq) ((zoom Δ q hq a).f i) y =
        (Compression.factor q w)^(Δ-3) * a.f i (Compression.transform q w) := by
      rw [twist_apply,reflection_symm]
      exact zoom_entry hq ha i w
    refine hl.trans (Eq.trans ?_ hr.symm)
    dsimp only [v,w]
    have h₀ : a.f i 0 = 0 := by
      by_contra hn
      exact (hg i).2 (subset_tsupport _ hn)
    have hq' : a.f i q = 0 := by
      by_contra hn
      have hbad := (ha i).2 (subset_tsupport _ hn)
      change (1 : ℝ) < radius (q-q) at hbad
      exact (not_lt_of_ge zero_le_one) (by simpa [QFTInfra.Foundation.radius] using hbad)
    by_cases hy : y = 0
    · subst y
      have ht : Compression.transform q 0 = 0 := by
        rw [Compression.transform,zero_sub,inversion_neg,inversion,smul_neg,smul_smul,
          mul_inv_cancel₀ (pow_ne_zero 2 (radius_pos hq).ne'),one_smul,neg_add_cancel]
      rw [Matrix.mulVec_zero,ht,h₀,mul_zero]
      have hi : inversion (0 : Point 2) = 0 := UniqueCFT.Kelvin.inv_zero
      rw [hi,zero_add,inversion_twice]
      rw [hq',mul_zero,mul_zero]
    by_cases hyq : y = -q
    · subst y
      have hz : inversion (0 : Point 2) = 0 := UniqueCFT.Kelvin.inv_zero
      rw [inversion_neg,neg_add_cancel,hz,h₀,mul_zero,mul_zero,
        mulVec_neg,reflected_self q hq,neg_neg,Compression.transform,sub_self,hz,smul_zero,
        zero_add,hq',mul_zero]
    rw [← mul_assoc,double_weight Δ hq hy,double_pull hq hy hyq]
  exact congrArg (fun f => Block.mk a.n a.l f) (funext he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
