module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.ReflectionForm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reflection in the unit sphere conjugates a dilation to the
inverse dilation. The Jacobian in the action on magnetic windows
appears in both transformations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Multiple.Expansion.Window
  (placeTest kelvin kelvin_acts placeTest_support placeTest_zero placeTest_comp placeTest_compact width)
open Stress.Geometry (radius_smul interaction_radius)
open UniqueCFT.Kelvin (Good)

def unit : Spacing := ⟨1,one_pos⟩
def rev (s : Spacing) : Spacing := ⟨s.val⁻¹,inv_pos.mpr s.property⟩

theorem place_unit (Δ : ℝ) (f : RealTest) : placeTest Δ unit 0 f = f := by
  apply SchwartzMap.ext
  intro x
  simpa only [unit,one_smul,Real.one_rpow,one_mul] using placeTest_zero Δ unit f x

theorem scale_support (Δ : ℝ) (r : Spacing) {f : RealTest} (hf : HasCompactSupport ⇑f)
    {x : Point 2} (hx : x ∈ tsupport ⇑(placeTest Δ r 0 f)) :
    ∃ y ∈ tsupport ⇑f, r.val • y = x := by
  obtain ⟨y,hy,he⟩ := placeTest_support Δ r 0 hf hx
  exact ⟨y,hy,(add_zero _).symm.trans he⟩

theorem scale_good (Δ : ℝ) (r : Spacing) {f : RealTest} (hf : Good f) :
    Good (placeTest Δ r 0 f) := by
  refine ⟨placeTest_compact _ _ _ hf.1,fun hx => ?_⟩
  obtain ⟨y,hy,he⟩ := scale_support Δ r hf.1 hx
  exact (smul_ne_zero r.property.ne' (hf.nonzero hy)) he

theorem inv_scale (r : Spacing) (x : Point 2) :
    UniqueCFT.Kelvin.inv ((rev r).val • x) = r.val • UniqueCFT.Kelvin.inv x := by
  change (radius (r.val⁻¹ • x) ^ 2)⁻¹ • (r.val⁻¹ • x) =
    r.val • (radius x ^ 2)⁻¹ • x
  rw [radius_smul (inv_nonneg.mpr r.property.le),mul_pow,inv_pow,mul_inv,inv_inv,
    smul_smul,smul_smul]
  have hr := r.property
  congr 1
  rw [mul_right_comm,sq,mul_assoc r.val r.val r.val⁻¹,mul_inv_cancel₀ hr.ne',mul_one]

theorem kelvin_scale (Δ : ℝ) (r : Spacing) {f : RealTest} (hf : Good f) :
    kelvin Δ (placeTest Δ r 0 f) = placeTest Δ (rev r) 0 (kelvin Δ f) := by
  apply SchwartzMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (Scaling.Dilation.space (rev r)).surjective y
  change kelvin Δ (placeTest Δ r 0 f) ((rev r).val • x) =
    placeTest Δ (rev r) 0 (kelvin Δ f) ((rev r).val • x)
  rw [placeTest_zero,kelvin_acts Δ _ hf,kelvin_acts Δ _ (scale_good Δ r hf),inv_scale,
    placeTest_zero,interaction_radius,interaction_radius,radius_smul (rev r).property.le,
    Real.mul_rpow (rev r).property.le (show 0 ≤ radius x from Real.sqrt_nonneg _)]
  have he : (rev r).val ^ (2 * Δ - 6) * r.val ^ (Δ - 3) = (rev r).val ^ (Δ-3) := by
    simp only [rev,Real.inv_rpow r.property.le,← Real.rpow_neg r.property.le,
      ← Real.rpow_add r.property]
    congr 1
    ring
  rw [← he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
