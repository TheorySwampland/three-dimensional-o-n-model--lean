module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Leg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The centered affine chart sends the unit diamond onto a vertical diamond. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical QFTInfra.Foundation Set
open Projection.Inversion (plane region)

private def affineScale {a b : ℝ} (hab : 0 < a + b) : Point 2 ≃L[ℝ] Point 2 :=
  (LinearEquiv.smulOfNeZero ℝ (Point 2) ((a + b) / 2) (half_pos hab).ne').toContinuousLinearEquiv

def affine (a b : ℝ) (hab : 0 < a + b) : Point 2 ≃ₜ Point 2 :=
  (affineScale hab).toHomeomorph.trans (Homeomorph.addLeft (Pi.single 0 ((b - a) / 2)))

theorem affine_apply {a b : ℝ} (hab : 0 < a + b) (x : Point 2) :
    affine a b hab x = Pi.single 0 ((b - a) / 2) + ((a + b) / 2) • x := by rfl

theorem affine_apply_zero {a b : ℝ} (hab : 0 < a + b) (x : Point 2) :
    affine a b hab x 0 = (b - a) / 2 + ((a + b) / 2) * x 0 := by
  simp [affine_apply, Pi.smul_apply, smul_eq_mul]

theorem affine_plane {a b : ℝ} (hab : 0 < a + b) (x : Point 2) :
    plane (affine a b hab x) = ((a + b) / 2) • plane x := by
  ext i
  simp [plane, affine_apply, smul_eq_mul]

theorem affine_mem_diamond {a b : ℝ} (hab : 0 < a + b) (x : Point 2) :
    affine a b hab x ∈ Transfer.diamond a b ↔ x ∈ region := by
  let r := (a + b) / 2
  let c := (b - a) / 2
  have hr : 0 < r := half_pos hab
  change ‖plane (affine a b hab x)‖ < a + affine a b hab x 0 ∧
    ‖plane (affine a b hab x)‖ < b - affine a b hab x 0 ↔ |x 0| + ‖plane x‖ < 1
  rw [affine_plane, norm_smul, Real.norm_of_nonneg hr.le, affine_apply_zero]
  change r * ‖plane x‖ < a + (c + r * x 0) ∧
    r * ‖plane x‖ < b - (c + r * x 0) ↔ |x 0| + ‖plane x‖ < 1
  have ha : a + (c + r * x 0) = r * (1 + x 0) := by dsimp only [c,r]; ring
  have hb : b - (c + r * x 0) = r * (1 - x 0) := by dsimp only [c,r]; ring
  rw [ha,hb,mul_lt_mul_iff_of_pos_left hr,mul_lt_mul_iff_of_pos_left hr, ← lt_sub_iff_add_lt,
    abs_lt]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨by linarith only [hx],by linarith only [hy]⟩
  · rintro ⟨hx,hy⟩
    exact ⟨by linarith only [hx],by linarith only [hy]⟩

theorem affine_image {a b : ℝ} (hab : 0 < a + b) :
    affine a b hab '' region = Transfer.diamond a b := by
  ext y
  obtain ⟨x,rfl⟩ := (affine a b hab).surjective y
  rw [affine_mem_diamond hab]
  exact ⟨fun ⟨z,hz,he⟩ => (affine a b hab).injective he ▸ hz, fun hx => ⟨x,hx,rfl⟩⟩

def affineTest (Δ : ℝ) {a b : ℝ} (hab : 0 < a + b) (f : RealTest) : RealTest :=
  ((a + b) / 2) ^ (Δ - 3) •
    SchwartzMap.compSubConstCLM ℝ (Pi.single 0 ((b - a) / 2))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (affineScale hab).symm f)

theorem affineTest_apply (Δ : ℝ) {a b : ℝ} (hab : 0 < a + b) (f : RealTest) (y : Point 2) :
    affineTest Δ hab f y = ((a + b) / 2) ^ (Δ - 3) * f ((affine a b hab).symm y) := by
  let c : Point 2 := Pi.single 0 ((b - a) / 2)
  have he : (affineScale hab).symm (y - c) = (affine a b hab).symm y := by
    apply (affine a b hab).injective
    rw [affine_apply, Homeomorph.apply_symm_apply]
    change c + affineScale hab ((affineScale hab).symm (y - c)) = y
    rw [ContinuousLinearEquiv.apply_symm_apply, add_comm c, sub_add_cancel]
  rw [← he]
  rfl

theorem affineTest_tsupport (Δ : ℝ) {a b : ℝ} (hab : 0 < a + b) (f : RealTest) :
    tsupport ⇑(affineTest Δ hab f) = affine a b hab '' tsupport ⇑f := by
  have hne := (Real.rpow_pos_of_pos (half_pos hab) (Δ - 3)).ne'
  have hs : Function.support ⇑(affineTest Δ hab f) =
      Function.support (⇑f ∘ (affine a b hab).symm) := by
    ext x
    simp only [Function.mem_support,affineTest_apply,Function.comp_apply,mul_ne_zero_iff]
    exact ⟨And.right,fun h => ⟨hne,h⟩⟩
  refine (congrArg closure hs).trans ?_
  change tsupport (⇑f ∘ (affine a b hab).symm) = _
  rw [tsupport_comp_eq_preimage, Homeomorph.preimage_symm]

theorem affineTest_inside (Δ : ℝ) {a b : ℝ} (hab : 0 < a + b) (f : RealTest) :
    Projection.Inside (Transfer.diamond a b) (affineTest Δ hab f) ↔ Projection.Inside region f := by
  change (IsCompact (tsupport ⇑(affineTest Δ hab f)) ∧
    tsupport ⇑(affineTest Δ hab f) ⊆ Transfer.diamond a b) ↔
    IsCompact (tsupport ⇑f) ∧ tsupport ⇑f ⊆ region
  rw [affineTest_tsupport, (affine a b hab).isCompact_image, ← affine_image hab,
    image_subset_image_iff (affine a b hab).injective]

theorem affineTest_surjective (Δ : ℝ) {a b : ℝ} (hab : 0 < a + b) :
    Function.Surjective (affineTest Δ hab) := by
  intro F
  let B := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (affineScale hab)
    (SchwartzMap.compSubConstCLM ℝ (-Pi.single 0 ((b - a) / 2)) F)
  have hB (x : Point 2) : B x = F (affine a b hab x) := by
    let c : Point 2 := Pi.single 0 ((b - a) / 2)
    change F (((a + b) / 2) • x - -c) = F (affine a b hab x)
    rw [sub_neg_eq_add, add_comm (((a + b) / 2) • x) c, affine_apply]
  refine ⟨((((a + b) / 2) ^ (Δ - 3))⁻¹ : ℝ) • B, ?_⟩
  ext y
  simp only [affineTest_apply, smul_apply, smul_eq_mul, hB,
    Homeomorph.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (half_pos hab) _).ne',
    one_mul]

theorem affineTest_exists (Δ : ℝ) {a b : ℝ} (hab : 0 < a + b) {F : RealTest}
    (hF : Projection.Inside (Transfer.diamond a b) F) :
    ∃ f : RealTest, Projection.Inside region f ∧ affineTest Δ hab f = F := by
  obtain ⟨f,rfl⟩ := affineTest_surjective Δ hab F
  exact ⟨f,(affineTest_inside Δ hab f).mp hF,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
