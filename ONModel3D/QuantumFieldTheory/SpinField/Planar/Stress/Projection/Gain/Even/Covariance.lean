module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Joint
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Ring

/-!
# The normalized reflection pairing for an even block

Centering by the mean in the free half-box gives an upper bound for
the covariance computed in the doubled box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S T : Finset I} {x y : E → I} {J : E → ℝ}
    {F G W : (I → Circle) → ℝ} {β M : ℝ}


omit [DecidableEq I] in
theorem centered_linear (T : Finset I) (β : ℝ) (hf : Continuous F)
    (hw : Continuous W) (hg : Continuous G) :
    coupled T β (centeredWeight F W) G =
      coupled T β (F*W) G - Twist.average W F * coupled T β W G := by
  have h := coupled_linear T β 1 (-Twist.average W F) (hf.mul hw) hw hg
  have he : centeredWeight F W = (fun z => 1 * (F*W) z + (-Twist.average W F) * W z) := by
    funext z
    rw [centeredWeight, Pi.mul_apply]
    ring
  rw [he, h, one_mul, neg_mul, sub_eq_add_neg]

omit [DecidableEq I] in
theorem covariance_le (T : Finset I) (β : ℝ) (hf : Continuous F) (hw : Continuous W)
    (hZ : 0 < coupled T β W W) :
    coupled T β (F*W) (F*W) / coupled T β W W -
      (coupled T β (F*W) W / coupled T β W W)^2 ≤
    coupled T β (centeredWeight F W) (centeredWeight F W) / coupled T β W W := by
  have hc := continuous_centeredWeight hf hw
  rw [centered_linear T β hf hw hc, coupled_swap T β (hf.mul hw) hc, coupled_swap T β hw hc,
    centered_linear T β hf hw (hf.mul hw), centered_linear T β hf hw hw,
    coupled_swap T β hw (hf.mul hw)]
  have he := sq_nonneg (coupled T β (F*W) W / coupled T β W W - Twist.average W F)
  rw [sub_div, sub_div, mul_div_assoc, mul_div_assoc, sub_div, mul_div_assoc, div_self hZ.ne']
  linarith only [he]

open NonGaussian WallGate

namespace Half

variable (D : Half) {A : Finset Site} {y : ℝ}

theorem centered_bound (hA : A ⊆ D.left) (hd : Disjoint A D.upper)
    (hu : Angle.UniformCross D.full A D.upper y)
    (hc : Angle.UniformCross D.full A (A.image D.flip) (y^2))
    (hy : 0 ≤ y) (hy' : y ≤ 1/4) {F : (↥D.left → Circle) → ℝ}
    (hF : Continuous F) (hf : DependsOn F (region D.left A : Set ↥D.left))
    (he : ∀ z, F (-z) = F z) (hi : ∀ z, F z⁻¹ = F z) (hm : ∀ z, |F z| ≤ M) :
    let W := siteWeight D.left
    let Z := ∫ u, siteWeight D.full u ∂XY.product ↥D.full
    let T := region D.left D.face
    coupled T betaChi (centeredWeight F W) (centeredWeight F W) / Z ≤ (20 * y^2 * M)^2 := by
  intro W Z T
  let V := deviation (region D.left A) W
  let m := marginal (region D.left A) W 1
  have hp : 0 < m := marginal_pos _ (continuous_siteWeight _) (graphWeight_pos _ _ _) _
  have hz : 0 < Z := total_pos (continuous_siteWeight _) (graphWeight_pos _ _ _)
  have hb := NonGaussian.Threshold.betaChi_pos.le
  have h := paired_centered (x := Angle.start D.left) (y := Angle.stop D.left)
    (J := fun _ => betaChi) hb (fun _ => hb)
    (region_disjoint (hd.mono_right D.face_upper)) hF hf he hi hm
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  calc
    _ ≤ (2*M)^2 * (coupled T betaChi V V / Z) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h hz.le
    _ ≤ (2*M)^2 * (100 * (y^2)^2 * m^2) := mul_le_mul_of_nonneg_left
      (D.deviation_bound hA hd hu hc hy hy') (sq_nonneg _)
    _ = _ := by ring

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
