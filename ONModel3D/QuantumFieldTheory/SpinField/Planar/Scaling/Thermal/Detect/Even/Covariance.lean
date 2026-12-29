module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Joint
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Ring

/-!
# The normalized reflection pairing for an even block

Centering by the mean in the free half-box gives an upper bound for
the covariance computed in the doubled box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Even
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S T : Finset I} {x y : E → I} {J : E → ℝ}
    {F G W : (I → Circle) → ℝ} {β M : ℝ}

open NonGaussian WallGate

namespace Half

open Stress.Fixed.Construction.Displacement.Even.Half

variable (D : Half) {A : Finset Site} {y : ℝ}

theorem centered_bound [Coupling β] (hA : A ⊆ D.left) (hd : Disjoint A D.upper)
    (hu : Angle.UniformCross D.full A D.upper y)
    (hc : Angle.UniformCross D.full A (A.image D.flip) (y^2))
    (hy : 0 ≤ y) (hy' : y ≤ 1/4) {F : (↥D.left → Circle) → ℝ}
    (hF : Continuous F) (hf : DependsOn F (region D.left A : Set ↥D.left))
    (he : ∀ z, F (-z) = F z) (hi : ∀ z, F z⁻¹ = F z) (hm : ∀ z, |F z| ≤ M) :
    let W := siteWeight β D.left
    let Z := ∫ u, siteWeight β D.full u ∂XY.product ↥D.full
    let T := region D.left D.face
    coupled T β (centeredWeight F W) (centeredWeight F W) / Z ≤ (20 * y^2 * M)^2 := by
  intro W Z T
  let V := deviation (region D.left A) W
  let m := marginal (region D.left A) W 1
  have hp : 0 < m := marginal_pos _ (continuous_siteWeight _) (graphWeight_pos _ _ _) _
  have hz : 0 < Z := total_pos (continuous_siteWeight _) (graphWeight_pos _ _ _)
  have hb := (coupling_pos β).le
  have h := paired_centered (x := Angle.start D.left) (y := Angle.stop D.left)
    (J := fun _ => β) hb (fun _ => hb)
    (region_disjoint (hd.mono_right D.face_upper)) hF hf he hi hm
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  calc
    _ ≤ (2*M)^2 * (coupled T β V V / Z) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h hz.le
    _ ≤ (2*M)^2 * (100 * (y^2)^2 * m^2) := mul_le_mul_of_nonneg_left
      ((Half.deviation_bound D) hA hd hu hc hy hy') (sq_nonneg _)
    _ = _ := by ring

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even
end
