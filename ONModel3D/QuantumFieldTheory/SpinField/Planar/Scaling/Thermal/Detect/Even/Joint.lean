module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Marginal
import Mathlib.Tactic.Linarith

/-!
# Fourth-power cost for paired pins

Averaging the two opposite orientations cancels the first harmonic.
Subtracting the free half marginal then costs only the square of the
change in this marginal.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Even
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {β : ℝ}

private theorem exp_square {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    Real.exp (2 * x ^ 2) ≤ 1 + 8 * x ^ 2 := by
  have h₁ : 2 * x ^ 2 ≤ 1 / 2 := by nlinarith
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(2 * x ^ 2)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(2 * x ^ 2))) (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg x), sq_nonneg x]

private theorem pair_error {y a b m : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hm : 0 ≤ m) (hl : m ≤ b) (hu : b ≤ (1 + 8*y^2) * m)
    (ha : a ≤ 2 * (Real.exp (2 * (y^2)^2) * (b*b))) :
    a/2 - 2*m*b + m^2 ≤ 100 * (y^2)^2 * m^2 := by
  have he := exp_square (sq_nonneg y) (by nlinarith)
  have h₁ : b ≤ 2*m := hu.trans (mul_le_mul_of_nonneg_right (by nlinarith) hm)
  have h₂ : b-m ≤ 8*y^2*m := by linarith
  have h₃ := pow_le_pow_left₀ (sub_nonneg.mpr hl) h₂ 2
  have h₄ := pow_le_pow_left₀ (hm.trans hl) h₁ 2
  have h₅ := mul_le_mul_of_nonneg_right he (mul_self_nonneg b)
  have h₆ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg (y^2))
  linarith only [ha, h₃, h₅, h₆, mul_nonneg (sq_nonneg (y^2)) (sq_nonneg m)]

namespace Half

open Stress.Fixed.Construction.Displacement.Even.Half

variable (D : Half) {A : Finset Site} {y : ℝ}

theorem joint_negative (hA : A ⊆ D.left) (ha : Disjoint A D.face) :
    joint (region D.full A) (region D.full (A.image D.flip)) (siteWeight β D.full)
        1 (fun _ => -1) =
      coupled (region D.left D.face) β
        (pinnedWeight (region D.left A) (siteWeight β D.left))
        (fun z => pinnedWeight (region D.left A) (siteWeight β D.left) (-z)) := by
  have hf (z : ↥D.left → Circle) :
      fixAngles (region D.left A) (fun _ => -1) z = -fixAngles (region D.left A) 1 (-z) := by
    funext i
    by_cases hi : i.val ∈ A <;> simp [fixAngles, hi]
  have h := (Half.joint_coupled (β := β) D) hA hA ha ha 1 (-1)
  simp only [hf, siteWeight, graph_neg] at h
  exact h

theorem paired_bound [Coupling β] (hA : A ⊆ D.left) (ha : Disjoint A D.face)
    (hc : Angle.UniformCross D.full A (A.image D.flip) (y^2)) :
    let P := pinnedWeight (region D.left A) (siteWeight β D.left)
    let b := marginal (region D.full A) (siteWeight β D.full) 1
    let T := region D.left D.face
    (coupled T β P P + coupled T β P (fun z => P (-z))) /
      (∫ u, siteWeight β D.full u ∂XY.product ↥D.full) ≤
      2 * (Real.exp (2 * (y^2)^2) * (b*b)) := by
  have hd : Disjoint A (A.image D.flip) := D.disjoint.mono hA (Finset.image_subset_image hA)
  have h := Tube.paired_upper (region_disjoint hd) (Hole.kept_nonneg (β := β) _ _)
    (Hole.kept_cross (β := β) hd hc D.full) 1
  rw [Hole.kept_full] at h
  have he : marginal (region D.full (A.image D.flip)) (siteWeight β D.full) 1 =
      marginal (region D.full A) (siteWeight β D.full) 1 := by
    rw [marginal, marginal, (Half.pinned_right D) hA ha]
  intro P b T
  rw [← (Half.joint_negative D) hA ha,
    show coupled T β P P = joint (region D.full A) (region D.full (A.image D.flip))
      (siteWeight β D.full) 1 1 from ((Half.joint_coupled D) hA hA ha ha 1 1).symm]
  unfold b
  conv_rhs => arg 2; arg 2; arg 2; rw [← he]
  exact h

theorem deviation_bound [Coupling β] (hA : A ⊆ D.left) (hd : Disjoint A D.upper)
    (hu : Angle.UniformCross D.full A D.upper y)
    (hc : Angle.UniformCross D.full A (A.image D.flip) (y^2))
    (hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    let P := deviation (region D.left A) (siteWeight β D.left)
    let m := marginal (region D.left A) (siteWeight β D.left) 1
    coupled (region D.left D.face) β P P /
      (∫ u, siteWeight β D.full u ∂XY.product ↥D.full) ≤ 100 * (y^2)^2 * m^2 := by
  have ha := hd.mono_right D.face_upper
  have hw := continuous_siteWeight (β := β) D.left
  have hm := marginal_pos (region D.left A) hw (graphWeight_pos _ _ _) 1
  have hZ := total_pos (continuous_siteWeight (β := β) D.full) (graphWeight_pos _ _ _)
  intro P m
  unfold P
  rw [deviation_square _ _ _ hw (graph_neg _ _ _)]
  rw [← (Half.pinned_left D) hA ha, ← (Half.partition D), add_div, sub_div, div_right_comm,
      mul_div_assoc,
    mul_div_assoc, div_self hZ.ne', mul_one]
  exact pair_error hy hy' hm.le ((Half.marginal_lower (β := β) D) A) ((Half.marginal_upper
      (β := β) D) hd hu hy')
    ((Half.paired_bound (β := β) D) hA ha hc)

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even
end
