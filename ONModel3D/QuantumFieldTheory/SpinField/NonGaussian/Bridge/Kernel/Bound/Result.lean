module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Determinant
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Free

/-! The two directed estimates of `switch/window.md` (4) at fixed
background `0 - y`. The denominators are positive at every positive
coupling by a finite path comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory StatisticalMechanics.PhaseDiagram XY

variable {β : ℝ}

theorem deficit_nonneg (hβ : 0 ≤ β) (o z x y : Site) :
    0 ≤ deficit (freeState β) o z x y := by
  have h := freeState_four_wick hβ o z x y
  simp only [← inner_eq,integral_spin_inner_eq (freeState_stationary hβ)] at h
  exact sub_nonneg.mpr h

theorem background_nonneg (hβ : 0 < β) (y z x : Site) :
    0 ≤ background (freeState β) y z x :=
  div_nonneg (fourPoint_nonneg hβ.le _ _ _ _) (Arm.spinTwoPoint_pos hβ y).le

/-- The upper comparison with the exact loss of the complex Wick bound. -/
theorem background_eq_sub_deficit (hβ : 0 < β) (y z x : Site) :
    background (freeState β) y z x =
      spinTwoPoint (freeState β) (x-z) +
      spinTwoPoint (freeState β) x * spinTwoPoint (freeState β) (y-z) /
        spinTwoPoint (freeState β) y -
      deficit (freeState β) 0 z x y / spinTwoPoint (freeState β) y := by
  rw [background,deficit,sub_zero,sub_zero,sub_div,add_div,
    mul_div_cancel_left₀ _ (Arm.spinTwoPoint_pos hβ y).ne']
  ring

theorem background_upper (hβ : 0 < β) (y z x : Site) :
    background (freeState β) y z x ≤
      spinTwoPoint (freeState β) (x-z) +
      spinTwoPoint (freeState β) x * spinTwoPoint (freeState β) (y-z) /
        spinTwoPoint (freeState β) y := by
  rw [background_eq_sub_deficit hβ]
  exact sub_le_self _ (div_nonneg (deficit_nonneg hβ.le _ _ _ _) (Arm.spinTwoPoint_pos hβ y).le)

/-- Switch to the opposite orientation only in the second cosine term. -/
theorem background_lower (hβ : 0 < β) (y z x : Site) :
    spinTwoPoint (freeState β) (x-z) -
      spinTwoPoint (freeState β) z * spinTwoPoint (freeState β) (y-x) /
        spinTwoPoint (freeState β) y ≤ background (freeState β) y z x := by
  have h := fourPoint_add_lower hβ.le 0 z x y
  have hw := deficit_nonneg hβ.le 0 x z y
  have he := spinTwoPoint_neg (freeState_stationary hβ.le) (x-z)
  rw [neg_sub] at he
  rw [sub_zero] at h
  rw [deficit,sub_zero,sub_zero,he] at hw
  have hy := Arm.spinTwoPoint_pos hβ y
  rw [background,le_div_iff₀ hy,sub_mul,div_mul_cancel₀ _ hy.ne']
  linarith only [h,hw]

/-- Switching gives the same crossed product as in the upper bound. -/
theorem background_abs_determinant (hβ : 0 < β) (y z x : Site) :
    |spinTwoPoint (freeState β) (x-z) -
      spinTwoPoint (freeState β) x * spinTwoPoint (freeState β) (y-z) /
        spinTwoPoint (freeState β) y| ≤ background (freeState β) y z x := by
  have hy := Arm.spinTwoPoint_pos hβ y
  have h := fourPoint_determinant hβ.le 0 z x y
  rw [sub_zero,sub_zero] at h
  have hd := div_le_div_of_nonneg_right h hy.le
  have he (a : ℝ) :
      |a| / spinTwoPoint (freeState β) y = |a / spinTwoPoint (freeState β) y| := by
    rw [abs_div,abs_of_pos hy]
  rw [he,sub_div,mul_div_cancel_left₀ _ hy.ne'] at hd
  exact hd

theorem background_determinant (hβ : 0 < β) (y z x : Site) :
    spinTwoPoint (freeState β) (x-z) -
      spinTwoPoint (freeState β) x * spinTwoPoint (freeState β) (y-z) /
        spinTwoPoint (freeState β) y ≤ background (freeState β) y z x :=
  (le_abs_self _).trans (background_abs_determinant hβ y z x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
