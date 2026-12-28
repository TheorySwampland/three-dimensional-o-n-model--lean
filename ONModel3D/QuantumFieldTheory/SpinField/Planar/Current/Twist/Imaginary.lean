module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Gauge

/-! Screening of an arbitrary imaginary source on a finite XY graph.
Every real phase profile is allowed, including profiles with ties. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open StatisticalMechanics Susceptibility
open Stiffness.Slab (kernel kernel_anti)
open Imaginary

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J : E → ℝ} {w f : V → ℝ}

/-- The logarithmic gain of a gradient tilt is bounded above by the
transverse kernel in the real field, at the same bond strengths. -/
theorem gradient_screen (hu : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x)
    (φ : V → ℝ) :
    Real.log (Ray.tilt u v J w (fun e => φ (v e) - φ (u e))) ≤
      (∑ x, ∑ y, w x * w y * kernel (N := 2) 0 1 u v J w x y *
        (Real.cosh (φ x - φ y) - 1)) / 2 := by
  let R : Average.Rotor V E := ⟨u,v,J,w,hu,hJ,hw⟩
  obtain ⟨a,ha⟩ := (Set.finite_range φ).bddBelow
  have h := log_source_le R φ (a := a) (fun x => ha ⟨x,rfl⟩)
  rw [gauge_constant,← Real.log_div (Z_pos R φ 1).ne' (R.Z_pos 1).ne',
    gauge_ratio] at h
  exact h

/-- A smaller nonnegative field suffices for the kernel in the upper
bound. The endpoint factors keep the full source strengths. -/
theorem gradient_screen_of_le (hu : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e)
    (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, f x ≤ w x) (φ : V → ℝ) :
    Real.log (Ray.tilt u v J w (fun e => φ (v e) - φ (u e))) ≤
      (∑ x, ∑ y, w x * w y * kernel (N := 2) 0 1 u v J f x y *
        (Real.cosh (φ x - φ y) - 1)) / 2 := by
  have hn := fun x => (hf x).trans (hw x)
  refine (gradient_screen hu hJ hn φ).trans (div_le_div_of_nonneg_right ?_ zero_le_two)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hn x) (hn y)))
      (sub_nonneg.mpr (Real.one_le_cosh _))
  exact kernel_anti (by decide) (by decide) (by decide) hJ hf hw x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
