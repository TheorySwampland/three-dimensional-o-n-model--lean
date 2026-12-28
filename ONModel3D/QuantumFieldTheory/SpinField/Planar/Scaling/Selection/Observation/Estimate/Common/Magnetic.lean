module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Allowance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative

/-! The super-three-halves lower mass growth controls each magnetic
leg. On a pair this leaves half a power for the common shell loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Cover
open Thermal.Dose.Transport (magnet magnet_sq magnet_pos)

variable {ν : Law} {A : ℝ}

def Magnetic (ν : Law) (A : ℝ) : Prop :=
  ∀ {a : Spacing} {θ l : ℕ}, a.val ≤ 1 → 1 ≤ θ → θ ≤ l → l ≤ meshRadius a →
    magnet ν l ^ 2 ≤ A * ((a.val * θ)⁻¹)^(3/2:ℝ) * Singular.unit ν a ^ 2

theorem magnetic (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A : ℝ, 0 < A ∧ Magnetic ν A := by
  obtain ⟨δ,c,C,hδ,_,hc,_,h⟩ := (Current.Twist.contact_bounds hν).growth
  refine ⟨c⁻¹,by positivity,?_⟩
  intro a θ l ha hθ hl hR
  let R := meshRadius a
  have ha' : 0 < a.val := a.property
  have hl' : 1 ≤ l := hθ.trans hl
  have hl₀ : (0:ℝ) < l := by exact_mod_cast hl'
  have hr : 1 ≤ R := hl'.trans hR
  have h₀ : 1 ≤ (R:ℝ)/l := (one_le_div hl₀).mpr (Nat.cast_le.mpr hR)
  have h₁ : c * ((R:ℝ)/l)^(3/2:ℝ) ≤ boxSum ν R / boxSum ν l :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₀
      (le_add_of_nonneg_right hδ.le)) hc.le).trans (h l R hl' hR).1
  have h₂ := inv_anti₀ (by positivity) h₁
  rw [inv_div,mul_inv,← Real.inv_rpow (by positivity),inv_div] at h₂
  have h₃ := Record.Axis.density_of_ratio (Qualification.regular hν) hl' hr h₂
  rw [show (3:ℝ) - 3/2 = 3/2 by norm_num] at h₃
  have hb : (R:ℝ) ≤ a.val⁻¹ := by
    unfold R
    rw [meshRadius_eq_floor ha]
    exact Nat.floor_le (by positivity)
  have h₄ : (R:ℝ)/l ≤ (a.val * θ)⁻¹ := by
    rw [mul_inv,← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) hb
      (by exact_mod_cast (show 0 < θ by omega)) (by exact_mod_cast hl)
  rw [magnet_sq hν hl',Singular.unit_sq hν]
  have hx := Threshold.boxDensity_pos hν hr
  exact h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h₄ (by norm_num)) (by positivity)) hx.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
