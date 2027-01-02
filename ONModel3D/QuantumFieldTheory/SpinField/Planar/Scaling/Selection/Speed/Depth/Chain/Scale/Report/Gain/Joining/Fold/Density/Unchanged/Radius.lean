module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.PanelCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One radius for an entire measured record controls its density, every leg and the factors used in a direction derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged

open Finset Real Filter WordJet PowerSeries
open scoped Classical Topology

variable {k j d r : ℕ} {H B ε : ℝ} {a b f : Direction}

theorem higher (hH : 1 ≤ H) (hf : testNorm k 1 f ≤ H) :
    testNorm k (8*H)⁻¹ (f-C (coeff 0 f)) ≤ 1/8 := by
  have hp := zero_lt_one.trans_le hH
  have hs : 1 ≤ 8*H := one_le_mul_of_one_le_of_one_le (by norm_num) hH
  refine (test_positive (inv_nonneg.mpr (zero_le_one.trans hs)) (inv_le_one_of_one_le₀ hs) k f).trans ?_
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < 8*H)]
  linarith only [hf]

theorem center (hH : 1 ≤ H) (hf : testNorm k 1 f ≤ H) (h₀ : |coeff 0 f| ≤ B) :
    testNorm k (8*H)⁻¹ f ≤ B+1 := by
  refine (sub_add_bound _ _ (C (coeff 0 f))).trans ?_
  refine (add_le_add (higher hH hf) (show testNorm k (8*H)⁻¹ (C (coeff 0 f)) ≤ B from ?_)).trans
    (by linarith)
  rw [testNorm,radius_C,realNorm_eq]; exact h₀

theorem near (hH : 1 ≤ H) (hf : testNorm k 1 f ≤ H) (h₀ : coeff 0 f = 1) :
    testNorm k (8*H)⁻¹ (1-f) ≤ 1/8 := by
  have h := higher hH hf
  rw [h₀,map_one,← neg_sub,map_neg_eq_map] at h
  exact h

theorem invert {s : ℝ} (h₀ : coeff 0 f = 1) (h : testNorm k s (1-f) ≤ 1/2) :
    testNorm k s f⁻¹ ≤ 2 := by
  have hc : constantCoeff f ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,h₀]; exact one_ne_zero
  have hh := cancel_near_one h f⁻¹
  rwa [PowerSeries.mul_inv_cancel _ hc,test_one,mul_one] at hh

theorem invert_product (hH : 1 ≤ H) (ha : testNorm k 1 a ≤ H) (hb : testNorm k 1 b ≤ H)
    (h₀ : coeff 0 a = 1) (h₁ : coeff 0 b = 1) :
    testNorm k (8*H)⁻¹ (a*b)⁻¹ ≤ 2 := by
  have hc : coeff 0 (a*b) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,h₀,h₁,one_mul]
  have hr := center hH ha (B := 1) (by rw [h₀,abs_one])
  refine invert hc ?_
  rw [show 1-a*b = (1-a)+a*(1-b) by ring]
  exact (map_add_le_add ..).trans ((add_le_add (near hH ha h₀)
    ((map_mul_le_mul ..).trans (mul_le_mul hr (near hH hb h₁)
      (apply_nonneg ..) (by norm_num)))).trans (by norm_num))

theorem leg_size {v : WordJet.Leg} (h : v.size k 1 ≤ H) :
    testNorm k 1 v.d ≤ H ∧ testNorm k 1 v.u ≤ H ∧ testNorm k 1 v.f ≤ H := by
  rw [WordJet.Leg.size,one_pow] at h
  change 16*(testNorm k 1 v.d + testNorm k 1 v.u + testNorm k 1 v.f) ≤ H at h
  have h₁ := apply_nonneg (testNorm k 1) v.d
  have h₂ := apply_nonneg (testNorm k 1) v.u
  have h₃ := apply_nonneg (testNorm k 1) v.f
  exact ⟨by linarith,by linarith,by linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged
end
