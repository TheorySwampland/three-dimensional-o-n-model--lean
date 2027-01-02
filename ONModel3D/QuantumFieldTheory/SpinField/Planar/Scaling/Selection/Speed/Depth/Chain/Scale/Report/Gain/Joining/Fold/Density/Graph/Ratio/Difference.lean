module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the ratio using the inverse bound for the observed denominator. This also proves that the measured denominator is a unit before it is used for the change of reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open WordJet PowerSeries
open Real (exp)
open scoped Classical

variable {X Y U V P Q r r' : Direction} {k : ℕ} {A B H δ : ℝ}

theorem nonzero (hy : constantCoeff Y ≠ 0) (hb : testNorm k 1 Y⁻¹ ≤ B)
    (hv : testNorm k 1 (Y-V) ≤ δ) (hs : 2*δ*B ≤ 1) : constantCoeff V ≠ 0 := by
  intro hz
  have hδ := (apply_nonneg ..).trans hv
  have hh := (test_constant k 1 ((Y-V)*Y⁻¹)).trans
    ((map_mul_le_mul ..).trans (mul_le_mul hv hb (apply_nonneg ..) hδ))
  rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_sub,hz,sub_zero,constantCoeff_inv,
    mul_inv_cancel₀ hy,abs_one] at hh
  linarith only [hh,hs]

theorem difference (hy : constantCoeff Y ≠ 0) (hB : 1 ≤ B)
    (ha : testNorm k 1 X ≤ B) (hb : testNorm k 1 Y⁻¹ ≤ B)
    (hu : testNorm k 1 (X-U) ≤ δ) (hv : testNorm k 1 (Y-V) ≤ δ)
    (hs : 2*δ*B ≤ 1) (he : U = Q*V) :
    testNorm k 1 (X*Y⁻¹-Q) ≤ 4*δ*B^3 := by
  have hδ := (apply_nonneg ..).trans hu
  have hp := zero_le_one.trans hB
  let D := testNorm k 1 (X*Y⁻¹-Q)
  have hd : 0 ≤ D := apply_nonneg ..
  have hh : testNorm k 1 Q ≤ B*B+D := by
    have ht := map_sub_le_add (testNorm k 1) (X*Y⁻¹) (X*Y⁻¹-Q)
    rw [sub_sub_cancel] at ht
    exact ht.trans (add_le_add ((map_mul_le_mul ..).trans
      (mul_le_mul ha hb (apply_nonneg ..) hp)) le_rfl)
  have h₀ : X*Y⁻¹-Q = ((X-U)-Q*(Y-V))*Y⁻¹ := by
    rw [he,show X-Q*V-Q*(Y-V) = X-Q*Y by ring,sub_mul,mul_assoc Q,
      PowerSeries.mul_inv_cancel _ hy,mul_one]
  have h₁ : D ≤ (δ+(B*B+D)*δ)*B := by
    change testNorm k 1 (X*Y⁻¹-Q) ≤ _
    conv_lhs => rw [h₀]
    refine (map_mul_le_mul ..).trans (mul_le_mul
      ((map_sub_le_add ..).trans (add_le_add hu ?_)) hb (apply_nonneg ..) ?_)
    · exact (map_mul_le_mul ..).trans (mul_le_mul hh hv (apply_nonneg ..)
        (add_nonneg (mul_nonneg hp hp) hd))
    exact add_nonneg hδ (mul_nonneg (add_nonneg (mul_nonneg hp hp) hd) hδ)
  have h₂ := mul_le_mul_of_nonneg_right hs hd
  have h₃ := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hB hB)
    (mul_nonneg hδ hp)
  change D ≤ _
  linarith only [h₁,h₂,h₃]

theorem calibrated (hy : constantCoeff Y ≠ 0) (hB : 1 ≤ B)
    (ha : testNorm k 1 X ≤ B) (hb : testNorm k 1 Y⁻¹ ≤ B)
    (hu : testNorm k 1 (X-P*(r*Q)) ≤ δ) (hv : testNorm k 1 (Y-P*(r'*Q)) ≤ δ)
    (hs : 2*δ*B ≤ 1) :
    constantCoeff r' ≠ 0 ∧ testNorm k 1 (X*Y⁻¹-r*r'⁻¹) ≤ 4*δ*B^3 := by
  have hr : constantCoeff r' ≠ 0 := by
    intro h
    apply nonzero hy hb hv hs
    rw [map_mul,map_mul,h,zero_mul,mul_zero]
  exact ⟨hr,difference hy hB ha hb hu hv hs (cancel hr P Q)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
