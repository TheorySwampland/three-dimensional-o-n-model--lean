module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Residue

/-! A uniform boundary estimate for a single positive-residue quotient. The two real points on the circle are suppressed by the vanishing factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

theorem distance (hr : 1 ≤ ‖z‖) (a : ℝ) :
    |z.im| * ‖I-(a:ℂ)‖ ≤ 3*‖z‖*‖z-a‖ := by
  have ha : |z.im| ≤ ‖z-a‖ := by simpa using Complex.abs_im_le_norm (z-a)
  have hb := Complex.abs_im_le_norm z
  have hi : ‖I-z‖ ≤ 2*‖z‖ :=
    (norm_sub_le ..).trans (by rw [Complex.norm_I];linarith)
  have hl := norm_add_le (I-z) (z-(a:ℂ))
  rw [sub_add_sub_cancel] at hl
  calc
    _ ≤ |z.im| * (2*‖z‖ + ‖z-a‖) := mul_le_mul_of_nonneg_left
      (hl.trans (by gcongr)) (abs_nonneg _)
    _ ≤ ‖z-a‖ * (2*‖z‖) + ‖z‖ * ‖z-a‖ := by rw [mul_add];gcongr
    _ = _ := by ring

theorem single (hz : z.im ≠ 0) (hr : 1 ≤ ‖z‖) (a : ℝ) (hs : 0 ≤ s) :
    |z.im| * ‖(s:ℂ)/(z-a) - (s:ℂ)/(I-a)‖ ≤ 6*‖z‖^2 * (s / ‖I-a‖^2) := by
  have ha : 0 < ‖I-(a:ℂ)‖ := norm_pos_iff.mpr (sub_ne (by simp) _)
  have hb : 0 < ‖z-(a:ℂ)‖ := norm_pos_iff.mpr (sub_ne hz _)
  have he : (s:ℂ)/(z-a) - (s:ℂ)/(I-a) = s*(I-z) / ((z-a)*(I-a)) := by
    field_simp [sub_ne hz a,sub_ne (z := I) (by simp) a]
    ring
  rw [he,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  have hi : ‖I-z‖ ≤ 2*‖z‖ := (norm_sub_le ..).trans (by rw [Complex.norm_I];linarith)
  field_simp
  have hh := mul_le_mul (distance hr a) hi (norm_nonneg _) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hh hs]

theorem quotient (hs : p.Splits) (hp : p ≠ 0) (h : Resolves p q)
    (hz : z.im ≠ 0) (hr : 1 ≤ ‖z‖) :
    |z.im| * ‖read q z / read p z‖ ≤ 7*‖z‖^2 * ‖read q I / read p I‖ := by
  obtain ⟨w,hw,he⟩ := h
  have hv : |z.im| * ‖read q z / read p z - read q I / read p I‖ ≤
      6*‖z‖^2 * ‖read q I / read p I‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (normalizer hs hp he) (by positivity))
    rw [fraction (nonreal hs hp hz) hz he,fraction (nonreal hs hp (z := I) (by simp))
      (by simp) he,← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (abs_nonneg _)).trans ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => single hz hr a (hw a ha)
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (read q I / read p I))
    (abs_nonneg _)).trans ?_
  rw [mul_add]
  have hu : |z.im| ≤ ‖z‖^2 := (Complex.abs_im_le_norm z).trans (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right hu (norm_nonneg (read q I / read p I))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
