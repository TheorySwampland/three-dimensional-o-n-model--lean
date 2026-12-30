module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Seam
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The centers and radii of the two extreme arcs give a depth
function with Lipschitz constant one. Their offsets are again true
circles at positive distance from their centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


def height (p : ℝ) := 1 / (2*slope p 12)

def pole (p e : ℝ) : ℂ := ⟨0, e*height p⟩

def span (p : ℝ) := √(height p ^ 2 + p^2)

theorem slope_pos (hp : p ∈ Chord.small) : 0 < slope p 12 := by
  linarith only [slope_lower hp right_angle (by norm_num)]

theorem height_mem (hp : p ∈ Chord.small) : height p ∈ Icc (1/16:ℝ) (1/12) := by
  have hh := slope_pos hp
  constructor
  · rw [height,le_div_iff₀ (by positivity)]
    linarith only [(abs_le.mp (slope_le hp right_angle)).2]
  rw [height,div_le_iff₀ (by positivity)]
  linarith only [slope_lower hp right_angle (by norm_num)]

theorem height_eq (hp : p ∈ Chord.small) : 2*height p*slope p 12 = 1 := by
  have hh := slope_pos hp
  unfold height
  field_simp

theorem height_pos (hp : p ∈ Chord.small) : 0 < height p :=
  (by norm_num : (0:ℝ) < 1/16).trans_le (height_mem hp).1

theorem span_sq (p : ℝ) : span p ^ 2 = height p^2+p^2 :=
  Real.sq_sqrt (by positivity)

theorem height_span (p : ℝ) : height p ≤ span p :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg p))

theorem span_pos (hp : p ∈ Chord.small) : 0 < span p :=
  (height_pos hp).trans_le (height_span _)

theorem span_le (hp : p ∈ Chord.small) : span p ≤ 1/8 := by
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  linarith only [pow_le_pow_left₀ (height_pos hp).le (height_mem hp).2 2,
    pow_le_pow_left₀ hp.1.le (short hp) 2]

theorem dist_pole (p : ℝ) (he : |e| = 1) (z : ℂ) :
    dist z (pole p e)^2 =
      span p ^ 2 + (‖z‖ ^ 2 - p^2) - 2*height p*(e*z.im) := by
  rw [span_sq,dist_eq_norm,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp only [pole,sub_zero]
  have he' : e^2 = 1 := by rw [← sq_abs,he,one_pow]
  linarith only [congrArg (fun x => x * height p^2) he']

theorem lower_pole (hp : p ∈ Chord.small) (z : ℂ) :
    dist z (pole p 1)^2 - span p ^ 2 = 2*height p*Chord.value p (-12) z := by
  rw [dist_pole p abs_one,Chord.value,slope_neg]
  linarith only [congrArg (fun x => x*(p^2-‖z‖^2)) (height_eq hp)]

theorem upper_pole (hp : p ∈ Chord.small) (z : ℂ) :
    span p ^ 2 - dist z (pole p (-1))^2 = 2*height p*Chord.value p 12 z := by
  rw [dist_pole p (by norm_num : |(-1:ℝ)| = 1),Chord.value]
  linarith only [congrArg (fun x => x*(p^2-‖z‖^2)) (height_eq hp)]

theorem lower_mem (hp : p ∈ Chord.small) (hz : z ∈ domain p) :
    z ∈ Chord.cap p (-12) ↔ span p < dist z (pole p 1) := by
  change z ∈ domain p ∧ 0 < Chord.value p (-12) z ↔ _
  rw [and_iff_right hz,← mul_lt_mul_iff_right₀ (show 0 < 2*height p from
    mul_pos (by norm_num) (height_pos hp)),mul_zero,← lower_pole hp,
    sub_pos,sq_lt_sq₀ (span_pos hp).le dist_nonneg]

theorem upper_mem (hp : p ∈ Chord.small) (hz : z ∈ domain p) :
    z ∈ Chord.cap p 12 ↔ dist z (pole p (-1)) < span p := by
  change z ∈ domain p ∧ 0 < Chord.value p 12 z ↔ _
  rw [and_iff_right hz,← mul_lt_mul_iff_right₀ (show 0 < 2*height p from
    mul_pos (by norm_num) (height_pos hp)),mul_zero,← upper_pole hp,
    sub_pos,sq_lt_sq₀ dist_nonneg (span_pos hp).le]

theorem norm_pole (hp : p ∈ Chord.small) (he : |e| = 1) : ‖pole p e‖ = height p := by
  have h := dist_pole p he 0
  rw [dist_zero_left,span_sq,Complex.zero_im,norm_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (height_pos hp).le).mp (by linarith only [h])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
