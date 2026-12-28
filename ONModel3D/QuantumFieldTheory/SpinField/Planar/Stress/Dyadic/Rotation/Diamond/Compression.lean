module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Definition
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Regularizing the half-plane variables inside a compact set -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

open Critical.Rotation (rightPlane)
variable {z w : ℂ} {ε : ℝ}

/-- Its inverse, wherever defined, is the same fractional map at -ε. -/
def shift (ε : ℝ) (z : ℂ) := (z + ε) / (1 + ε * z)

def cap (ε : ℝ) : Set ℂ := Metric.closedBall 0 ε⁻¹ ∩ {z | ε ≤ z.re}

theorem cap_compact (ε : ℝ) : IsCompact (cap ε) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)

theorem cap_subset (he : 0 < ε) : cap ε ⊆ rightPlane := fun _ h => he.trans_le h.2

theorem shift_ne (he : 0 < ε) (hz : 0 ≤ z.re) : 1 + (ε : ℂ)*z ≠ 0 := by
  intro h
  have ht : 0 < (1 + (ε:ℂ)*z).re := by
    simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    positivity
  rw [h, zero_re] at ht
  exact lt_irrefl _ ht

theorem shift_mem (he : 0 < ε) (he' : ε < 1) (hz : 0 ≤ z.re) : shift ε z ∈ cap ε := by
  have h₀ := normSq_pos.mpr (shift_ne he hz)
  have h₁ : 0 ≤ 1 - ε^2 := sub_nonneg.mpr (pow_le_one₀ he.le he'.le)
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_sq_le_sq _ (by positivity)
    rw [← normSq_eq_norm_sq, shift, normSq_div, div_le_iff₀ h₀, inv_pow,
      le_inv_mul_iff₀ (sq_pos_of_pos he)]
    have hh : 0 ≤ (1-ε^2)*(1 + ε^2 + 2*ε*z.re) := mul_nonneg h₁ (by positivity)
    simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      ofReal_re, ofReal_im]
    linarith only [hh]
  · change ε ≤ (shift ε z).re
    rw [shift, div_re, ← add_div, le_div_iff₀ h₀]
    have hh : 0 ≤ (1-ε^2)*(z.re + ε*(z.re^2 + z.im^2)) := mul_nonneg h₁ (by positivity)
    simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      ofReal_re, ofReal_im]
    linarith only [hh]

theorem shift_diff (h : 1 + (ε:ℂ)*z ≠ 0) : DifferentiableAt ℂ (shift ε) z :=
  (differentiableAt_id.add (differentiableAt_const _)).div
    ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)) h

theorem shift_continuousAt (h : 1 + (ε:ℂ)*z ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ => shift p.1 p.2) (ε,z) := by
  unfold shift
  exact (continuous_snd.add (continuous_ofReal.comp continuous_fst)).continuousAt.div
    (continuous_const.add ((continuous_ofReal.comp continuous_fst).mul continuous_snd)).continuousAt h

theorem shift_real (ε x : ℝ) : ((shift ε x).re : ℂ) = shift ε x := by
  have h : shift ε x = (((x + ε) / (1 + ε * x) : ℝ) : ℂ) := by
    simp only [shift,ofReal_div,ofReal_add,ofReal_one,ofReal_mul]
  rw [h,ofReal_re]

theorem shift_zero (z : ℂ) : shift 0 z = z := by simp [shift]

theorem shift_inverse (he : 0 < ε) (h : 1 + ((-ε : ℝ) : ℂ)*z ≠ 0)
    (hz : 0 ≤ (shift (-ε) z).re) : shift ε (shift (-ε) z) = z := by
  change (shift (-ε) z + ε) / (1 + ε * shift (-ε) z) = z
  rw [div_eq_iff (shift_ne he hz)]
  have hq : shift (-ε) z * (1 + ((-ε:ℝ):ℂ)*z) = z + ((-ε:ℝ):ℂ) :=
    div_mul_cancel₀ _ h
  rw [ofReal_neg] at hq
  calc
    _ = shift (-ε) z * (1 + -(ε:ℂ) * z) + ε + z * (ε * shift (-ε) z) := by ring
    _ = _ := by rw [hq]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end
