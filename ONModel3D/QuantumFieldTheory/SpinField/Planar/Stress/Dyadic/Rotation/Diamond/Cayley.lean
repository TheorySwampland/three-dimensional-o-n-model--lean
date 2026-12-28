module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Definition
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Cayley coordinates for the open strip of a lattice momentum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

open Critical.Rotation (rightPlane)
variable {z w : ℂ} {ε : ℝ}

def phase (q : ℂ) : ℂ := exp (q / 2 * I)

def chart (q : ℂ) : ℂ := ((1 - phase q) * I) / (phase q + 1)

def back (z : ℂ) : ℂ := (1 + I * z) / (1 - I * z)

def angle (z : ℂ) : ℂ := -2 * I * log (back z)

theorem phase_im (z : ℂ) :
    (phase z).im = Real.exp (-(z.im / 2)) * Real.sin (z.re / 2) := by
  rw [phase, exp_im, mul_I_re, mul_I_im, div_ofNat_re, div_ofNat_im]

theorem phase_norm (z : ℂ) : normSq (phase z) = Real.exp (-z.im) := by
  rw [normSq_eq_norm_sq, phase, norm_exp, mul_I_re, div_ofNat_im, sq,
    ← Real.exp_add, show -(z.im/2) + -(z.im/2) = -z.im by ring]

theorem phase_positive (hz : z ∈ slit) : 0 < (phase z).im := by
  rw [phase_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (half_pos hz.1) (by linarith only [hz.2]))

theorem phase_ne (hz : z ∈ slit) : phase z + 1 ≠ 0 := by
  intro he
  have hn : 0 < (phase z + 1).im := by simpa using phase_positive hz
  rw [he, zero_im] at hn
  exact lt_irrefl _ hn

theorem chart_re (z : ℂ) :
    (chart z).re = 2 * (phase z).im / normSq (phase z + 1) := by
  rw [chart, div_re, ← add_div]
  simp only [mul_I_re, mul_I_im, add_re, add_im, sub_re, sub_im, one_re, one_im]
  ring

theorem chart_im (z : ℂ) :
    (chart z).im = (1 - normSq (phase z)) / normSq (phase z + 1) := by
  rw [chart, div_im, ← sub_div, normSq_apply (phase z)]
  simp only [mul_I_re, mul_I_im, add_re, add_im, sub_re, sub_im, one_re, one_im]
  ring

theorem chart_mem (hz : z ∈ slit) : chart z ∈ rightPlane := by
  change 0 < (chart z).re
  rw [chart_re]
  exact div_pos (mul_pos zero_lt_two (phase_positive hz)) (normSq_pos.mpr (phase_ne hz))

theorem chart_diff (hz : z ∈ slit) : DifferentiableAt ℂ chart z := by
  have hp : DifferentiableAt ℂ phase z := by unfold phase; fun_prop
  exact (((differentiableAt_const _).sub hp).mul (differentiableAt_const _)).div
    (hp.add (differentiableAt_const _)) (phase_ne hz)

theorem chart_real (x : ℝ) : ((chart x).re : ℂ) = chart x := by
  apply Complex.ext
  · rfl
  · rw [ofReal_im, chart_im, phase_norm, ofReal_im, neg_zero, Real.exp_zero, sub_self, zero_div]

theorem back_ne (hz : z ∈ rightPlane) : 1 - I * z ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [sub_im, one_im, mul_im, I_re, I_im, zero_mul, one_mul,
    zero_add, zero_sub, zero_im, neg_eq_zero] at hh
  exact (show 0 < z.re from hz).ne' hh

theorem back_positive (hz : z ∈ rightPlane) : 0 < (back z).im := by
  have he : (back z).im = 2 * z.re / normSq (1 - I * z) := by
    rw [back, div_im, ← sub_div]
    simp only [add_im, add_re, sub_im, sub_re, mul_re, mul_im, one_re, one_im, I_re, I_im]
    ring
  rw [he]
  exact div_pos (mul_pos zero_lt_two hz) (normSq_pos.mpr (back_ne hz))

theorem angle_mem (hz : z ∈ rightPlane) : angle z ∈ slit := by
  have hi := back_positive hz
  have hv : 0 < (back z).arg := lt_of_le_of_ne (arg_nonneg_iff.mpr hi.le)
    (fun h => hi.ne' (arg_eq_zero_iff.mp h.symm).2)
  have hu := arg_lt_pi_iff.mpr (Or.inr hi.ne')
  have he : (angle z).re = 2 * (back z).arg := by
    simp [angle, mul_re, mul_im, log_im]
  change 0 < (angle z).re ∧ (angle z).re < 2 * Real.pi
  rw [he]
  exact ⟨mul_pos zero_lt_two hv, mul_lt_mul_of_pos_left hu zero_lt_two⟩

theorem angle_diff (hz : z ∈ rightPlane) : DifferentiableAt ℂ angle z := by
  have hi : DifferentiableAt ℂ (fun w : ℂ => I * w) z :=
    (differentiableAt_const _).mul differentiableAt_id
  have hb : DifferentiableAt ℂ back z :=
    ((differentiableAt_const _).add hi).div ((differentiableAt_const _).sub hi) (back_ne hz)
  exact (differentiableAt_const _).mul
    ((differentiableAt_log (mem_slitPlane_iff.mpr (.inr (back_positive hz).ne'))).comp z hb)

theorem angle_real {x : ℝ} (hx : 0 < x) : ((angle x).re : ℂ) = angle x := by
  have he : normSq (1 + I * x) = normSq (1 - I * x) := by
    simp [normSq_apply]
  have hr : ‖back x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← normSq_eq_norm_sq, back, normSq_div, he,
      div_self (normSq_pos.mpr (back_ne (z := x) hx)).ne', one_pow]
  apply Complex.ext
  · rfl
  · simp [angle, mul_im, log_re, hr]

theorem back_chart (hz : z ∈ slit) : back (chart z) = phase z := by
  rw [back, div_eq_iff (back_ne (chart_mem hz)), chart]
  have he := phase_ne hz
  field_simp
  ring_nf
  simp [I_sq]
  ring

theorem angle_chart (hz : z ∈ slit) : angle (chart z) = z := by
  have ht : (z / 2 * I).im = z.re / 2 := by rw [mul_I_im, div_ofNat_re]
  rw [angle, back_chart hz, phase, log_exp (by rw [ht]; linarith only [hz.1, Real.pi_pos])
    (by rw [ht]; linarith only [hz.2])]
  rw [show -2 * I * (z / 2 * I) = -z * I^2 by ring, I_sq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end
