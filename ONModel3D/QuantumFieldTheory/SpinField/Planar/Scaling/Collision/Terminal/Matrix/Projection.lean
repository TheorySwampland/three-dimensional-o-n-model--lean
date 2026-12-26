module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix.Euler

/-! Long positive or negative transfers. At the backward end the
exponential normalization uses the magnitude of the elapsed time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix

open Filter
open scoped Topology

variable {x y : ℝ}

private theorem decay {m : ℝ} (hm : 0 < m) :
    Tendsto (fun T : ℝ => Real.exp (-(m * T)) ^ 2) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)
  simpa only [Function.comp_def, id_eq, zero_pow (by decide : 2 ≠ 0)] using h.pow 2

private theorem cancel (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem forward (hx : 0 < x) (hy : 0 < y) (v : ℝ × ℝ) :
    Tendsto (fun T : ℝ => Real.exp (-(√(x*y) * T)) • flow x y T v) atTop
      (𝓝 (plusCoeff (slope x y) v • ((1, slope x y) : ℝ × ℝ))) := by
  have ht := ((decay (Real.sqrt_pos.mpr (mul_pos hx hy))).mul_const
    (minusCoeff (slope x y) v)).smul_const ((-1, slope x y) : ℝ × ℝ)
  have h := ht.const_add (plusCoeff (slope x y) v • ((1, slope x y) : ℝ × ℝ))
  rw [zero_mul, zero_smul, add_zero] at h
  refine h.congr fun T => ?_
  rw [flow_eq hx hy, modes, smul_add, smul_smul, smul_smul, ← mul_assoc,
    cancel, one_mul, sq, mul_assoc]

theorem backward (hx : 0 < x) (hy : 0 < y) (v : ℝ × ℝ) :
    Tendsto (fun T : ℝ => Real.exp (-(√(x*y) * T)) • flow x y (-T) v) atTop
      (𝓝 (minusCoeff (slope x y) v • ((-1, slope x y) : ℝ × ℝ))) := by
  have ht := ((decay (Real.sqrt_pos.mpr (mul_pos hx hy))).mul_const
    (plusCoeff (slope x y) v)).smul_const ((1, slope x y) : ℝ × ℝ)
  have h := ht.add_const (minusCoeff (slope x y) v • ((-1, slope x y) : ℝ × ℝ))
  rw [zero_mul, zero_smul, zero_add] at h
  refine h.congr fun T => ?_
  rw [flow_eq hx hy, mul_neg, neg_neg, modes, smul_add, smul_smul, smul_smul,
    ← mul_assoc, ← mul_assoc, cancel, one_mul, sq]

theorem backward_atBot (hx : 0 < x) (hy : 0 < y) (v : ℝ × ℝ) :
    Tendsto (fun T : ℝ => Real.exp (√(x*y) * T) • flow x y T v) atBot
      (𝓝 (minusCoeff (slope x y) v • ((-1, slope x y) : ℝ × ℝ))) := by
  simpa only [Function.comp_def, mul_neg, neg_neg] using
    (backward hx hy v).comp tendsto_neg_atBot_atTop

/-- Divide out the constant weight of the surviving mode as well. -/
theorem normalize {α : Type*} {l : Filter α} {w : α → ℝ} {u : α → ℝ × ℝ}
    {a : ℝ} {v : ℝ × ℝ} (ha : a ≠ 0)
    (h : Tendsto (fun t => w t • u t) l (𝓝 (a • v))) :
    Tendsto (fun t => (w t / a) • u t) l (𝓝 v) := by
  have ht := h.const_smul a⁻¹
  rw [inv_smul_smul₀ ha] at ht
  exact ht.congr fun t => by rw [smul_smul, div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix
