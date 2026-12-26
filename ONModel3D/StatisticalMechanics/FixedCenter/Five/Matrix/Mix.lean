module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Tangent
import Mathlib.Tactic

/-! Positive Jacobian and the entropy inequality on the transport segment. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℝ} {L : Matrix ι ι ℝ} {s : ℝ}

/-- The derivative of the segment between the identity and a transport map. -/
def mix (L : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ := (1 - s) • 1 + s • L

omit [Fintype ι] in
@[simp] theorem mix_zero (L : Matrix ι ι ℝ) : mix L 0 = 1 := by simp [mix]

omit [Fintype ι] in
@[simp] theorem mix_one (L : Matrix ι ι ℝ) : mix L 1 = L := by simp [mix]

theorem diagonal_mul_mix (a : ι → ℝ) (L : Matrix ι ι ℝ) (s : ℝ) :
    diagonal a * mix L s = (1 - s) • diagonal a + s • (diagonal a * L) := by
  rw [mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

theorem mix_posDef (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (diagonal a * mix L s).PosDef := by
  rw [diagonal_mul_mix]
  rcases hs.1.eq_or_lt with h | h
  · simpa [← h] using PosDef.diagonal ha
  exact PosDef.posSemidef_add ((PosDef.diagonal ha).posSemidef.smul (sub_nonneg.mpr hs.2))
    (hL.smul h)

theorem mix_det_pos (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < (mix L s).det :=
  det_pos ha (mix_posDef ha hL hs)

theorem mix_isUnit_det (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsUnit (mix L s).det :=
  isUnit_iff_ne_zero.mpr (mix_det_pos ha hL hs).ne'

theorem le_log_det_combination {A B C : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hC : C.PosDef) (hs : s ∈ Set.Icc (0 : ℝ) 1) (he : C = (1 - s) • A + s • B) :
    (1 - s) * log A.det + s * log B.det ≤ log C.det := by
  have hz : (1 - s) • (A - C) + s • (B - C) = 0 := by
    rw [he]
    module
  have htr := congrArg (fun X => trace (C⁻¹ * X)) hz
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    Matrix.mul_zero, trace_zero] at htr
  linarith [mul_le_mul_of_nonneg_left (log_det_sub_le_trace hA hC) (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left (log_det_sub_le_trace hB hC) hs.1]

/-- The logarithmic Jacobian of the interpolant dominates the interpolated endpoint value. -/
theorem le_log_det_mix (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : s * log L.det ≤ log (mix L s).det := by
  have h := le_log_det_combination (PosDef.diagonal ha) hL (mix_posDef ha hL hs)
    hs (diagonal_mul_mix a L s)
  have hd := (PosDef.diagonal ha).det_pos.ne'
  rw [det_mul, det_mul, Real.log_mul hd (det_pos ha hL).ne',
    Real.log_mul hd (mix_det_pos ha hL hs).ne'] at h
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
