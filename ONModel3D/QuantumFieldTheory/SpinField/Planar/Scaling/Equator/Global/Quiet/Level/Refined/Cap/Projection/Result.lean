module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Projection.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interpolation without a density or a completeness assumption
on the source space. The estimate is uniform in the source norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection

open Real Finset
open scoped RealInnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : E →ₗ[ℝ] H} {L : E →ₗ[ℝ] ℝ} {v : E} {P r : ℝ} {m n : ℕ}

theorem Weak.partial (h : Weak T L P m) (hv : ‖T v‖ ≤ 1) (hn : ‖v‖ ≤ exp n) :
    |L v| ≤ P * (cost m 1 * 2 + ∑ i ∈ range n, term m i) := by
  induction n generalizing v with
  | zero =>
    rw [range_zero,sum_empty,add_zero]
    rw [Nat.cast_zero,exp_zero] at hn
    exact h.small hv hn
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨w,hw,h₁,he⟩ := h.step hv hn
    rw [sum_range_succ,← add_assoc,mul_add P _ (term m n)]
    exact he.trans (add_le_add_left (ih hw h₁) _)

theorem Weak.unit (h : Weak T L P m) (hv : ‖T v‖ ≤ 1) : |L v| ≤ P * budget m := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖v‖
  have hz : ‖v‖ ≤ exp n := by linarith only [hn,add_one_le_exp n]
  exact (h.partial hv hz).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right ((summable m).sum_le_tsum (range n) (fun i _ => nonneg m i)) _)
    h.nonnegative)

theorem Weak.scale (h : Weak T L P m) (hr : 0 < r) (hv : ‖T v‖ ≤ r) :
    |L v| ≤ r * (P * budget m) := by
  have hu : ‖T (r⁻¹ • v)‖ ≤ 1 := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one]
    exact hv
  have he := h.unit hu
  rwa [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr] at he

theorem Weak.bound (h : Weak T L P m) (v : E) : |L v| ≤ (P * budget m) * ‖T v‖ := by
  rw [mul_comm]
  rcases (norm_nonneg (T v)).eq_or_lt with he|he
  · rw [← he,zero_mul]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hb := mul_nonneg h.nonnegative (budget_nonneg m)
    have hp := add_pos_of_nonneg_of_pos hb zero_lt_one
    have hr := div_pos hε hp
    rw [zero_add]
    exact (h.scale hr (he.symm.trans_le hr.le)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq
        (div_mul_cancel₀ _ hp.ne'))
  exact h.scale he le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection
