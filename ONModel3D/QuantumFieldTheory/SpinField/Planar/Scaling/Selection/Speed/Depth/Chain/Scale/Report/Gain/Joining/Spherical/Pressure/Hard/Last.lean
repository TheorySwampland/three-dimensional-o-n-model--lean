module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restore an omitted set in the source integral. Only the terminal log
changes. Its allowance is exactly the geometric weight of the final level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Reference Reference.Tuning Filter Finset
open scoped Classical
open Real (exp log)

variable {x y K ρ δ C C' V U : ℝ} {N : ℕ}

private theorem upper (hx : (1:ℝ)/2 ≤ x) (hy : (1:ℝ)/2 ≤ y) :
    log x - log y ≤ 2 * |x-y| := by
  have hp : 0 < x := by linarith only [hx]
  have hq : 0 < y := by linarith only [hy]
  rw [← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hq]
  linarith only [le_abs_self (x-y),mul_le_mul_of_nonneg_left hy (abs_nonneg (x-y))]

theorem signed_log (hx : (1:ℝ)/2 ≤ x) (hy : (1:ℝ)/2 ≤ y) :
    |log x - log y| ≤ 2 * |x-y| := by
  refine abs_sub_le_iff.mpr ⟨upper hx hy,?_⟩
  rw [abs_sub_comm x y]
  exact upper hy hx

theorem restore (hx : (1:ℝ)/2 ≤ x) (hy : (1:ℝ)/2 ≤ y)
    (he : |x-y| ≤ K*ρ^N) (hk : 0 ≤ K) (hd : 0 ≤ δ) (hr : 0 ≤ ρ)
    (hc : C + 2*K ≤ C') (h : Layers N C δ ρ V U y) :
    Layers N C' δ ρ V U x := by
  obtain ⟨a,b,c,ha,hb,h₀,h₁⟩ := h
  let z := log x - log y
  let f := fun i => if i = N then c i + z else c i
  have hz : |z| ≤ 2*K*ρ^N :=
    ((signed_log hx hy).trans (mul_le_mul_of_nonneg_left he two_pos.le)).trans_eq
      (mul_assoc ..).symm
  refine ⟨a,b,f,ha,hb,?_,fun j hj => ?_⟩
  · have ht : ∏ i ∈ range N, exp (f i) = ∏ i ∈ range N, exp (c i) :=
      prod_congr rfl fun i hi => congrArg exp (ite_eq_right (mem_range.mp hi).ne)
    rw [prod_range_succ] at h₀
    rw [prod_range_succ,ht,show f N = c N + z from ite_eq_left rfl,
      Real.exp_add,← mul_assoc,← h₀]
    have hp : 0 < x := by linarith only [hx]
    have hq : 0 < y := by linarith only [hy]
    rw [show z = log x - log y from rfl,Real.exp_sub,Real.exp_log hp,
      Real.exp_log hq,mul_div_cancel₀ _ hq.ne']
  rcases hj.eq_or_lt with he'|hj
  · subst j
    have hu := h₁ N le_rfl
    rw [Nat.sub_self,pow_zero,mul_one] at hu
    rw [Nat.sub_self,pow_zero,mul_one,show f N = c N + z from ite_eq_left rfl,← sub_sub]
    refine (abs_sub _ _).trans ((add_le_add hu hz).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hr _)
  rw [show f j = c j from ite_eq_right hj.ne]
  exact (h₁ j hj.le).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*K)).trans hc)
    (mul_nonneg (pow_nonneg hr _) (pow_nonneg hd _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
