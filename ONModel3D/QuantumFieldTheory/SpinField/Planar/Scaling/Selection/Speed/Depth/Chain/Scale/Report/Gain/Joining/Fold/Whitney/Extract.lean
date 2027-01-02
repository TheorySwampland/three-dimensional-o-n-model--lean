module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Secant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed-degree interpolant on the unit ray. The nodes remain inside the same measured window even when the degree is chosen after the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000

open Filter Asymptotics Meet Finset
open Selection.Path Selection.Path.Series
open Actual.Update.Power (weight weightCost weight_power)
open scoped Topology

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {m k N : ℕ}

theorem diagonal (P : FormalMultilinearSeries ℝ X E) (x : X) (t : ℝ) (j : ℕ) :
    P j (fun _ => t • x) = t^j • P j (fun _ => x) := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (P j).map_smul_univ (fun _ => t) (fun _ => x)

theorem recover (P : FormalMultilinearSeries ℝ X E) (x : X) (hk : k ≤ m) :
    (∑ i ∈ range (m+1), Actual.Update.Power.weight m k i • P.partialSum (m+1) ((i:ℝ) • x)) =
      P k (fun _ => x) := by
  simp only [FormalMultilinearSeries.partialSum,diagonal,smul_sum,smul_smul]
  rw [sum_comm,sum_eq_single_of_mem k (mem_range_succ_iff.mpr hk)]
  · rw [← sum_smul,weight_power hk,ite_eq_left rfl,one_smul]
  intro j hj hne
  rw [← sum_smul,weight_power (mem_range_succ_iff.mp hj),ite_eq_right hne,zero_smul]

theorem extract_bound (P : FormalMultilinearSeries ℝ X E) (x : X) (hk : k ≤ m)
    (a : ℝ) (ha : 0 < a) (hx : ‖x‖ ≤ 1)
    (h : ∀ y, ‖y‖ ≤ a → ‖P.partialSum (m+1) y‖ ≤ a^(N+k)) :
    ‖P k (fun _ => x)‖ ≤ ((m+1:ℝ)^k * weightCost m k) * a^N := by
  let r := a/(m+1:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have he : r^k * ‖P k (fun _ => x)‖ ≤ weightCost m k * a^(N+k) := by
    rw [← Real.norm_of_nonneg (pow_pos hr k).le,← norm_smul,← diagonal,
      ← recover P (r • x) hk,weightCost,sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (h _ ?_) (abs_nonneg _)
    rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_smul,Real.norm_of_nonneg hr.le]
    have hi' : (i:ℝ) ≤ m+1 := by exact_mod_cast (mem_range.mp hi).le
    exact (mul_le_mul hi' (mul_le_of_le_one_right hr.le hx)
      (by positivity) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  apply le_of_mul_le_mul_left _ (pow_pos hr k)
  refine he.trans_eq ?_
  rw [pow_add,← mul_assoc (r^k),← mul_assoc (r^k),← mul_pow,show r*(m+1:ℝ) = a from
    div_mul_cancel₀ _ (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
