module

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Modes

/-! Summable marked kernels commute with every fixed shift up to an error tending to zero. This preserves each set of exponential rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


variable {p : ℕ} {S : Set ℝ} {x y a : ℕ → ℝ}

def convolve (a x : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, a j * x (n-1-j)

theorem convolve_small (ha : Summable a) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (convolve a x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hx.norm.bddAbove_range
  let f (n j : ℕ) := if j < n then a j * x (n-1-j) else 0
  have ht (j : ℕ) : Tendsto (fun n => f n j) atTop (𝓝 0) := by
    have h := (hx.comp ((tendsto_sub_atTop_nat j).comp (tendsto_sub_atTop_nat 1))).const_mul (a j)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn using (ite_eq_left hn).symm
  have hb : ∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ ‖a j‖ * C := by
    refine Eventually.of_forall fun n j => ?_
    have hv : ‖x (n-1-j)‖ ≤ C := hC ⟨_,rfl⟩
    unfold f
    split
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hv)
  have he (n) : ∑' j, f n j = convolve a x n := by
    rw [tsum_eq_sum (s := Finset.range n) (fun j hj => ite_eq_right (mt mem_range.mpr hj))]
    exact sum_congr rfl fun _ hj => ite_eq_left (mem_range.mp hj)
  have hg := tendsto_tsum_of_dominated_convergence (ha.norm.mul_right C) ht hb
  simpa only [he,tsum_zero] using hg

theorem convolve_succ (a x : ℕ → ℝ) (n : ℕ) :
    convolve a x (n+1) = convolve a (fun n => x (n+1)) n + a n * x 0 := by
  rw [convolve,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,convolve]
  refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
  have := mem_range.mp hj
  rw [show n-1-j+1 = n-j by omega]

theorem convolve_shift (ha : Summable a) (x : ℕ → ℝ) (p : ℕ) :
    Near (fun n => convolve a x (n+p)) (convolve a (fun n => x (n+p))) := by
  induction p generalizing x with
  | zero =>
    unfold Near
    simp only [add_zero,sub_self]
    exact tendsto_const_nhds
  | succ p ih =>
    refine (Near.trans (y := fun n => convolve a (fun j => x (j+1)) (n+p)) ?_ ?_)
    · have h := (ha.tendsto_atTop_zero.comp (tendsto_add_atTop_nat p)).mul_const (x 0)
      rw [zero_mul] at h
      unfold Near
      simp only [← add_assoc,convolve_succ,add_sub_cancel_left]
      exact h
    simp only [← add_assoc]
    exact ih _

theorem Modes.convolve (h : Modes p S x) (ha : Summable a) :
    Modes p S (Pole.convolve a x) := by
  induction h with
  | small h => exact .small (convolve_small ha h)
  | @lift x c hc _ ih =>
    apply Modes.lift hc
    have hd : difference p c (Pole.convolve a x) = fun n =>
        (Pole.convolve a x (n+p) - Pole.convolve a (fun j => x (j+p)) n)
          + Pole.convolve a (difference p c x) n := by
      funext n
      simp only [difference,Pole.convolve,mul_sub,sum_sub_distrib,← mul_sum,show ∀ j, a j * (c * x (n-1-j)) = c * (a j * x (n-1-j)) from fun j => mul_left_comm ..]
      ring
    rw [hd]
    exact (Modes.small (convolve_shift ha x p)).add ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
