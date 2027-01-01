module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Line
public import Mathlib.Analysis.Calculus.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taylor sampling along signed lines, with a fixed unit interval for
the one-dimensional remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}

variable {k j : ℕ} {A B K D t h : ℝ}


theorem radial (hf : ContDiff ℝ ∞ f) (v : E) (t r : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => f (s • (t • v))) r =
      t^k * iteratedFDeriv ℝ k f (r • (t • v)) (fun _ => v) := by
  let u : ℝ → ℝ := fun s => f (s • (t • v))
  have he : (fun s => u (r+s)) = fun s => f (r • (t • v) + s • (t • v)) := by
    funext s
    rw [← add_smul]
  have hd := line hf (r • (t • v)) (t • v) k
  rw [← he,iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_comp_add_left,add_zero,
    ContinuousMultilinearMap.map_smul_univ (c := fun _ => t) (m := fun _ => v),
    smul_eq_mul,prod_const,card_univ,Fintype.card_fin] at hd
  exact hd

theorem norm_line (hv : ‖x‖ ≤ 1) (ht : |t| ≤ 1) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ‖r • (t • x)‖ ≤ 1 := by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_right hr.1
    ((mul_le_of_le_one_right (abs_nonneg t) hv).trans ht)).trans hr.2

theorem sample_value (hf : ContDiff ℝ ∞ f) (v : E) (hv : ‖v‖ ≤ 1)
    (hd : ∀ x, ‖x‖ ≤ 1 →
      |iteratedFDeriv ℝ (n+1) f x (fun _ => v)| ≤ D)
    (ht : |t| ≤ 1) :
    |f (t • v) - ∑ i ∈ range (n+1), (iteratedFDeriv ℝ i f 0 (fun _ => v) /
      i.factorial) * t^i| ≤ |t|^(n+1)*D := by
  let u : ℝ → ℝ := fun s => f (s • (t • v))
  have hu : ContDiff ℝ ∞ u := hf.comp (contDiff_id.smul contDiff_const)
  have he (i : ℕ) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin i u (Icc (0:ℝ) 1) r =
        t^i * iteratedFDeriv ℝ i f (r • (t • v)) (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hu.contDiffAt.of_le (by simp)) hr]
    exact radial hf v t r i
  have hd' (r) (hr : r ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (n+1) u (Icc 0 1) r‖ ≤ |t|^(n+1)*D := by
    rw [he _ _ hr,Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (hd _ (norm_line hv ht hr)) (by positivity)
  have hm := taylor_mean_remainder_bound (hu.contDiffOn.of_le (by simp))
    (right_mem_Icc.mpr zero_le_one) hd'
  rw [Real.norm_eq_abs,sub_zero,one_pow,mul_one,taylor_within_apply,
    show u 1 = f (t • v) by simp [u]] at hm
  have hD := (abs_nonneg _).trans (hd 0 (by simp))
  refine le_trans (le_of_eq ?_) (hm.trans (div_le_self (by positivity)
    (by exact_mod_cast Nat.factorial_pos n)))
  refine congrArg abs (congrArg (_ - ·) (sum_congr rfl fun i _ => ?_))
  rw [he _ _ (left_mem_Icc.mpr zero_le_one),zero_smul,sub_zero,one_pow,smul_eq_mul]
  ring

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
