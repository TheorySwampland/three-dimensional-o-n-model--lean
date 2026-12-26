module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Statistic
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge.Result

/-! The joint law of the merged multiplicities of two independent
configurations, one at the shifted bias and one at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

def joint (u v : E → V) (J t : E → ℝ) (n : E → ℕ) : ℝ :=
  ∑' z : Fiber n, law u v J t z.val.1 * law u v J 0 z.val.2

def part (u v : E → V) (J t : E → ℝ) (n : E → ℕ) (e : E) : ℝ :=
  mergedDiff u v J t n e / (Z u v J t 1 * Z u v J 0 1)

theorem joint_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (n : E → ℕ) :
    0 ≤ joint u v J t n :=
  tsum_nonneg fun _ => mul_nonneg (law_nonneg _ _ hJ _ _) (law_nonneg _ _ hJ _ _)

omit [DecidableEq V] in
theorem part_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (n : E → ℕ) (e : E) :
    0 ≤ part u v J t n e :=
  div_nonneg (Merge.mergedDiff_nonneg u v hJ _ _ _)
    (mul_pos (Z_pos u v hJ t) (Z_pos u v hJ 0)).le

theorem part_eq (u v : E → V) (J t : E → ℝ) (n : E → ℕ) (e : E) :
    part u v J t n e =
      ∑' z : Fiber n, law u v J t z.val.1 * law u v J 0 z.val.2 * delta z.val e := by
  rw [part, mergedDiff, ← tsum_div_const]
  exact tsum_congr fun _ => by rw [law_eq, law_eq, weight, div_mul_div_comm, div_mul_eq_mul_div]

theorem part_le (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (n : E → ℕ) (e : E) :
    part u v J t n e ≤ joint u v J t n * n e := by
  let := Fintype.ofFinite (Fiber n)
  rw [part_eq, joint, ← tsum_mul_right, tsum_fintype, tsum_fintype]
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (law_nonneg _ _ hJ _ _) (law_nonneg _ _ hJ _ _))
  rw [delta, ← congrFun z.property e, merge, Nat.cast_add]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem outer_sum {X Y : Type} {f : X → ℝ} {g : Y → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun z : X × Y => f z.1 * g z.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem hasSum_joint (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    HasSum (joint u v J t) 1 := by
  have h := (outer_sum (hasSum_law u v hJ t) (hasSum_law u v hJ 0)).tsum_fiberwise merge
  rw [mul_one] at h
  exact h

theorem hasSum_part (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    HasSum (fun n => part u v J t n e) (slope u v J t e) := by
  have h₁ := outer_sum (moment_total u v hJ t e).hasSum (hasSum_law u v hJ 0)
  have h₂ := outer_sum (hasSum_law u v hJ t) (moment_total u v hJ 0 e).hasSum
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  refine ((h₁.sub h₂).tsum_fiberwise merge).congr_fun fun n => ?_
  rw [part_eq]
  exact tsum_congr fun _ => by unfold delta; ring

theorem slope_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    0 ≤ slope u v J t e := by
  rw [← (hasSum_part u v hJ t e).tsum_eq]
  exact tsum_nonneg fun n => part_nonneg u v hJ t n e

theorem hasSum_joint_exp (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) (w : ℝ) :
    HasSum (fun n => joint u v J t n * Real.exp (w * n e))
      (avg u v J t (fun m => Real.exp (w * total m e)) *
        avg u v J 0 (fun m => Real.exp (w * total m e))) := by
  have hh := outer_sum (moment_exp_total u v hJ t e w).hasSum (moment_exp_total u v hJ 0 e w).hasSum
  refine (hh.tsum_fiberwise merge).congr_fun fun n => ?_
  rw [joint, ← tsum_mul_right]
  refine tsum_congr fun z => ?_
  rw [← congrFun z.property e, merge, Nat.cast_add, mul_add, Real.exp_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
