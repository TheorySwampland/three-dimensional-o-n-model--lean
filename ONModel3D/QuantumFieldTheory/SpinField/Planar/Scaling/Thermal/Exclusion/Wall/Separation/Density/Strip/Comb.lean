module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smooth translates with an exact telescoping normalization.
Only finitely many terms of the progression are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Real (smoothTransition)
open Filter
open scoped Topology

def bump (t : ℝ) : ℝ := smoothTransition (t + 1) - smoothTransition t

theorem smooth_bump : ContDiff ℝ (⊤ : ℕ∞) bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

theorem bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem bump_ne {t : ℝ} (ht : bump t ≠ 0) : -1 < t ∧ t < 1 := by
  constructor
  · by_contra! h
    exact ht (by rw [bump,Real.smoothTransition.zero_of_nonpos (by linarith : t+1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0),sub_self])
  by_contra! h
  exact ht (by rw [bump,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t+1),
    Real.smoothTransition.one_of_one_le h,sub_self])

def comb (L R : ℕ) (t : ℝ) :=
  (L:ℝ) * ∑ j ∈ Finset.range (2*R+1), bump (t + L*((j:ℝ)-R))

theorem comb_nonneg (L R : ℕ) (t : ℝ) : 0 ≤ comb L R t :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => bump_nonneg _)

theorem bump_sum (L : ℕ) (t : ℝ) :
    (∑ i ∈ Finset.range L, bump (t + i)) = smoothTransition (t + L) - smoothTransition t := by
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,add_assoc,bump] using
    Finset.sum_range_sub (fun i : ℕ => smoothTransition (t + i)) L

theorem comb_sum (L R : ℕ) (t : ℝ) :
    (∑ i ∈ Finset.range L, comb L R (t+i)) =
      L * (smoothTransition (t+L*((R:ℝ)+1)) - smoothTransition (t-L*R)) := by
  unfold comb
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine congrArg ((L:ℝ) * ·) ?_
  let F (j : ℕ) := smoothTransition (t+L*((j:ℝ)-R))
  calc
    _ = ∑ j ∈ Finset.range (2*R+1), (F (j+1)-F j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [show ∀ i : ℕ, t+i+L*((j:ℝ)-R) = t+L*((j:ℝ)-R)+i from fun i => by ring]
      rw [bump_sum]
      unfold F
      push_cast
      congr 2
      ring
    _ = _ := by
      rw [Finset.sum_range_sub]
      unfold F
      push_cast
      congr 2 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
