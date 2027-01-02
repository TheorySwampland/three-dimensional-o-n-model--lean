module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Channel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-! Read a bounded time sequence through the contracting remainder. The uniform bound also controls the whole underlying Hilbert-space trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network.Flow
open Channel (rest)
open scoped InnerProductSpace Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {N : K →L[ℝ] W} {q : ℝ}

variable (B : V →L[ℝ] H) (k : ℕ) (X : ℤ → V)

def offset (k j : ℕ) : ℤ := -((k*j:ℕ) : ℤ)

def memory (R : H →L[ℝ] H) (B : V →L[ℝ] H) (k : ℕ) (X : ℤ → V) (n : ℤ) :=
  ∑' j : ℕ, (R^j) (B (X (n+offset k (j+1))))

variable [CompleteSpace H]
    (h : Channel t f g D e q) (hb : ∀ n, ‖X n‖ ≤ 1)

local notation "R" => rest t f g D

include h hb

omit [CompleteSpace H] in
theorem dominated (n : ℤ) (j : ℕ) :
    ‖(R^j) (B (X (n+offset k (j+1))))‖ ≤
      q^j * (‖(1 : H →L[ℝ] H)‖ * ‖B‖) := by
  rw [← mul_assoc]
  refine ((R^j).le_opNorm _).trans (mul_le_mul (h.power_bound j) ?_
    (norm_nonneg _) (mul_nonneg (pow_nonneg h.nonneg j) (norm_nonneg _)))
  exact (B.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb _))

theorem memory_sum (n : ℤ) :
    HasSum (fun j : ℕ => (R^j) (B (X (n+offset k (j+1))))) (memory R B k X n) := by
  exact (Summable.of_norm_bounded ((summable_geometric_of_lt_one h.nonneg h.small).mul_right _)
    (dominated B k X h hb n)).hasSum

omit [CompleteSpace H] in
theorem memory_bound : ∃ C : ℝ, ∀ n, ‖memory R B k X n‖ ≤ C := by
  have hs := (summable_geometric_of_lt_one h.nonneg h.small).mul_right
    (‖(1 : H →L[ℝ] H)‖ * ‖B‖)
  refine ⟨∑' j : ℕ, q^j * (‖(1 : H →L[ℝ] H)‖ * ‖B‖),fun n => ?_⟩
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (dominated B k X h hb n) hs
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (dominated B k X h hb n) hs)

theorem memory_step (n : ℤ) :
    memory R B k X n = B (X (n-k)) + R (memory R B k X (n-k)) := by
  refine (memory_sum B k X h hb n).unique ?_
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,pow_zero]
  rw [one_apply_eq_self,show n + offset k (0+1) = n-k by simp [offset,sub_eq_add_neg],
    add_sub_cancel_left]
  refine ((R).hasSum (memory_sum B k X h hb (n-k))).congr_fun fun j => ?_
  have he : n+offset k (j+1+1) = n-k+offset k (j+1) := by
    rw [offset,offset,Nat.mul_succ k (j+1),Nat.cast_add]
    omega
  rw [pow_succ',mul_apply_eq_comp,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
