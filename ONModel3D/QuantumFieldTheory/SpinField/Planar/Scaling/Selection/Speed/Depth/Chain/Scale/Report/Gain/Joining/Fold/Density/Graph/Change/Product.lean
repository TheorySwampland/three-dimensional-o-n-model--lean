module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Pivot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Telescope a differentiated product at one fixed slot. The norm of the direction enters exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {α β : Type} {P : Cut.Program α β} {u u' v v' : Cut.Slot α β → Direction}
    {n k : ℕ} {K E δ V Λ H a : ℝ}

structure Rated (N : RingSeminorm Direction) (B E δ : ℝ) (x x' y y' : Direction) : Prop where
  ordinary : N x ≤ B ∧ N x' ≤ B ∧ N (x - x') ≤ δ * B
  direction : N y ≤ E * B ∧ N y' ≤ E * B ∧ N (y - y') ≤ δ * (E * B)

theorem product (h : P.Budget n V) (hK : 1 ≤ K) (he : 0 ≤ E) (hd : 0 ≤ δ)
    (h₀ : ∀ i, ∀ z ∈ P.factors i, Rated (testNorm k a) (K^Cut.length z) E δ
      (u z) (u' z) (v z) (v' z)) (i : P.I) :
    testNorm k a ((∑ j, v (P.item i j) * ∏ l ∈ univ.erase j, u (P.item i l)) -
      ∑ j, v' (P.item i j) * ∏ l ∈ univ.erase j, u' (P.item i l)) ≤
      δ * E * (4*K)^(n+1) := by
  have hk := zero_le_one.trans hK
  have hk' : 1 ≤ 2*K := one_le_mul_of_one_le_of_one_le (by norm_num) hK
  have hN : testNorm k a 1 ≤ 1 := by simp [testNorm]
  let b := fun j => K^Cut.length (P.item i j)
  have ht (j) := h₀ i _ (P.item_mem i j)
  have hb : (∏ j, 2 * b j) ≤ (2*K)^(n+1) := by
    refine le_trans (b := ∏ j, (2*K)^Cut.length (P.item i j)) ?_ ?_
    · refine prod_le_prod₀ (fun j _ => mul_nonneg (by norm_num) (pow_nonneg hk _)) ?_
      intro j _
      have hl : 1 ≤ Cut.length (P.item i j) := by cases P.item i j <;> simp [Cut.length]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.ne_of_gt hl))
        (pow_nonneg hk _)
    rw [prod_pow_eq_pow_sum,P.size_eq]
    exact pow_le_pow_right₀ hk' (Nat.succ_le_succ (h.count i))
  rw [← sum_sub_distrib]
  refine (map_sum_le_sum _ _ _).trans ((sum_le_sum (g := fun _ => δ*E*(2*K)^(n+1)) ?_).trans ?_)
  · intro j hj
    exact (pivot_change hj (u ∘ P.item i) (u' ∘ P.item i) _ _ b hN hd
      (fun l _ => (ht l).ordinary) (ht j).direction).trans
        (mul_le_mul_of_nonneg_left hb (mul_nonneg hd he))
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Graph.count h i) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← mul_pow,show (2:ℝ)*(2*K) = 4*K by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
