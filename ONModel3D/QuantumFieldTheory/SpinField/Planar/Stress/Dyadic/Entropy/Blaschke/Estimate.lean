module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Blaschke.Interpolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform propagation for a specified number of nodes

After interpolation, all nodes are zeros of the same bounded function.
The estimates include the empty grid.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke

open Filter Metric
open scoped Topology

open Finset

variable {N : ℕ} {u : ℕ → ℝ} {F : ℂ → ℂ} {X B H M s : ℝ}

private theorem product_decay (hs : 0 < s) (hu : ∀ i < N, s ≤ u i ∧ u i ≤ B) :
    ∏ i ∈ range N, ‖factor (u i) s‖ ≤ Real.exp (-(s / B * N)) := by
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i hi => factor_decay hs (hu i (mem_range.mp hi)).1 (hu i (mem_range.mp hi)).2)) ?_
  rw [prod_const, card_range, ← Real.exp_natCast_mul, mul_neg, mul_comm (N : ℝ)]

theorem Nodes.estimate (h : Nodes N X u) (hX : 0 ≤ X) (hM : 0 < M)
    (hh : 2 * X + 2 * N ≤ H) (hs : 0 < s) (hsB : s ≤ B)
    (hu : ∀ i < N, s ≤ u i ∧ u i ≤ B)
    (hd : DifferentiableOn ℂ F half) (hb : ∀ z ∈ half, ‖F z‖ ≤ M)
    (hf : ∀ i < N, ‖F (u i)‖ ≤ M * Real.exp (-H)) :
    ‖F s‖ ≤ 3 * M * Real.exp (-(s / B * N)) := by
  let P := interpolant u N F
  have hp (z) (hz : z ∈ half) : ‖P z‖ ≤ M * Real.exp (-(N : ℝ)) :=
    h.interpolant_le hX hM hh hf hz
  have hg (z) (hz : z ∈ half) : ‖(F - P) z‖ ≤ 2 * M := by
    rw [Pi.sub_apply, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb z hz) ((hp _ hz).trans
      (mul_le_of_le_one_right hM.le (Real.exp_le_one_iff.mpr (by simp)))))
  have he (i) (hi : i ∈ range N) : (F - P) (u i) = 0 := by
    rw [Pi.sub_apply, show P = interpolant u N F from rfl, h.interpolant_node F (mem_range.mp hi),
      sub_self]
  have ht := zeros u (range N) (fun i hi => h.pos i (mem_range.mp hi))
    (fun _ hi _ hj => h.injective (mem_range.mp hi) (mem_range.mp hj))
    (hd.sub (h.interpolant_holo F)) hg he (real_mem hs)
  have hh' := ht.trans (mul_le_mul_of_nonneg_left (product_decay hs hu) (by positivity))
  have hq : Real.exp (-(N : ℝ)) ≤ Real.exp (-(s / B * N)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _)
      ((div_le_one (hs.trans_le hsB)).mpr hsB)))
  have h₁ := (hp _ (real_mem hs)).trans (mul_le_mul_of_nonneg_left hq hM.le)
  exact (norm_le_norm_sub_add (F s) (P s)).trans
    ((add_le_add hh' h₁).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke
end
