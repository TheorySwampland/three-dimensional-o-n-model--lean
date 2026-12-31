module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Decay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Allow a factor of two per previous level on each new object.
A quarter per level then still leaves a summable charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Shield.Frontier.Letter (Anchored)
open Real (exp)
variable {I X : Type} {S : Finset I} {U : I → Finset X} {H : Gas X}
    {P : Finset X} {d : I → ℕ} {w : I → ℝ} {u : ℝ} {j K n : ℕ}

def extra (j : ℕ) (w : I → ℝ) (i : I) := 2^j*w i

theorem charged (hb : ∀ x, ∑ i ∈ S with x ∈ U i, w i * exp (2*(d i:ℝ)) ≤ u*(1/4)^j)
    (x : X) : ∑ i ∈ S with x ∈ U i, extra j w i * exp (2*(d i:ℝ)) ≤ u*(1/2)^j := by
  have he := mul_le_mul_of_nonneg_left (hb x) (by positivity : 0 ≤ (2:ℝ)^j)
  rw [mul_left_comm _ u,← mul_pow] at he
  norm_num only [show (2:ℝ)*(1/4) = 1/2 by norm_num] at he
  simpa only [extra,mul_sum,mul_assoc] using he

structure Reach (H : Gas X) (S : Finset I) (U : I → Finset X) (K : ℕ) where
  neighbors : X → Finset X
  hit : ∀ x y, H.clash x y → ∀ i ∈ S, y ∈ U i → y ∈ neighbors x
  size : ∀ x, (neighbors x).card ≤ K

namespace Reach

variable (g : Reach H S U K)

theorem card (D : Finset X) : (D.biUnion g.neighbors).card ≤ K*D.card := by
  refine card_biUnion_le.trans ?_
  simpa only [sum_const,smul_eq_mul,nsmul_eq_mul,Nat.cast_id,mul_comm] using
    (sum_le_sum (s := D) fun x _ => g.size x)

theorem locate {i : I} (hi : i ∈ S) (h : ¬ H.Apart P (U i)) :
    ∃ x ∈ P.biUnion g.neighbors, x ∈ U i := by
  by_contra! hn
  exact h fun x hx y hy he => hn y (mem_biUnion.mpr ⟨x,hx,g.hit x y he i hi hy⟩) hy

def ticket (hu : 0 ≤ u) (hk : K*u ≤ 1) (hp : P.card ≤ n)
    (hm : ∀ i ∈ S, (U i).card ≤ d i)
    (hb : ∀ x, ∑ i ∈ S with x ∈ U i, w i * exp (2*(d i:ℝ)) ≤ u*(1/4)^j) :
    Anchored S (close H S U P) (adjacent H S U) (extra j w) d
      (u*(1/2)^j) (K*(u*(1/2)^j)*n) where
  X := X
  sites := U
  contact i := (U i).biUnion g.neighbors
  start := P.biUnion g.neighbors
  roots i hi := g.locate (mem_inter.mp hi).1 (mem_filter.mp (mem_inter.mp hi).2).2
  next _ _ _ hj := g.locate (mem_filter.mp hj).1 (mem_filter.mp hj).2
  inside _ _ := filter_subset _ _
  budget := charged hb
  capacity i hi := by
    have ht : K*(u*(1/2)^j) ≤ 1 := by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans hk
    have he := (Nat.cast_le (α := ℝ)).mpr ((g.card _).trans (Nat.mul_le_mul_left K (hm i hi)))
    rw [Nat.cast_mul] at he
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ u*(1/2)^j)).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht
  initial := by
    have he := (Nat.cast_le (α := ℝ)).mpr ((g.card _).trans (Nat.mul_le_mul_left K hp))
    rw [Nat.cast_mul] at he
    rw [mul_right_comm (K:ℝ)]
    exact mul_le_mul_of_nonneg_right he (by positivity)

end Reach

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
