module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series

/-! Extract a single marked vertical arrow. Its multiplicity cancels
one factorial, leaving the full unmarked mass in both orientations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge Sector
open Collision.Group (SummableAt mix)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
    (w : I → ℝ) (p n s t : I → ℕ)

private theorem summable_empty : SummableAt w (Group.Pair.empty g p n s t) := by
  have h : SummableAt w (fun a b => residual g 1 a b ^ 2) := by
    have hj := summable_joint g w 0 0 0 0
    unfold Group.Pair.joint at hj
    simpa only [zero_add, pow_two] using hj
  exact h.const_mul (residual g 1 p n * residual g 1 s t)

private theorem mix_empty :
    mix w (Group.Pair.empty g p n s t) =
      mass g w * (residual g 1 p n * residual g 1 s t) := by
  unfold Group.Pair.empty
  rw [Group.mix_const_mul, ← mass_mix, mul_comm]

variable [DecidableEq I]

private noncomputable def arrow (i : I) : Group.Payoff I :=
  fun a b => (a i : ℝ) * Group.Pair.empty g (p + Pi.single i 1) n (s + Pi.single i 1) t
    (a - Pi.single i 1) b

private theorem pick_eq : Group.Pair.pick g p n s t =
    fun a b => ∑ i, arrow g p n s t i a b := by
  funext a b
  simp only [Group.Pair.pick, arrow, Group.Pair.empty, mul_assoc]

private theorem summable_arrow (i : I) : SummableAt w (arrow g p n s t i) :=
  (summable_empty g w (p + Pi.single i 1) n (s + Pi.single i 1) t).mark_left i

private theorem summable_pick : SummableAt w (Group.Pair.pick g p n s t) := by
  rw [pick_eq]
  exact SummableAt.finsetSum Finset.univ (arrow g p n s t) fun i _ =>
    summable_arrow g w p n s t i

private theorem mix_pick : mix w (Group.Pair.pick g p n s t) =
    mass g w * ∑ i, w i *
      (residual g 1 (p + Pi.single i 1) n * residual g 1 (s + Pi.single i 1) t) := by
  rw [pick_eq, Group.mix_finsetSum Finset.univ (arrow g p n s t)
    (fun i _ => summable_arrow g w p n s t i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold arrow
  rw [(summable_empty g w (p + Pi.single i 1) n (s + Pi.single i 1) t).mix_mark_left i,
    mix_empty, mul_left_comm]

theorem summable_leading : SummableAt w (Group.Pair.leading g p n s t) :=
  ((summable_empty g w p n s t).add (summable_pick g w p n s t)).add
    (summable_pick g w n p t s).swap

theorem mix_leading_inner :
    mix w (Group.Pair.leading g p n s t) =
      mass g w * (residual g 1 p n * residual g 1 s t + ∑ i, w i *
        (residual g 1 (p + Pi.single i 1) n * residual g 1 (s + Pi.single i 1) t +
         residual g 1 p (n + Pi.single i 1) * residual g 1 s (t + Pi.single i 1))) := by
  have h₀ := summable_empty g w p n s t
  have h₁ := summable_pick g w p n s t
  have h₂ := summable_pick g w n p t s
  unfold Group.Pair.leading
  rw [Group.mix_add (h₀.add h₁) h₂.swap, Group.mix_add h₀ h₁,
    Group.mix_swap w (Group.Pair.pick g n p t s),
    mix_empty, mix_pick, mix_pick, ← mul_add, ← mul_add, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (fun r => mass g w * (residual g 1 p n * residual g 1 s t + r))
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [residual_comm g 1 (n + Pi.single i 1) p, residual_comm g 1 (t + Pi.single i 1) s,
    mul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
