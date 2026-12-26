module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Leading.Mark

/-! Sum the retained terms over a second, arbitrary real field. Each
orientation of a single mark shifts the external counts on both sheets.
The unmarked mass is the same for all the resulting words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge
open Collision.Group (SummableAt mix)
open Collision.Group.Pair (joint leading)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (v w : I → ℝ) (p n s t : I → ℕ)

private noncomputable def shifted (i : I) : Group.Payoff I := fun c d =>
  w i * (joint g (p + Pi.single i 1) n (s + Pi.single i 1) t c d +
    joint g p (n + Pi.single i 1) s (t + Pi.single i 1) c d)

private theorem summable_shifted (i : I) : SummableAt v (shifted g w p n s t i) :=
  ((summable_joint g v (p + Pi.single i 1) n (s + Pi.single i 1) t).add
    (summable_joint g v p (n + Pi.single i 1) s (t + Pi.single i 1))).const_mul (w i)

private theorem mix_shifted (i : I) : mix v (shifted g w p n s t i) =
    w i * (counted g v (p + Pi.single i 1) n (s + Pi.single i 1) t +
      counted g v p (n + Pi.single i 1) s (t + Pi.single i 1)) := by
  unfold shifted
  rw [Group.mix_const_mul, Group.mix_add (summable_joint g v _ _ _ _)
    (summable_joint g v _ _ _ _), counted_mix, counted_mix]

private theorem leading_eq :
    (fun c d => mix w (leading g (p + c) (n + d) (s + c) (t + d))) =
      (fun c d => mass g w * (joint g p n s t c d + ∑ i, shifted g w p n s t i c d)) := by
  funext c d
  have hs (u r : I → ℕ) (i : I) : u + r + Pi.single i 1 = u + Pi.single i 1 + r :=
    add_right_comm _ _ _
  simp only [mix_leading_inner, shifted, joint, hs]

theorem summable_mix_leading :
    SummableAt v (fun c d => mix w (leading g (p + c) (n + d) (s + c) (t + d))) := by
  rw [leading_eq]
  exact ((summable_joint g v p n s t).add
    (SummableAt.finsetSum Finset.univ (shifted g w p n s t)
      (fun i _ => summable_shifted g v w p n s t i))).const_mul (mass g w)

theorem mix_leading :
    mix v (fun c d => mix w (leading g (p + c) (n + d) (s + c) (t + d))) =
      mass g w * (counted g v p n s t + ∑ i, w i *
        (counted g v (p + Pi.single i 1) n (s + Pi.single i 1) t +
         counted g v p (n + Pi.single i 1) s (t + Pi.single i 1))) := by
  have h (i : I) (_ : i ∈ Finset.univ) := summable_shifted g v w p n s t i
  rw [leading_eq, Group.mix_const_mul, Group.mix_add (summable_joint g v p n s t)
    (SummableAt.finsetSum Finset.univ (shifted g w p n s t) h),
    Group.mix_finsetSum Finset.univ (shifted g w p n s t) h, ← counted_mix]
  simp only [mix_shifted]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
