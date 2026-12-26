module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Leading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair

/-! First-order truncation of one signed field in the presence of a
second, arbitrary, signed field. The exact vacuum of the new field
multiplies the two retained orders. All errors have two marked arrows
and are evaluated on positive graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge
open Collision.Group (mix mix_add mix_sub mix_swap SummableAt)
open Collision.Group.Pair (joint leading)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (v w : I → ℝ)

def errors (hv : 0 ≤ v) (hw : 0 ≤ w) (p n s t : I → ℕ) : ℝ :=
  cost g v w hv hw p n s t + cost g v w hv hw s t p n +
    (cost g v w hv hw n p t s + cost g v w hv hw t s n p)

theorem summable_error (p n s t : I → ℕ) :
    SummableAt w (Group.Pair.error g p n s t) :=
  ((summable_cost g w p n s t).add (summable_cost g w s t p n)).add
    ((summable_cost g w n p t s).swap.add (summable_cost g w t s n p).swap)

theorem transfer_error (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Transfer v (fun p n s t => mix w (Group.Pair.error g p n s t)) (errors g v w hv hw) := by
  let F : Table I := fun p n s t => mix w (Group.Pair.cost g p n s t)
  have h : Transfer v F (cost g v w hv hw) := transfer_cost g v w hv hw
  have k : Transfer v (fun p n s t => F s t p n) (fun p n s t => cost g v w hv hw s t p n) :=
    ⟨fun p n s t => h.conv s t p n, by rw [← h.eq]; rfl⟩
  have a := h.add k
  have b : Transfer v (fun p n s t => F n p t s + F t s n p)
      (fun p n s t => cost g v w hv hw n p t s + cost g v w hv hw t s n p) :=
    ⟨a.conv.swap, by
      refine (lift_swap v (F + fun p n s t => F s t p n)).trans ?_
      rw [a.eq]
      rfl⟩
  have he : (fun p n s t => mix w (Group.Pair.error g p n s t)) =
      fun p n s t => F p n s t + F s t p n + (F n p t s + F t s n p) := by
    funext p n s t
    have hp := summable_cost g w p n s t
    have hs := summable_cost g w s t p n
    have hn := summable_cost g w n p t s
    have ht := summable_cost g w t s n p
    unfold F
    rw [← mix_swap w (Group.Pair.cost g n p t s), ← mix_swap w (Group.Pair.cost g t s n p),
      ← mix_add hp hs, ← mix_add hn.swap ht.swap, ← mix_add (hp.add hs) (hn.swap.add ht.swap)]
    rfl
  rw [he]
  exact a.add b

def first (p n s t : I → ℕ) : ℝ :=
  counted g v p n s t + ∑ i, w i *
    (counted g v (p + Pi.single i 1) n (s + Pi.single i 1) t +
     counted g v p (n + Pi.single i 1) s (t + Pi.single i 1))

theorem bound (p n s t : I → ℕ) :
    |counted g (v+w) p n s t - mass g w * first g v w p n s t| ≤
      errors g |v| |w| (abs_nonneg v) (abs_nonneg w) p n s t := by
  have h := transfer_error g |v| |w| (abs_nonneg v) (abs_nonneg w)
  rw [first, ← mix_leading, counted_add_mix, ← h.eq,
    ← mix_sub ((transfer_counted g v w).conv p n s t) (summable_mix_leading g v w p n s t)]
  refine Group.abs_mix_le_of_le (h.conv p n s t) fun c d => ?_
  rw [counted_mix, ← mix_sub (summable_joint g w _ _ _ _) (summable_leading g w _ _ _ _)]
  exact Group.abs_mix_le_of_le (summable_error g |w| _ _ _ _) (Group.Pair.bound g _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
end
