module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Extra.Aggregate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Flip.Basic

/-! The first mark supplies a positive leg on each sheet. The second
one contracts with a leg on the first sheet. Swapping the two remaining
orientations leaves a single negative leg on the independent leaf. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (SummableAt mix Payoff)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (w : I → ℝ) (p n s t : I → ℕ)

private noncomputable def strand (j h : I) : Payoff I := fun a b =>
  response g 1 h j * ((p h : ℝ) *
    (residual g 1 (p - Pi.single h 1 + a) (n + b) * residual g 1 s t *
      residual g 1 (0 + a) (Pi.single j 1 + b)))

private noncomputable def contraction (j : I) : Payoff I :=
  fun a b => ∑ h, strand g p n s t j h a b

private theorem read_contraction (j : I) :
    SummableAt w (contraction g p n s t j) ∧
    mix w (contraction g p n s t j) = cutP g 0 j (leaf g w 0 (Pi.single j 1)) p n s t := by
  simp only [cutP, Pi.zero_apply, zero_mul, add_zero]
  refine mix_family (strand g p n s t j) _ fun h => ⟨?_, ?_⟩
  · exact ((summable_leaf g w (p - Pi.single h 1) n s t 0 (Pi.single j 1)).const_mul
      (p h)).const_mul (response g 1 h j)
  · unfold strand
    rw [Group.mix_const_mul, Group.mix_const_mul]
    rfl

private noncomputable def markedPair (i j : I) : Payoff I := fun a b =>
  (a i : ℝ) * (a - Pi.single i 1 : I → ℕ) j *
    contraction g (p + Pi.single i 1) n (s + Pi.single i 1) t j b
      (a - Pi.single i 1 - Pi.single j 1)

private theorem marked_eq :
    Group.Pair.marked g p n s t = fun a b => ∑ i, ∑ j, markedPair g p n s t i j a b := by
  funext a b
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Group.cross, markedPair, contraction, strand, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases hj : (a - Pi.single i 1 : I → ℕ) j = 0
  · simp [hj]
  rw [zero_add, add_comm (Pi.single j 1), restore_single hj,
    residual_comm g 1 b (a - Pi.single i 1)]
  ac_rfl

private theorem read_marked :
    SummableAt w (Group.Pair.marked g p n s t) ∧
    mix w (Group.Pair.marked g p n s t) = ∑ i, ∑ j, w i * w j *
      cutP g 0 j (leaf g w 0 (Pi.single j 1)) (p + Pi.single i 1) n (s + Pi.single i 1) t := by
  rw [marked_eq]
  refine mix_family (fun i a b => ∑ j, markedPair g p n s t i j a b) _ fun i =>
    mix_family (markedPair g p n s t i) _ fun j => ?_
  obtain ⟨hs, hm⟩ := read_contraction g w (p + Pi.single i 1) n (s + Pi.single i 1) t j
  refine ⟨hs.swap.mark_ll i j, ?_⟩
  have h := hs.swap.mix_mark_ll i j
  rw [Group.mix_swap w (contraction g _ _ _ _ j), hm] at h
  exact h

theorem summable_marked : SummableAt w (Group.Pair.marked g p n s t) :=
  (read_marked g w p n s t).1

theorem mix_marked :
    (fun p n s t => mix w (Group.Pair.marked g p n s t)) =
      pairs w (fun i j p n s t => cutP g 0 j (leaf g w 0 (Pi.single j 1))
        (p + Pi.single i 1) n (s + Pi.single i 1) t) :=
  funext fun p => funext fun n => funext fun s => funext fun t => (read_marked g w p n s t).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
