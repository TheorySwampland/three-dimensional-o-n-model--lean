module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Flip.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Extra.Aggregate

/-! Extract one arrow of each orientation in the flipped group.
Reversing the ordinary remainder exchanges the vertical counts, so
the second leaf receives the two selected labels in the reverse order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (SummableAt mix Payoff)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (w : I → ℝ) (p n s t : I → ℕ)

private noncomputable def flipTerm (h i k j : I) : Payoff I := fun a b =>
  (p h : ℝ) * a i * response g 1 h i *
    ((n k : ℝ) * b j * response g 1 k j *
      residual g 1 ((n - Pi.single k 1) + (a - Pi.single i 1))
        ((p - Pi.single h 1) + (b - Pi.single j 1))) *
    residual g 1 s t * residual g 1 a b

private noncomputable def flipValue (h i k j : I) : ℝ :=
  w i * w j * (response g 1 h i * ((p h : ℝ) *
    (response g 1 k j * ((n k : ℝ) *
      leaf g w (Pi.single j 1) (Pi.single i 1) (p - Pi.single h 1) (n - Pi.single k 1) s t))))

private theorem flip_term (h i k j : I) :
    SummableAt w (flipTerm g p n s t h i k j) ∧
      mix w (flipTerm g p n s t h i k j) = flipValue g w p n s t h i k j := by
  let P := p - Pi.single h 1
  let N := n - Pi.single k 1
  let F : Payoff I := fun a b => residual g 1 (P+a) (N+b) * residual g 1 s t *
    residual g 1 (Pi.single j 1 + a) (Pi.single i 1 + b)
  let C := (p h : ℝ) * response g 1 h i * (n k : ℝ) * response g 1 k j
  have hf : SummableAt w F := summable_leaf g w P N s t (Pi.single j 1) (Pi.single i 1)
  have he : flipTerm g p n s t h i k j = fun a b =>
      C * ((a i : ℝ) * b j * F (b - Pi.single j 1) (a - Pi.single i 1)) := by
    funext a b
    by_cases ha : a i = 0
    · simp [flipTerm,ha]
    by_cases hb : b j = 0
    · simp [flipTerm,hb]
    have ea : Pi.single i 1 + (a - Pi.single i 1) = a :=
      (add_comm _ _).trans (restore_single ha)
    have eb : Pi.single j 1 + (b - Pi.single j 1) = b :=
      (add_comm _ _).trans (restore_single hb)
    unfold flipTerm C F P N
    rw [ea,eb,residual_comm g 1 a b,residual_comm g 1 ((n - Pi.single k 1) + _)]
    ring
  rw [he]
  refine ⟨(hf.swap.mark_lr i j).const_mul C,?_⟩
  rw [Group.mix_const_mul,hf.swap.mix_mark_lr i j,Group.mix_swap w F]
  change C * (w i * w j * mix w F) =
    w i * w j * (response g 1 h i * ((p h : ℝ) * (response g 1 k j * ((n k : ℝ) * mix w F))))
  unfold C
  ring

private theorem flip_sum :
    SummableAt w (Group.Pair.flip g p n s t) ∧
      mix w (Group.Pair.flip g p n s t) = ∑ i, ∑ j, ∑ h, ∑ k, flipValue g w p n s t h i k j := by
  have he : Group.Pair.flip g p n s t =
      fun a b => ∑ h, ∑ i, ∑ k, ∑ j, flipTerm g p n s t h i k j a b := by
    funext a b
    simp only [Group.Pair.flip,Group.twin,Group.cross,Finset.mul_sum,Finset.sum_mul,flipTerm]
  rw [he,← sum_four (flipValue g w p n s t)]
  exact mix_four w _ _ (flip_term g w p n s t)

theorem summable_flip : SummableAt w (Group.Pair.flip g p n s t) :=
  (flip_sum g w p n s t).1

theorem mix_flip :
    (fun p n s t => mix w (Group.Pair.flip g p n s t)) =
      pairs w (fun i j => cutP g 0 i (cutN g 0 j (leaf g w (Pi.single j 1) (Pi.single i 1)))) := by
  funext p n s t
  rw [(flip_sum g w p n s t).2]
  simp only [pairs,cutP,cutN,Pi.zero_apply,zero_mul,add_zero,Finset.mul_sum,Finset.sum_const_zero,flipValue]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
