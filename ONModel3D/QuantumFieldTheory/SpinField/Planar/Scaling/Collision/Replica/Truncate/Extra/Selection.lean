module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Extra.Aggregate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Flip.Basic

/-! Select the two marked arrows of an extra crossing. Reversing the
residual at the first sheet restores the ordinary two-sheet word. The
second sheet retains both labels, with their original signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (Payoff SummableAt mix twin twice cross)
open Collision.Group.Pair (joint)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
  (w : I → ℝ) (p n s t : I → ℕ)

private noncomputable def opposite (h i k j : I) : Payoff I := fun a b =>
  (response g 1 h i * p h * response g 1 k j * n k) *
    ((a j : ℝ) * b i * joint g (p - Pi.single h 1) (n - Pi.single k 1)
      (s + Pi.single j 1) (t + Pi.single i 1) (a - Pi.single j 1) (b - Pi.single i 1))

private noncomputable def repeated (h i k j : I) : Payoff I := fun a b =>
  (response g 1 h i * n h * response g 1 k j * (n - Pi.single h 1 : I → ℕ) k) *
    ((a i : ℝ) * (a - Pi.single i 1 : I → ℕ) j *
      joint g p (n - Pi.single h 1 - Pi.single k 1)
        (s + Pi.single i 1 + Pi.single j 1) t (a - Pi.single i 1 - Pi.single j 1) b)

omit [Fintype I] in
private theorem restore_add {a : I → ℕ} {i : I} (u : I → ℕ) (hi : a i ≠ 0) :
    u + Pi.single i 1 + (a - Pi.single i 1) = u + a := by
  rw [add_assoc,add_comm (Pi.single i 1),restore_single hi]

private theorem opposite_eq :
    (fun a b => twin g p n a b * residual g 1 (s+a) (t+b)) =
      fun a b => ∑ h, ∑ i, ∑ k, ∑ j, opposite g p n s t h i k j a b := by
  funext a b
  simp only [twin,cross,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : b i = 0
  · simp [opposite,hi]
  by_cases hj : a j = 0
  · simp [opposite,hj]
  unfold opposite joint
  rw [residual_comm g 1 ((n - Pi.single k 1) + (b - Pi.single i 1)),
    restore_add s hj,restore_add t hi]
  ac_rfl

private theorem repeated_eq :
    (fun a b => twice g 1 n p b a * residual g 1 (s+a) (t+b)) =
      fun a b => ∑ h, ∑ i, ∑ k, ∑ j, repeated g p n s t h i k j a b := by
  funext a b
  simp only [twice,cross,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : a i = 0
  · simp [repeated,hi]
  by_cases hj : (a - Pi.single i 1 : I → ℕ) j = 0
  · simp [repeated,hj]
  unfold repeated joint
  rw [residual_comm g 1 (n - Pi.single h 1 - Pi.single k 1 + b),
    restore_add (s + Pi.single i 1) hj,restore_add s hi]
  ac_rfl

/-- Opposite orientations leave one extra charge of each sign. -/
theorem sum_opposite :
    SummableAt w (fun a b => twin g p n a b * residual g 1 (s+a) (t+b)) ∧
      mix w (fun a b => twin g p n a b * residual g 1 (s+a) (t+b)) =
        pairs w (fun i j => cutP g 0 i (cutN g 0 j (fun p n s t =>
          counted g w p n (s + Pi.single j 1) (t + Pi.single i 1)))) p n s t := by
  let R (h i k j : I) := (response g 1 h i * p h * response g 1 k j * n k) *
    (w j * w i * counted g w (p - Pi.single h 1) (n - Pi.single k 1)
      (s + Pi.single j 1) (t + Pi.single i 1))
  have hb (h i k j) : SummableAt w (opposite g p n s t h i k j) ∧
      mix w (opposite g p n s t h i k j) = R h i k j := by
    have hJ := summable_joint g w (p - Pi.single h 1) (n - Pi.single k 1)
      (s + Pi.single j 1) (t + Pi.single i 1)
    refine ⟨(hJ.mark_lr j i).const_mul _,?_⟩
    unfold opposite R
    rw [Group.mix_const_mul,hJ.mix_mark_lr,← counted_mix]
  rw [opposite_eq]
  have h := mix_four w (opposite g p n s t) R hb
  refine ⟨h.1,h.2.trans ?_⟩
  rw [sum_four R]
  simp only [pairs,cutP,cutN,Pi.zero_apply,zero_mul,add_zero,Finset.sum_const_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  unfold R
  ac_rfl

/-- On the same orientation select the second arrow only from the
remaining multiplicity at its site. -/
theorem sum_repeated :
    SummableAt w (fun a b => twice g 1 n p b a * residual g 1 (s+a) (t+b)) ∧
      mix w (fun a b => twice g 1 n p b a * residual g 1 (s+a) (t+b)) =
        pairs w (fun i j => cutN g 0 i (cutN g 0 j (fun p n s t =>
          counted g w p n (s + Pi.single i 1 + Pi.single j 1) t))) p n s t := by
  let R (h i k j : I) := (response g 1 h i * n h * response g 1 k j *
    (n - Pi.single h 1 : I → ℕ) k) * (w i * w j *
      counted g w p (n - Pi.single h 1 - Pi.single k 1) (s + Pi.single i 1 + Pi.single j 1) t)
  have hb (h i k j) : SummableAt w (repeated g p n s t h i k j) ∧
      mix w (repeated g p n s t h i k j) = R h i k j := by
    have hJ := summable_joint g w p (n - Pi.single h 1 - Pi.single k 1)
      (s + Pi.single i 1 + Pi.single j 1) t
    refine ⟨(hJ.mark_ll i j).const_mul _,?_⟩
    unfold repeated R
    rw [Group.mix_const_mul,hJ.mix_mark_ll,← counted_mix]
  rw [repeated_eq]
  have h := mix_four w (repeated g p n s t) R hb
  refine ⟨h.1,h.2.trans ?_⟩
  rw [sum_four R]
  simp only [pairs,cutN,Pi.zero_apply,zero_mul,add_zero,Finset.sum_const_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  unfold R
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
