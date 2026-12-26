module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Extra.Aggregate

/-! Choose two distinct arrows, one for each sheet. Their sites may
coincide. After deleting both arrows from the series, each sheet still
sees the mark chosen by the other sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (SummableAt mix)
open Collision.Group.Pair (joint different)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (w : I → ℝ) (p n s t : I → ℕ)

private noncomputable def remaining (i j : I) : Group.Payoff I :=
  fun a b => joint g (Pi.single j 1) 0 (Pi.single i 1) 0 a b *
    bare g (p + Pi.single i 1) n (s + Pi.single j 1) t

private noncomputable def selected (i j : I) : Group.Payoff I :=
  fun a b => (a i : ℝ) * (a - Pi.single i 1 : I → ℕ) j *
    remaining g p n s t i j (a - Pi.single i 1 - Pi.single j 1) b

private theorem different_eq :
    different g p n s t = fun a b => ∑ i, ∑ j, selected g p n s t i j a b := by
  funext a b
  unfold different
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : a i = 0
  · simp [selected, hi]
  by_cases hj : (a - Pi.single i 1 : I → ℕ) j = 0
  · simp [selected, hj]
  have h : Pi.single i 1 + (a - Pi.single i 1 - Pi.single j 1) = a - Pi.single j 1 := by
    have he : Pi.single i 1 + (a - Pi.single i 1 - Pi.single j 1) + Pi.single j 1 = a := by
      rw [add_assoc, restore_single hj, add_comm, restore_single hi]
    exact (funext fun k => (Nat.add_sub_cancel _ _).symm).trans
      (congrArg (fun u => u - Pi.single j 1) he)
  have h' : Pi.single j 1 + (a - Pi.single i 1 - Pi.single j 1) = a - Pi.single i 1 :=
    (add_comm _ _).trans (restore_single hj)
  simp only [selected, remaining, joint, bare, zero_add, h, h']
  ring

private theorem different_value :
    SummableAt w (different g p n s t) ∧
      mix w (different g p n s t) = ∑ i, ∑ j, w i * w j *
        (counted g w (Pi.single j 1) 0 (Pi.single i 1) 0 *
          bare g (p + Pi.single i 1) n (s + Pi.single j 1) t) := by
  rw [different_eq]
  refine mix_family (fun i a b => ∑ j, selected g p n s t i j a b) _ fun i => ?_
  refine mix_family (selected g p n s t i) _ fun j => ?_
  have h : SummableAt w (remaining g p n s t i j) :=
    (summable_joint g w (Pi.single j 1) 0 (Pi.single i 1) 0).mul_const _
  refine ⟨h.mark_ll i j, ?_⟩
  unfold selected
  rw [h.mix_mark_ll i j]
  unfold remaining
  rw [Group.mix_mul_const, ← counted_mix]

theorem summable_different : SummableAt w (different g p n s t) :=
  (different_value g w p n s t).1

theorem mix_different :
    (fun p n s t => mix w (different g p n s t)) =
      pairs w (fun i j p n s t => counted g w (Pi.single j 1) 0 (Pi.single i 1) 0 *
        bare g (p + Pi.single i 1) n (s + Pi.single j 1) t) := by
  funext p n s t
  exact (different_value g w p n s t).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
