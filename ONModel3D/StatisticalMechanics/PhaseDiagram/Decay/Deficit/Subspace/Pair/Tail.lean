module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Shell

/-! The square-summable tail of the two-point kernel away from a cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {η C : ℝ} {R d : ℕ} {S : Finset Site} {x : Site} {L : Site → Site → ℝ}

namespace Pairing

theorem shell_sum (h : Pairing S R η C L) (hx : x ∈ S) (m : ℕ) (hd : 1 ≤ d)
    (hm : 4*R < 2^m*d) :
    ∑ y ∈ S with d ≤ radius (y-x), L x y ^ 2 ≤ 250 * expense R η C d := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero, one_mul] at hm
    have he : S.filter (fun y => d ≤ radius (y-x)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun y hy => ?_
      exact not_le.mpr ((h.diameter x hx y hy).trans_lt hm)
    rw [he, sum_empty]
    exact mul_nonneg (by norm_num) expense_nonneg
  | succ m ih =>
    have ht := ih (d := 2*d) (by omega) (by rwa [← mul_assoc, ← pow_succ])
    have hs := h.shell hx hd
    have hv := expense_double (R := R) h.exponent h.constant d
    have he := sum_filter_add_sum_filter_not
      (S.filter fun y => d ≤ radius (y-x)) (fun y => radius (y-x) < 2*d)
      (fun y => L x y ^ 2)
    have hu : S.filter (fun y => d ≤ radius (y-x) ∧ ¬ radius (y-x) < 2*d) =
        S.filter (fun y => 2*d ≤ radius (y-x)) := by
      ext y
      simp only [mem_filter, and_congr_right_iff]
      intro _
      omega
    rw [← he, filter_filter, filter_filter, hu]
    exact (add_le_add hs ht).trans (by linarith)

/-- Square summability outside the cell scale. -/
theorem tail (h : Pairing S R η C L) (hx : x ∈ S) (hd : 1 ≤ d) :
    ∑ y ∈ S with d ≤ radius (y-x), L x y ^ 2 ≤ 250 * expense R η C d :=
  h.shell_sum hx (4*R) hd (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hd))

end Pairing

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
