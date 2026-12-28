module

public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Separation
import Mathlib.Tactic

/-! Bound each disk loss by a single-coordinate increment. A coordinate
can be used by at most the volume of its neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open MeasureTheory High Displacement
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}

def jump (A : Finset (Torus L b d)) (W : Finset (Torus L b d) → ℝ) (r z : ℝ)
    (ξ : Torus L b d → ℝ) (j : Torus L b d) :=
  W (cut A z (ξ + Pi.single j (8 * r))) - W (cut A z (ξ - Pi.single j (8 * r)))

theorem jump_nonneg (hW : Monotone W) (hr : 0 ≤ r) (j : Torus L b d) :
    0 ≤ jump A W r z ξ j := by
  have h := single_nonneg j (show 0 ≤ 8 * r by positivity)
  exact sub_nonneg.mpr (hW (cut_mono ((sub_le_self _ h).trans (le_add_of_nonneg_right h))))

theorem loss_le (hW : Monotone W) (hr : 1 ≤ r) (hξ : ∀ i, |ξ i| ≤ r ^ 2)
    (hi : i ∈ strip r (cut A z ξ)) :
    W (cut A z ξ) - W (cut A z ξ \ disk r i) ≤
      ∑ j, if i ∈ disk (8 * r ^ 2) j then jump A W r z ξ j else 0 := by
  obtain ⟨j, hj, he⟩ := remove_disk hr hξ hi
  have hr' : 0 ≤ r := zero_le_one.trans hr
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => if i ∈ disk (8 * r ^ 2) j then jump A W r z ξ j else 0)
    (fun j _ => ite_nonneg (jump_nonneg hW hr' j) le_rfl) (Finset.mem_univ j))
  rw [ite_eq_left hj]
  exact sub_le_sub (hW (cut_mono (le_add_of_nonneg_right (single_nonneg j (by positivity)))))
    (hW he)

theorem sum_loss_le (hW : Monotone W) (hr : 1 ≤ r) (hξ : ∀ i, |ξ i| ≤ r ^ 2) :
    (∑ i ∈ strip r (cut A z ξ), (W (cut A z ξ) - W (cut A z ξ \ disk r i))) ≤
      (17 * r ^ 2) ^ 3 * ∑ j, jump A W r z ξ j := by
  refine (Finset.sum_le_sum fun _ hi => loss_le hW hr hξ hi).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (jump_nonneg hW (zero_le_one.trans hr) j)
  have hsubset : (strip r (cut A z ξ)).filter (· ∈ disk (8 * r ^ 2) j) ⊆ disk (8 * r ^ 2) j :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have hc := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsubset)
  refine hc.trans ((disk_le j (by positivity)).trans ?_)
  exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hr, sq_nonneg (r - 1)]) 3

def bill (W : Finset (Torus L b d) → ℝ) (r : ℝ) (S : Finset (Torus L b d)) :=
  ∑ i ∈ strip r S, Real.sqrt (W S - W (S \ disk r i))

theorem bill_sq (hW : Monotone W) (hr : 1 ≤ r) (hξ : ∀ i, |ξ i| ≤ r ^ 2) :
    bill W r (cut A z ξ) ^ 2 ≤
      ((strip r (cut A z ξ)).card : ℝ) * ((17 * r ^ 2) ^ 3 * ∑ j, jump A W r z ξ j) := by
  let S := cut A z ξ
  have hn (i : Torus L b d) : 0 ≤ W S - W (S \ disk r i) :=
    sub_nonneg.mpr (hW Finset.sdiff_subset)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (strip r S) (fun _ => (1 : ℝ))
    (fun i => Real.sqrt (W S - W (S \ disk r i)))
  simp only [one_mul, one_pow, Real.sq_sqrt (hn _), Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_loss_le hW hr hξ) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
