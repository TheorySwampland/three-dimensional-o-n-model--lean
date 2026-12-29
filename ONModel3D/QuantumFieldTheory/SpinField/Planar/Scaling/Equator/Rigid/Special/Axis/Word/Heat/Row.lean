module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick.Row
import Mathlib.Tactic.Linarith

/-! A time-zero square contributes two copies of the same time slot.
The diagonal is paid once per row and the remaining rows have a
summable two-sided majorant, independent of the number of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Finset NonGaussian.Pairing
open Projection.Entire.Energy.Insertion.Wick (pairSum_le_pow)

def copies (k : ℕ) : Fin (k+k) → Fin k := Fin.append id id

variable {k : ℕ} {C : Fin k → Fin k → ℝ} {A B R : ℝ}

theorem row_bound {w : ℤ → ℝ} (hw : Summable w) (hp : ∀ m, 0 ≤ w m) (hB : 0 ≤ B)
    (hd : ∀ i, C i i ≤ A)
    (hg : ∀ i j, i ≠ j → C i j ≤ B * w ((j.val:ℤ) - i.val))
    (i : Fin k) : ∑ j, C i j ≤ A + B * ∑' m, w m := by
  let f (j : Fin k) : ℤ := (j.val:ℤ) - i.val
  have hf : Function.Injective f := by
    intro j l hj
    apply Fin.ext
    simp only [f,sub_left_inj,Int.ofNat_inj] at hj
    exact hj
  rw [← add_sum_erase _ _ (mem_univ i)]
  refine add_le_add (hd i) ?_
  calc
    _ ≤ ∑ j ∈ univ.erase i, B * w (f j) :=
      sum_le_sum fun j hj => hg i j (mem_erase.mp hj).1.symm
    _ = B * ∑ m ∈ (univ.erase i).image f, w m := by
      rw [sum_image hf.injOn,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hw.sum_le_tsum _ fun m _ => hp m) hB

theorem squared_wick (hC : ∀ i j, 0 ≤ C i j) (hR : 0 ≤ R)
    (hr : ∀ i, ∑ j, C i j ≤ R) :
    pairSum (fun i j => C (copies k i) (copies k j)) univ ≤ (2*R)^k := by
  let D := fun i j => C (copies k i) (copies k j)
  have hd (i j) : 0 ≤ D i j := hC _ _
  have he (i) : ∑ j, D i j ≤ 2*R := by
    rw [Fin.sum_univ_add]
    simp only [D,copies,Fin.append_left,Fin.append_right,id_eq]
    rw [two_mul]
    exact add_le_add (hr _) (hr _)
  have hs (i) (s : Finset (Fin (k+k))) (_ : ∀ j ∈ s, i < j) :
      ∑ j ∈ s, D i j ≤ Real.sqrt (2*R) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hd i j)).trans (he i)
  refine (pairSum_le_pow (Real.sqrt_nonneg _) hd hs univ).trans_eq ?_
  rw [card_univ,Fintype.card_fin,← two_mul, pow_mul,Real.sq_sqrt (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
