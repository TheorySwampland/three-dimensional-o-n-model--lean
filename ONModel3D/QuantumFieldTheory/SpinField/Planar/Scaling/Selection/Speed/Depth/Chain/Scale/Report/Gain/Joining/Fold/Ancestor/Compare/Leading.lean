module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the only term which sees the current order of the density. Every other term pairs a lower order with a positive-order exterior prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {U V W : Ω → Direction}
    {k : ℕ} {A B R δ : ℝ}

theorem decompose_order (p : Law Ω) (U V : Ω → Direction) (k : ℕ) :
    coeff k (reading p U V) =
      (∑ j ∈ range k, p.mean (fun y => coeff (k-j) (V y) * coeff j (U y))) +
        p.mean (fun y => constantCoeff (V y) * coeff k (U y)) := by
  simp only [reading,average,map_sum,coeff_C_mul]
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,mul_add,mul_sum,
    sum_add_distrib,Law.mean]
  rw [sum_comm]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_)
    (sum_congr rfl fun y _ => ?_) <;> rw [mul_comm (coeff _ (U y))]

def loss (k : ℕ) (R δ A B : ℝ) := (k:ℝ)*(R*δ + R⁻¹*(A+B^4))

theorem keep_leading (hR : 0 < R) (hv : BoundedJet p k 4 B V)
    (hd : ∀ j < k, p.mean (fun y => coeff j (U y) ^ 2) ≤ A)
    (hl : ∀ j < k, ∀ u : Ω → ℝ, (∀ y, |u y| ≤ 1) →
        |p.mean (fun y => u y * coeff j (U y))| ≤ δ) :
    |coeff k (reading p U V) - p.mean (fun y => constantCoeff (V y) * coeff k (U y))| ≤
      loss k R δ A B := by
  rw [decompose_order,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul,loss] using
    sum_le_sum (s := range k) (fun j hj =>
      signed_moment hR hv (hd j (mem_range.mp hj)) (hl j (mem_range.mp hj)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
