module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Crop.Price
import Mathlib.Tactic.Positivity

/-! Restore the original uncut product at any requested precision, including a pairing with a further observation controlled in the same marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Crop

set_option maxHeartbeats 1000000

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω : Type*} {T : Finset Ω} {q : Ω → ℝ}
    {f g : Ω → Direction} {B M ε H : ℝ} {n j k r d : ℕ}

theorem error (hB : 1 ≤ B) (hε : 0 < ε) (hr : 0 < r)
    (hq : ∀ x ∈ T, 0 ≤ q x) (M : ℝ)
    (hf : ∑ x ∈ T, q x * testNorm k 1 (f x)^(r+extra M ε r) ≤
      (exp (ε/2*j)*B^n)^(r+extra M ε r)) :
    ∑ x ∈ T, q x * testNorm k 1 (f x-cut B ε k j n (f x))^r ≤
      (exp (-M*j)*B^n)^r := by
  have hp := zero_lt_one.trans_le hB
  refine le_of_mul_le_mul_right ?_ (pow_pos (show 0 < exp (ε*j)*B^n by positivity)
    (extra M ε r))
  rw [sum_mul]
  refine le_trans (sum_le_sum fun x hx => ?_) (hf.trans (price hB hε M n j r))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cut_loss hB hr ε k j n _ _) (hq x hx)

theorem pair (hB : 1 ≤ B) (hε : 0 < ε)
    (hq : ∀ x ∈ T, 0 ≤ q x) (M : ℝ)
    (hf : ∑ x ∈ T, q x * testNorm k 1 (f x)^(2+extra M ε 2) ≤
      (exp (ε/2*j)*B^n)^(2+extra M ε 2))
    (hH : 0 ≤ H) (hg : ∑ x ∈ T, q x * testNorm k 1 (g x)^2 ≤ H^2) :
    testNorm k 1 ((∑ x ∈ T, C (q x) * (g x * f x)) -
      ∑ x ∈ T, C (q x) * (g x * cut B ε k j n (f x))) ≤ H * (exp (-M*j)*B^n) := by
  have hp := zero_lt_one.trans_le hB
  have he := error hB hε (by decide : 0 < 2) hq M hf
  rw [← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans ((sum_le_sum ?_).trans (WordJet.cauchy hH
    (by positivity) hq hg he))
  intro x hx
  rw [← mul_sub,← mul_sub]
  refine (map_mul_le_mul ..).trans ?_
  rw [testNorm,radius_C,realNorm_eq,abs_of_nonneg (hq x hx)]
  exact mul_le_mul_of_nonneg_left (map_mul_le_mul ..) (hq x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Crop
end
