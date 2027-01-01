module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Inverse
import Mathlib.Tactic.Ring

/-! Charge a fixed finite interpolation cost shared by all tests at this order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open Marginal
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k : ℕ}
    {f W : Ω → Direction} {F V : ℝ → Ω → Direction}

def fee (k : ℕ) := (k+1:ℝ) * ∑ j ∈ range (k^2+1),
  |Update.Power.weight (k^2) k j| * (1+|(j:ℝ)|)^k

theorem extract_price {g : Direction} {G : ℝ → Direction} {D δ : ℝ}
    (hg : Grade.linked k (g,G))
    (hh : ∀ i ≤ k, ∀ j : ℕ, j ≤ k^2 →
      |coeff i (G j)| ≤ (1+|(j:ℝ)|)^k*D*δ) :
    |coeff k g| ≤ D * (fee k * δ) := by
  have h₁ (i : ℕ) (hi : i ∈ range (k+1)) :
      |Update.Power.extract (k^2) k (fun t => coeff i (G t))| ≤
        (∑ j ∈ range (k^2+1), |Update.Power.weight (k^2) k j| *(1+|(j:ℝ)|)^k) * D*δ := by
    rw [Update.Power.extract,sum_mul,sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
    rw [smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hh i (mem_range_succ_iff.mp hi)
      j (mem_range_succ_iff.mp hj)) (abs_nonneg _)).trans_eq (by ring)
  have he := hg.coefficient
  change coeff k g = ∑ i ∈ range (k+1), Update.Power.extract (k^2) k
    (fun t => coeff i (G t)) at he
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum h₁).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,fee]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
