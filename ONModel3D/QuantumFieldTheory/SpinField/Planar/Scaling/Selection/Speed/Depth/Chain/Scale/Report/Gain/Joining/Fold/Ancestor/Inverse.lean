module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the formal quotient using only polynomial moments of both inputs and the unit constant coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

variable {Ω Y Z : Type} [Fintype Ω] {q : Ω → ℝ} {b : Ω → Y} {c : Ω → Z}
    {W V f g : Ω → Direction}

def fee (k p : ℕ) : ℝ := ((2:ℝ)^k * 2)^p

theorem fraction (k p : ℕ) (v w : Direction) (hw : constantCoeff w = 1) :
    testNorm k 1 (v * w⁻¹)^p ≤ fee k p *
      (testNorm k 1 v^(2*p) + (1 + testNorm k 1 w)^(k*(2*p))) := by
  let a := testNorm k 1 v
  let z := (1 + testNorm k 1 w)^k
  have ha : 0 ≤ a := apply_nonneg ..
  have he : testNorm k 1 (v * w⁻¹) ≤ (2^k * 2) * (a * z) := by
    refine (map_mul_le_mul _ _ _).trans ((mul_le_mul_of_nonneg_left
      (Word.Density.inverse_bound k w hw) ha).trans_eq ?_)
    dsimp only [z,a]
    rw [mul_pow]
    ring
  refine (pow_le_pow_left₀ (apply_nonneg ..) he p).trans ?_
  rw [mul_pow,fee,pow_mul (1 + testNorm k 1 w),mul_pow a z p]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change a^p * z^p ≤ a^(2*p) + z^(2*p)
  rw [mul_comm 2 p,pow_mul,pow_mul]
  nlinarith [sq_nonneg (a^p - z^p),sq_nonneg (a^p),sq_nonneg (z^p)]

theorem outside_moment (hq : ∀ x, 0 < q x) (hW : ∀ x, constantCoeff (W x) = 1)
    (b : Ω → Y) (V : Ω → Direction) (k p : ℕ) :
    ∑ x, q x * testNorm k 1 (outside q b V W x)^p ≤ fee k p *
      ((∑ x, q x * testNorm k 1 (V x)^(2*p)) +
       ∑ x, q x * (1 + testNorm k 1 (W x))^(k*(2*p))) := by
  have hn : 0 ≤ fee k p := by unfold fee; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (project_power hq b k (2*p) V)
      (project_moment hq b k (k*(2*p)) W zero_le_one)) hn)
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fraction k p _ _ (project_one hq hW b x)) (hq x).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
