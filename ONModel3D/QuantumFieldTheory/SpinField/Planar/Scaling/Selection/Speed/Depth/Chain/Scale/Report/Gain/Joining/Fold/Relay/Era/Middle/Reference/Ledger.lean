module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Radius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the ordinary jet norm of a variable-length product. Only its order, the fixed step bound and the width of the observation window enter the exponential cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

open WordJet
open Real (exp log)
open Finset

variable {k d : ℕ} {B G δ W : ℝ} {f g : ℕ → Direction}

def charge (k : ℕ) (B G : ℝ) := (k:ℝ) + (1+log G)*|B| + 1

theorem charge_ge (k : ℕ) (B : ℝ) (hG : 1 ≤ G) : 1 ≤ charge k B G := by
  unfold charge
  have := Real.log_nonneg hG
  exact le_add_of_nonneg_left (by positivity)

theorem charge_bound (hG : 1 ≤ G) (hw : 0 ≤ W) (hd : (d:ℝ) ≤ B * W) (k : ℕ) :
    exp W^k * (exp (|B| * W) * G^d) ≤ exp (charge k B G * W) := by
  have hu := hd.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)
  have he : G^d = exp ((d:ℝ) * log G) := by
    rw [Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans_le hG)]
  rw [he,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,charge]
  linarith only [hw,mul_le_mul_of_nonneg_right hu (Real.log_nonneg hG)]

theorem ledger (hG : 1 ≤ G) (hw : 0 ≤ W) (hd : (d:ℝ) ≤ B * W) (hδ : 0 ≤ δ)
    (h : ∀ i < d, Paid k (exp W)⁻¹ G δ (f i) (g i)) :
    Paid k 1 (exp (charge k B G * W)) (exp (charge k B G * W)*δ)
      (∏ i ∈ range d, f i) (∏ i ∈ range d, g i) := by
  have hr := Real.one_le_exp hw
  have hG₀ := zero_le_one.trans hG
  have ht := charge_bound hG hw hd k
  have ha : (d:ℝ) ≤ exp (|B| * W) :=
    ((hd.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)).trans
      (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  obtain ⟨h₁,h₂,h₃⟩ := accumulate hG hδ f g h
  have hc (X : Direction) (hx : testNorm k (exp W)⁻¹ X ≤ G^d) :
      testNorm k 1 X ≤ exp (charge k B G * W) := by
    refine (full hr X k).trans ((mul_le_mul_of_nonneg_left (hx.trans ?_) (by positivity)).trans ht)
    exact le_mul_of_one_le_left (pow_nonneg hG₀ _) (Real.one_le_exp (mul_nonneg (abs_nonneg _) hw))
  refine ⟨hc _ h₁,hc _ h₂,(full hr _ k).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hδ)
  rw [mul_right_comm (d:ℝ) δ,mul_assoc (exp W^k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (pow_nonneg hG₀ _)) hδ)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
