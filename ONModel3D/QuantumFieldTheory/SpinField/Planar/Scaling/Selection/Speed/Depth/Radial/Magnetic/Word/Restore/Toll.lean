module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A geometric sum pays for every level, including the exact pattern count in each finer box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Finset Filter Real
open Chain.Scale.Report.Gain.Trace (window address)
open Chain.Scale.Report.Gain.Joining.Passage.Prediction (charge)
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

variable {m b h j H N T : ℕ} {V : Finset Site} {a c B D : ℝ}

def ratio (m h : ℕ) (c : ℝ) := (box m).card * exp (-(c*h))

theorem charge_eq (m b h i : ℕ) (c D : ℝ) (V : Finset Site) :
    3 * charge b (canvas m V i) c D ((i+1)*h) =
      9 * b * V.card * D * exp (-(c*h)) * ratio m h c ^ i := by
  rw [charge,canvas_card,ratio,mul_pow,← exp_natCast_mul]
  push_cast
  rw [show -(c*((i+1:ℝ)*h)) = -(c*h) + i * (-(c*h)) by ring,exp_add]
  ring

theorem expense_le (hD : 0 ≤ D) (hq : 2 * ((box m).card:ℝ) ≤ c * h)
    (b n : ℕ) (V : Finset Site) :
    expense m b h V c D n ≤ 18 * b * V.card * D * exp (-(c*h)) := by
  have hr : ratio m h c ≤ 1/2 := by
    rw [ratio,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) zero_lt_two,one_mul,mul_comm]
    exact hq.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hp : 0 ≤ ratio m h c := by unfold ratio; positivity
  have ht : ∑ i ∈ range n, ratio m h c ^ i ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ',pow_zero]
      simp only [pow_succ,← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right ih hp,hr]
  simp only [expense,charge_eq,← mul_sum]
  exact (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ 9 * (b:ℝ) * V.card * D * exp (-(c*h)))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
