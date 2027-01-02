module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the unscaled logarithmic window to pay both the test price and the domain enlargement. Fix the arm count before the observation depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Filter Asymptotics Meet Network Real
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {j b J C d D M k q : ℕ} {v : ℤ}
    {w : ℕ → ℝ} {l : Filter ℕ} {G L δ σ χ W ρ A : ℝ}


def allowance (G W : ℝ) := exp ((G+3)*W)

def overhead (F : Flow.Frame κ) (G L : ℝ) := 3*log F.period*L + 1 + 2*(G+7)

theorem allowance_one (hG : 0 ≤ G) (hw : 0 ≤ W) : 1 ≤ allowance G W :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem allowance_le (hj : (G+3)*W ≤ j) : allowance G W ≤ exp j :=
  Real.exp_le_exp.mpr hj

theorem allowance_charge (hδ : δ*j ≤ W) (hσ : σ*J ≤ W)
    (hχ : 3+χ ≤ exp W) :
    (3+χ)*exp (G*W + δ*j)*exp (σ*J) ≤ allowance G W := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hχ (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [allowance,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hδ,hσ]

theorem bound_price (hσ : σ*J ≤ W) :
    allowance G W*exp (4*σ*J) ≤ exp ((G+7)*W) := by
  rw [allowance,← Real.exp_add,Real.exp_le_exp]
  linarith only [hσ]

theorem rate (hw : PositiveScale l w) (D C : ℕ) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ s in l,
      ε * depth w D s ≤ Meet.window w s ∧ ε * (↑(C * depth w D s) : ℝ) ≤ Meet.window w s := by
  let t := ((C:ℝ)+2)*((D:ℝ)+1)
  have ht : 1 < t := by
    unfold t
    nlinarith only [Nat.cast_nonneg (α := ℝ) C,Nat.cast_nonneg (α := ℝ) D]
  have hp := zero_lt_one.trans ht
  refine ⟨t⁻¹,⟨inv_pos.mpr hp,inv_lt_one_of_one_lt₀ ht⟩,?_⟩
  filter_upwards [hw.upper_depth D,hw.large] with s hs hh
  rw [inv_mul_le_iff₀ hp,inv_mul_le_iff₀ hp,Nat.cast_mul]
  have hn := Nat.cast_nonneg (α := ℝ) (depth w D s)
  have hu := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (C:ℝ)+2)
  rw [← mul_assoc] at hu
  constructor <;> exact le_trans (by nlinarith only [hn,Nat.cast_nonneg (α := ℝ) C]) hu

theorem late_price (hw : PositiveScale l w) (G : ℝ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, (G+3)*Meet.window w s ≤ depth w D s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (G+3)] with D hd
  filter_upwards [hw.large] with s hs
  exact (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hs)).trans (lower_depth w D s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
