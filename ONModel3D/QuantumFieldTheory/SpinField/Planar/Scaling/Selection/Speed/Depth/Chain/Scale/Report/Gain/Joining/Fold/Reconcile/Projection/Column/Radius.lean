module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the calibration precision after allowing for the full physical
volume. The clipped inside test is used only in the weak replacement,
while the forecast itself has arbitrarily small exponential growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Filter Finset Real
open Exchange.Cost (Rate)
open scoped Classical

variable {k j P n : ℕ} {p : Rate k} {σ δ η : ℝ}

theorem order (hs : p.low ≤ σ) : Arm.test σ k j ≤ p.s j := by
  rw [Arm.test,Rate.s,Arm.test,exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_right hs (by positivity))) (Nat.cast_nonneg _)

theorem raw_price (p : Rate k) (hn : n ≤ P) (j : ℕ) :
    exp (p.high*j) * p.M j^n ≤ exp (((P:ℝ)*p.cap+1)*j) := by
  rw [Rate.M,← exp_natCast_mul,← exp_add,exp_le_exp,← mul_assoc (n:ℝ),← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [p.high_le,p.margin,p.small,p.positive,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) p.cap_pos.le]

theorem forecast_price (hn : n ≤ P) (hs : ((P:ℝ)+1)*p.low ≤ σ) (j : ℕ) :
    exp (p.high*j) * size p n j ≤ exp (σ*j) := by
  rw [size,Rate.B,← exp_natCast_mul,← exp_add,exp_le_exp,← mul_assoc (n:ℝ),← add_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hs) (Nat.cast_nonneg _)
  have h := mul_le_mul_of_nonneg_left (show 3*p.high ≤ p.low by
    linarith only [p.high_le,p.positive]) (Nat.cast_nonneg (α := ℝ) P)
  linarith only [h,p.high_le,p.positive,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (show 0 ≤ 3*p.high by
      have := p.positive; positivity)]

def demand (P : ℕ) (L C : ℝ) := 2*((P:ℝ)*C + L + 8)

theorem weak_price {L : ℝ} (h : demand P L p.cap ≤ p.power) (hσ : σ ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ n ≤ P,
      cost p n j * (exp (σ*j)*(6*exp (σ*j))) ≤ exp (-(L+σ+2)*j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (6*(P:ℝ))] with j hj n hn
  have ha : 6*(n:ℝ) ≤ exp j :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num : (0:ℝ) ≤ 6)).trans
      (hj.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) p.cap_pos.le
  rw [cost,Rate.η,Rate.M,← exp_natCast_mul]
  calc
    _ = 6*(n:ℝ)*exp ((-(p.power/2)+(n:ℝ)*p.cap+σ+σ)*j) := by
      simp only [add_mul,exp_add,mul_assoc]
      ring
    _ ≤ exp j * exp ((-(p.power/2)+(n:ℝ)*p.cap+σ+σ)*j) :=
      mul_le_mul_of_nonneg_right ha (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      conv_lhs => lhs; rw [← one_mul (j:ℝ)]
      rw [← add_mul]
      unfold demand at h
      exact mul_le_mul_of_nonneg_right (by linarith only [h,hc,hσ]) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
