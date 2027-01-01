module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one logarithmic radius for a prescribed error and a polynomial bound on the translation primitives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Filter Real
open Meet (PositiveScale window depth lower_depth)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Residual (absorb_nat)

variable {I : Type} {l : Filter I} {y : I → ℝ} {ρ M C : ℝ}

theorem choose_radius (hy : PositiveScale l y) (hρ : 0 < ρ)
    (hM : 0 < M) (hC : 0 < C) (n : ℕ) :
    ∃ L v : ℕ, Tendsto (depth y L) l atTop ∧ ∀ᶠ i in l,
      exp (M*depth y L i) ≤ y i^(-(v:ℝ)) ∧
      C*exp (-(ρ*depth y L i)) ≤ y i^n := by
  obtain ⟨L,hL⟩ := exists_nat_gt (((n:ℝ)+1)/ρ)
  have hL' : (n:ℝ)+1 < ρ*L := (div_lt_iff₀' hρ).mp hL
  have hl : 0 < (L:ℝ) := lt_trans (by positivity) hL
  obtain ⟨v,hv⟩ := exists_nat_gt (2*(M*((L:ℝ)+1)))
  refine ⟨L,v,?_,?_⟩
  · refine tendsto_atTop.2 fun N => ?_
    filter_upwards [(hy.window_top.const_mul_atTop hl).eventually_ge_atTop (N:ℝ)] with i hi
    exact Nat.cast_le.mp (hi.trans (lower_depth y L i))
  filter_upwards [hy.pos,hy.upper_depth L,hy.window_top.eventually_ge_atTop 2,
    absorb_nat hy (Nat.lt_succ_self n) C] with i hi h₁ h₂ h₃
  have hx : 0 ≤ window y i := zero_le_two.trans h₂
  constructor
  · rw [Real.rpow_def_of_pos hi,Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left h₁ hM.le).trans ?_
    have hw : window y i ≤ 2*(-log (y i)) := by
      unfold window at h₂ ⊢
      linarith only [h₂]
    have hw' : 0 ≤ -log (y i) := by linarith only [hw,hx]
    have h₄ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ M*((L:ℝ)+1))
    have h₅ := mul_le_mul_of_nonneg_right hv.le hw'
    linarith only [h₄,h₅]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) h₃
  have hr : y i ^ (n+1) = exp (((n+1:ℕ):ℝ)*log (y i)) := by
    rw [Real.exp_natCast_mul,Real.exp_log hi]
  rw [hr,Real.exp_le_exp]
  have h₄ := mul_le_mul_of_nonneg_left (lower_depth y L i) hρ.le
  have h₅ := mul_le_mul_of_nonneg_right hL'.le hx
  unfold window at h₄ h₅
  push_cast
  linarith only [h₄,h₅,Nat.cast_nonneg (α := ℝ) n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
