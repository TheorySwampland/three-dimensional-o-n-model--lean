module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Scalar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Choose the precision of both physical reference measurements after the exponential bound for the other three readings. Pay the product and the final additive remainder at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Filter Finset WordJet PowerSeries
open Real (exp)
open scoped Classical Topology

variable {j k P M : ℕ} {α ε H δ E : ℝ}

variable {u w v ρ L : ℝ}

theorem budget (hj : 6 ≤ j) (hw : 0 ≤ w) (hwj : w ≤ j)
    (hH : 0 ≤ H) (hE : 0 ≤ E) (hL : 0 ≤ L) (hu : 1 ≤ u)
    (hv : L*u ≤ exp (E*w)) (hρ : 0 ≤ ρ) (hP : H+E+M+1 ≤ P) :
    L * (u*ρ + exp (-(P:ℝ)*j)) + exp (-(P:ℝ)*j) +
      5*exp (H*j)*exp (-(P:ℝ)*j) ≤ exp (E*w)*ρ + exp (-(M:ℝ)*j) := by
  have h₀ : 1 ≤ exp (H*j) := Real.one_le_exp_iff.mpr (by positivity)
  have h₁ : exp (H*j) ≤ exp ((H+E)*j) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) (Nat.cast_nonneg _))
  have h₂ : L ≤ exp ((H+E)*j) :=
    (le_mul_of_one_le_right hL hu).trans (hv.trans (Real.exp_le_exp.mpr
      (mul_le_mul (le_add_of_nonneg_left hH) hwj hw (add_nonneg hH hE))))
  have h₃ : L + 1 + 5*exp (H*j) ≤ exp j*exp ((H+E)*j) := by
    have h₄ : (6:ℝ) ≤ j := by exact_mod_cast hj
    have h₅ : (7:ℝ) ≤ exp j :=
      (by linarith only [h₄] : (7:ℝ) ≤ (j:ℝ)+1).trans (Real.add_one_le_exp _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le)
    linarith only [h₀,h₁,h₂]
  have h₆ := (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (-(P:ℝ)*j)).le)
  rw [← Real.exp_add,← Real.exp_add] at h₆
  have h₇ : (j:ℝ)+(H+E)*j + -(P:ℝ)*j ≤ -(M:ℝ)*j := by
    linarith only [mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg (α := ℝ) j)]
  exact le_trans (le_of_eq (by ring : _ =
    (L*u)*ρ + (L+1+5*exp (H*j))*exp (-(P:ℝ)*j)))
    (add_le_add (mul_le_mul_of_nonneg_right hv hρ) (h₆.trans (Real.exp_le_exp.mpr h₇)))

variable {a b r p q t z : Direction}

theorem cancel (hj : 6 ≤ j) (hw : 0 ≤ w) (hwj : w ≤ j)
    (hH : 0 ≤ H) (hE : 0 ≤ E) (hL : 0 ≤ L) (hu : 1 ≤ u)
    (hv : L*u ≤ exp (E*w)) (hρ : 0 ≤ ρ) (hP : H+E+M+1 ≤ P)
    (ha : testNorm k 1 (a-p) ≤ exp (-(P:ℝ)*j))
    (hb : testNorm k 1 (b-q) ≤ exp (-(P:ℝ)*j))
    (ht : testNorm k 1 (1-t) ≤ exp (-(P:ℝ)*j))
    (hr : testNorm k 1 (r-z) ≤ exp (-(P:ℝ)*j))
    (hp : testNorm k 1 p ≤ exp (H*j)) (hq : testNorm k 1 q ≤ exp (H*j))
    (hz : testNorm k 1 z ≤ exp (H*j))
    (he : testNorm k 1 (p*t-q*z) ≤ L*v + exp (-(P:ℝ)*j))
    (ha₀ : v ≤ u*ρ + exp (-(P:ℝ)*j)) :
    testNorm k 1 (a-b*r) ≤ exp (E*w)*ρ + exp (-(M:ℝ)*j) := by
  have hδ : exp (-(P:ℝ)*j) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hh : 1 ≤ exp (H*j) := Real.one_le_exp_iff.mpr (by positivity)
  exact (single hδ hh ha hb ht hr hp hq hz
    (he.trans (add_le_add (mul_le_mul_of_nonneg_left ha₀ hL) le_rfl))).trans
    (budget hj hw hwj hH hE hL hu hv hρ hP)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
