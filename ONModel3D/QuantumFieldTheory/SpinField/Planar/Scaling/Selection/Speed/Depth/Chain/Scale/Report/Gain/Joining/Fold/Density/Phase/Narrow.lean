module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.CellTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use half the primary depth to compare both insertion cutoffs on one fixed measured layer. Its logarithmic window still pays for the full support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Asymptotics Lag
open Meet (window PositiveScale)
open Actual.Ancestor.Shift.Scale (radius)
open Real (exp)
open scoped Topology

variable {j : ℕ → ℕ} {l : Filter ℕ}

def narrow (j : ℕ → ℕ) (s : ℕ) := j s / 2

theorem narrow_top (hj : Tendsto j l atTop) : Tendsto (narrow j) l atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [hj.eventually_ge_atTop (2*n)] with s hs
  unfold narrow
  omega

theorem narrow_window (hj : Tendsto j l atTop) :
    window (cellScale (narrow j)) =O[l] window (cellScale j) := by
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [(cell_positive (narrow_top hj)).large] with s hs
  have hh : window (cellScale (narrow j)) s ≤ window (cellScale j) s := by
    rw [cell_log,cell_log]
    exact sub_le_sub (Nat.cast_le.mpr (Nat.div_le_self (j s) 2)) le_rfl
  rw [Real.norm_of_nonneg (zero_le_one.trans hs)]
  exact hh

theorem narrow_radius {s : ℕ} (hj : 8 ≤ j s) (b : ℕ) :
    radius (cellScale j) b s ≤ radius (cellScale (narrow j)) (4*b) s := by
  apply Nat.ceil_mono
  rw [Real.exp_le_exp,cell_log,cell_log,Nat.cast_mul,Nat.cast_ofNat]
  have he : (j s:ℝ)+3 ≤ 4*narrow j s := by
    exact_mod_cast (show j s+3 ≤ 4*narrow j s by unfold narrow; omega)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) b)]

theorem narrow_error {s : ℕ} (hj : 8 ≤ j s) (L P : ℕ) :
    exp (L*(j s:ℝ)) * cellScale (narrow j) s ^ (2*(3*P+3*L)) ≤ exp (-(P:ℝ)*j s) := by
  have hh : 4 ≤ narrow j s := by unfold narrow; omega
  have hu : (j s:ℝ) ≤ 3*narrow j s := by
    exact_mod_cast (show j s ≤ 3*narrow j s by unfold narrow; omega)
  have he : exp (L*(j s:ℝ)) ≤ exp ((3*L:ℕ)*(narrow j s:ℝ)) := by
    rw [Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) L)]
  unfold cellScale
  refine (mul_le_mul_of_nonneg_right he (pow_nonneg (Real.exp_pos _).le _)).trans
    ((cell_error hh (3*L) (3*P)).trans ?_)
  rw [Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) P)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
