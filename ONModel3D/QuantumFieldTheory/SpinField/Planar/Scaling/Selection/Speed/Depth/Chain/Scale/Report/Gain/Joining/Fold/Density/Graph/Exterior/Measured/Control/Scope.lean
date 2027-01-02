module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One allowance controls normalized size, the signed time and the true center of the old word. This permits moving the base point independently of the exponent of the period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control

open Finset Network Network.Flow
open Flow.Mark (Book Space)
open Flow.Mark.Book (sphere)
open Fold.Time (height extent Fits Enclosed)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {q : Sphere}
    {R B W : ℝ} {n : ℕ}

open Magnetic.Word.Geometry (Allowed scene loc)
open QFTInfra.Foundation (Point radius)

variable {v : Flow.Family} {t t₀ : F.Tone} {z c : Point 2} {a : ℤ}


def ticks (F : Frame κ) := (log 2 + 1 + 2*log F.period) / log F.period

def anchor (F : Frame κ) := log 6 + 1 + log F.period

def allowance (F : Frame κ) := max 1 (max (ticks F) (anchor F))

theorem clock (hR : 1 ≤ R) (ha : |(a:ℝ)| ≤ R) (he : Enclosed F R c v) :
    |((Flow.period F.ratio.val F.period v + a:ℤ):ℝ)| ≤ ticks F * R := by
  have hp := Real.log_pos F.period_gt
  have hh := Shift.stamp_bound F a v
  rw [Nat.cast_natAbs,Int.cast_abs] at hh
  apply le_of_mul_le_mul_right _ hp
  rw [ticks,mul_right_comm _ R,div_mul_cancel₀ _ hp.ne']
  refine hh.trans ?_
  linarith only [he.bound (zero_le_one.trans hR),
    le_mul_of_one_le_right (Real.log_nonneg one_le_two) hR,
    mul_le_mul_of_nonneg_right (add_le_add hR ha) hp.le]

theorem center (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (hR : 1 ≤ R) (ha : |(a:ℝ)| ≤ R) (he : Enclosed F R c v)
    (hc : radius (z+F.period^a • c-Limb.origin t₀) ≤ exp R) :
    radius (z+F.period^(Flow.period F.ratio.val F.period v+a) • Limb.origin t-
      Limb.origin t₀) ≤ exp (anchor F * R) := by
  have hp := Real.log_pos F.period_gt
  have hb : F.period^a ≤ exp (R*log F.period) := by
    rw [← Real.rpow_intCast,Real.rpow_def_of_pos F.period_pos,Real.exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) hp.le
  refine (Room.triangle _ (z+F.period^a • c) _).trans ?_
  rw [add_sub_add_left_eq_sub,add_comm (Flow.period _ _ _),zpow_add₀ F.period_pos.ne',
    mul_smul,← smul_sub,Stress.Geometry.radius_smul (zpow_pos F.period_pos a).le]
  refine (add_le_add (mul_le_mul hb (restored ht he) (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    hc).trans ?_
  have hv : 1 ≤ exp (R*log F.period) := Real.one_le_exp_iff.mpr
    (mul_nonneg (zero_le_one.trans hR) hp.le)
  calc
    _ ≤ 6 * (exp R * exp (R*log F.period)) := by
      linarith only [le_mul_of_one_le_right (Real.exp_pos R).le hv]
    _ = exp (log 6 + (R + R*log F.period)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 6)]
    _ ≤ _ := by
      rw [Real.exp_le_exp,anchor]
      linarith only [le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)) hR]

theorem scope (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (hR : 1 ≤ R) (ha : |(a:ℝ)| ≤ R) (he : Enclosed F R c v)
    (hw : expense F.ratio.val v.2 ≤ R)
    (hc : radius (z+F.period^a • c-Limb.origin t₀) ≤ exp R) :
    Measure.Scope t₀ t z a v (allowance F * R) := by
  have hu := zero_le_one.trans hR
  refine ⟨ht,?_,(clock hR ha he).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_left ..)) hu),?_⟩
  · rw [Frame.size,ht,Flow.shrink,Flow.expense_scale]
    exact hw.trans (le_mul_of_one_le_left hu (le_max_left ..))
  exact (center ht hR ha he hc).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
