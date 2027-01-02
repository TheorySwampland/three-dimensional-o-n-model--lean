module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In a translated window the original pins pay individually only up to the containing radius. Beyond it there is one common logarithmic cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Spherical.Atlas.Gap.Branch (Window)
open Seed.Cap.Occupied.History (Cloud)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}
    {w : Window m} {a b : Cloud}

set_option maxHeartbeats 1100000

open Spherical.Atlas.Gap (outerCost outerCost_pos)
open StatisticalMechanics (move)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Real (log)

theorem start_span (w : Window m) {v : Site} {n : ℕ}
    (hs : S ⊆ StatisticalMechanics.move v (Translation.window n)) (D : ℝ) :
    (startCloud w S).cost D ≤
      S.card * (outerCost * (((n:ℝ) + 5)*log 2)) +
      outerCost * max 0 (log (D / w.pitch 0)) := by
  let R := w.pitch 0 * 2^(n+5)
  have hp := w.positive_pitch 0
  have hr : w.pitch 0 ≤ R :=
    le_mul_of_one_le_right hp.le (one_le_pow₀ one_le_two)
  have hR := hp.trans_le hr
  have hdist (i : (startCloud w S).I) :
      dist ((startCloud w S).point i) (w.atCell 0 v) ≤ R := by
    change dist (w.atCell 0 i.val) (w.atCell 0 v) ≤ R
    have hx := (mem_move_box v i.val (Translation.radius n)).mp (hs i.property)
    rw [← dist_eq_norm,Translation.radius,Nat.cast_pow,Nat.cast_ofNat] at hx
    refine (w.dist_cell ..).trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_)
    unfold R
    ring
  have he := start_cost w S hr
  rw [show R / w.pitch 0 = 2^(n+5) by
    rw [show R = w.pitch 0 * 2^(n+5) from rfl,mul_div_cancel_left₀ _ hp.ne'],
    Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at he
  rcases le_total D R with h|h
  · exact ((startCloud w S).mono h).trans
      (he.trans (le_add_of_nonneg_right (mul_nonneg outerCost_pos.le (le_max_left ..))))
  refine (Spherical.Atlas.Gap.extend (w.norm_cell 0 v) hdist
    (startCloud w S).pos hR h).trans (add_le_add he ?_)
  exact mul_le_mul_of_nonneg_left
    ((Real.log_le_log (div_pos (hR.trans_le h) hR)
      (div_le_div_of_nonneg_left (hR.trans_le h).le hp hr)).trans (le_max_right ..))
    outerCost_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
