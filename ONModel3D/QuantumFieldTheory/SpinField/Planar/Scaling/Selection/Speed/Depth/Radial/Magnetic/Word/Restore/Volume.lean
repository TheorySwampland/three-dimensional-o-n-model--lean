module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Diameter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Count the actual finite words used at each depth and bound the volume of a translated survey envelope. -/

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

theorem canvas_card (m n : ℕ) (V : Finset Site) :
    (canvas m V n).card = V.card * (box m).card^n := by
  induction n with
  | zero => simp [canvas]
  | succ n ih =>
    have he := Fintype.card_congr (address m (canvas m V n))
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,ih] at he
    rw [canvas,← he,pow_succ,mul_assoc]

def span (m j : ℕ) := 8 * Survey.extentBox m j

def volume (m : ℕ) : ℝ := (5*8*(1+11*(width m:ℝ)))^3

theorem volume_nonneg (m : ℕ) : 0 ≤ volume m := by unfold volume; positivity

theorem envelope_bound (u : Site) (hH : H ≤ span m j) :
    ((envelope H (span m j) u).card:ℝ) ≤ volume m * exp (3 * width m * (j:ℝ)) := by
  have hp : 1 ≤ span m j := by
    have := Block.width_pos m
    unfold span Survey.extentBox
    exact Nat.succ_le_of_lt (by positivity)
  have hs : 2 * (span m j + H) + 1 ≤ 5 * span m j := by omega
  have hw : (width m:ℝ) ≤ exp (width m:ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) hw j
  rw [envelope,window,StatisticalMechanics.move,card_map,box_card,Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) 3).trans ?_
  rw [span,Survey.extentBox]
  push_cast
  have h' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 5*8*(1+11*(width m:ℝ)) by positivity)
  rw [show (3:ℝ) * width m * j = (3:ℕ) * ((j:ℝ) * width m) by push_cast; ring,
    exp_natCast_mul,exp_natCast_mul,volume,← mul_pow]
  simp only [← mul_assoc] at h' ⊢
  exact pow_le_pow_left₀ (by positivity) h' 3

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
