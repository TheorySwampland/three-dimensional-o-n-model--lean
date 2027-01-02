module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bound on the diagram expense gives an exponential envelope for the original reading in any admissible width. The exponent depends only on the original frame, including its marking cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Network
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ : Type}

def rate (F : Frame κ) :=
  |log F.cost| + |log (Flow.markPrice F.ratio.val)| + 1

theorem rate_pos (F : Frame κ) : 0 < rate F := by unfold rate; positivity

theorem loads (F : Frame κ) (u : Wide) (v : Flow.Family) :
    Flow.load F.ratio.val F.cost u.val v ≤ exp (rate F * Flow.expense F.ratio.val v.2) := by
  have hs := Flow.Room.item_expense F.ratio.val v
  have h₀ := Flow.markPrice_pos F.ratio.property
  have h₁ := F.cost_pos
  have he := zero_le_one.trans (Flow.expense_nonneg F.ratio.val v.2)
  have h₃ : (v.1 : ℝ) ≤ Flow.expense F.ratio.val v.2 :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs
  have h₄ : (Flow.count v.2 : ℝ) ≤ Flow.expense F.ratio.val v.2 :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hs
  rw [← Real.log_le_iff_le_exp (Flow.load_pos F.ratio.property h₁ _ _),
    Flow.load,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,rate]
  have hv := mul_le_mul_of_nonneg_left (le_abs_self (log F.cost)) (Nat.cast_nonneg v.1)
  have hm := mul_le_mul_of_nonneg_left (le_abs_self (log (Flow.markPrice F.ratio.val)))
    (Nat.cast_nonneg (Flow.count v.2))
  linarith only [hv,hm,mul_le_mul_of_nonneg_right h₃ (abs_nonneg (log F.cost)),
    mul_le_mul_of_nonneg_right h₄ (abs_nonneg (log (Flow.markPrice F.ratio.val))),
    mul_le_mul_of_nonneg_right u.le_one he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
