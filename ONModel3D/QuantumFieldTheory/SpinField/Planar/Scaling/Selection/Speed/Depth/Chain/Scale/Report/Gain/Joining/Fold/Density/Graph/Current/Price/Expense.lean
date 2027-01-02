module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A longer diagram is fixed only after choosing the order of accuracy. Its finite matrix and color sums cost one extra logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Finset Filter Network WordJet
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)
open Exterior.Measured
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {k : ℕ} {A B H Z : ℝ}
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {p : Hulled} {m : ℕ}
    {u f : Flow.Family → Direction} {G M : Matrix κ κ Direction}

open Meet
variable {C W : ℝ} {l : Filter ℕ} {w : ℕ → ℝ}

def constant :=
  12 * spread s * (Fintype.card κ:ℝ) * Cost.weight F

theorem price_le (hH : 1 ≤ H) (m : ℕ) :
    price s m H ≤ constant s * F.ratio.val^(3*(m+1)) * H^3 := by
  have hS : 0 ≤ spread s := by unfold spread; positivity
  have hR := F.ratio.property
  have hF := zero_le_one.trans (Cost.one F)
  have hp := zero_le_one.trans hH
  have h₁ : H + 3*H*H ≤ 4*H^2 := by
    linarith only [le_mul_of_one_le_right hp hH]
  unfold price constant
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ hF) (by norm_num : (0:ℝ) ≤ 3)) hp)
        (Nat.cast_nonneg (Fintype.card κ))) (pow_pos hR _).le) hS).trans_eq ?_
  ring

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem ratio (F : Frame κ) (hW : 1 ≤ W) (hm : (m:ℝ) ≤ B*W) :
    F.ratio.val^(3*(m+1)) ≤ exp ((3*(B+1)*log F.ratio.val)*W) := by
  have h₀ := Real.log_nonneg F.ratio_ge
  rw [← Real.log_le_iff_le_exp (pow_pos F.ratio.property _),Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (add_le_add hm hW) h₀]

theorem expense (hw : PositiveScale l w) (hB : 0 ≤ B) (hC : 0 ≤ C) (d : ℕ) :
    ∃ ν > (0:ℝ), ∀ᶠ t in l, ∀ m : ℕ, (m:ℝ) ≤ B*window w t →
      price s m (exp (C * window w t)) * exp (-ν*window w t) ≤ w t^d := by
  let ν := 1 + 3*(B+1)*log F.ratio.val + 3*C + (d:ℝ)
  have hR := F.ratio.property
  have h₀ := Real.log_nonneg F.ratio_ge
  refine ⟨ν,by unfold ν; positivity,?_⟩
  filter_upwards [hw.large,Cost.fixed hw one_pos (constant s),Cost.refund hw d]
    with t ht hf hd m hm
  have hH := Real.one_le_exp (mul_nonneg hC (zero_le_one.trans ht))
  refine le_trans ?_ hd
  refine (mul_le_mul_of_nonneg_right ((price_le s hH m).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hf (ratio F ht hm) (pow_pos hR _).le (Real.exp_pos _).le)
      (by positivity))) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  unfold ν
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
